import Kernels.TopK.Arith

/-! # What is to be found in a row's output when the row is over -/

namespace Lachesis.TopK
open Front
variable {k : KLaunch} {d : KDecoded}

/-- Word `i` of the output of row `ρ`. -/
def outw (k : KLaunch) (ρ i : Nat) : Fp := (List.range 4).map fun j => gb k (Arr.output.addr k + 8192 * ρ + 4 * i + j)

/-- Where a row's scores begin. -/
def sbase (k : KLaunch) (ρ : Nat) : Nat := Arr.scores.addr k + ρ * (2 * stride k)

/-- The host's byte at an address; score `i` of row `ρ`. -/
noncomputable def hby (k : KLaunch) (d : KDecoded) (a : Nat) : Nat := match mem0 k d (gb k a) with | .num b => b % 256 | _ => 0
noncomputable def sco (k : KLaunch) (d : KDecoded) (ρ i : Nat) : Nat := hby k d (sbase k ρ + 2 * i) + 256 * hby k d (sbase k ρ + 2 * i + 1)

theorem sco_lt (k : KLaunch) (d : KDecoded) (ρ i : Nat) : sco k d ρ i < 65536 := by
  have (a : Nat) : hby k d a < 256 := by unfold hby; split <;> omega
  have := this (sbase k ρ + 2 * i); have := ‹∀ a, hby k d a < 256› (sbase k ρ + 2 * i + 1); unfold sco; omega

/-- **The exact key of the score of 16 bits `x`.** -/
def ek (x : Nat) : Nat := if x < 32768 then x * 65536 + 2 ^ 31 else if x ≤ 65408 then 2 ^ 32 - 1 - x * 65536 else x * 65536

/-- The key as the text reckons it, of the score's 32 bits. -/
def tk (v : Nat) : Nat := AluOp.apply .selp [AluOp.apply (.or 32) [v, 2147483648], AluOp.apply (.not 32) [v], AluOp.apply (.setp .gt 32 true) [v, 4286578688]]

/-- The bytes of word `v`. -/
def Mem.Has (M : Mem) (fp : Fp) (v : Nat) : Prop := ∀ j l, fp[j]? = some l → M l = .num (v / 256 ^ j % 256)

theorem Mem.Has.mono {M M' : Mem} {fp : Fp} {v : Nat} (h : M.Has fp v) (hm : ∀ l ∈ fp, ∀ b, M l = .num b → M' l = .num b) : M'.Has fp v := fun j l hl => hm l (List.mem_of_getElem? hl) _ (h j l hl)

/-- **The first `a` places of row `ρ`'s output hold the indices `f 0`, `f 1`, …**, no two alike, and no score that is not among them beats one that is. -/
structure Lead (k : KLaunch) (d : KDecoded) (ρ a : Nat) (f : Nat → Nat) (M : Mem) : Prop where
  word : ∀ i < a, M.Has (outw k ρ i) (f i)
  lt : ∀ i < a, f i < len k ρ
  inj : ∀ i < a, ∀ j < a, f i = f j → i = j
  top : ∀ i < a, ∀ p < len k ρ, (∀ j < a, f j ≠ p) → ek (sco k d ρ p) ≤ ek (sco k d ρ (f i))

/-- **What a row leaves**: as many places filled as it has scores, 2,048 at most, and -1 behind. -/
def Won (k : KLaunch) (d : KDecoded) (ρ : Nat) (M : Mem) : Prop :=
  (∃ f, Lead k d ρ (min 2048 (len k ρ)) f M) ∧ ∀ i < 2048, len k ρ ≤ i → M.Has (outw k ρ i) (2 ^ 32 - 1)

theorem Lead.won {ρ : Nat} {f : Nat → Nat} {M : Mem} (hl : 2048 ≤ len k ρ) (h : Lead k d ρ 2048 f M) : Won k d ρ M :=
  ⟨⟨f, by rwa [Nat.min_eq_left hl]⟩, fun i hi h' => by omega⟩

/-- As many places as are filled, so many scores there are. -/
theorem Lead.len_le {ρ a : Nat} {f : Nat → Nat} {M : Mem} (h : Lead k d ρ a f M) : a ≤ len k ρ := by
  have := Finset.card_le_card_of_injOn (s := Finset.range a) (t := Finset.range (len k ρ)) f (fun i hi => Finset.mem_coe.2 (Finset.mem_range.2 (h.lt i (Finset.mem_range.1 hi)))) fun i hi j hj e => h.inj i (by simpa using hi) j (by simpa using hj) e
  simpa using this

/-- **By a pivot**: 2,048 indices, the first `A` of scores above `pv` and the others of scores at it, where no more than `A` scores are above it. -/
theorem Lead.of_pivot {ρ A pv : Nat} {f : Nat → Nat} {M : Mem} (word : ∀ i < 2048, M.Has (outw k ρ i) (f i)) (lt : ∀ i < 2048, f i < len k ρ) (inj : ∀ i < 2048, ∀ j < 2048, f i = f j → i = j)
    (hA : ((List.range (len k ρ)).filter fun p => pv < ek (sco k d ρ p)).length ≤ A) (hA2 : A ≤ 2048) (up : ∀ i < A, pv < ek (sco k d ρ (f i))) (at_ : ∀ i < 2048, A ≤ i → ek (sco k d ρ (f i)) = pv) : Lead k d ρ 2048 f M := by
  refine ⟨word, lt, inj, fun i hi p hp hn => ?_⟩
  have h1 : pv ≤ ek (sco k d ρ (f i)) := by
    rcases Nat.lt_or_ge i A with h | h
    · exact (up i h).le
    · exact (at_ i hi h).ge
  refine le_trans ?_ h1
  by_contra hp'
  -- the first `A` places hold all that are above
  let S := (Finset.range (len k ρ)).filter fun p => pv < ek (sco k d ρ p)
  have hS : S.card ≤ A := by
    have e : ((List.range (len k ρ)).filter fun p => pv < ek (sco k d ρ p)).toFinset = S := by ext x; simp [S]
    rw [← e]; exact (List.toFinset_card_le _).trans hA
  have h2 : (Finset.range A).image f ⊆ S.erase p := fun x hx => by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
    have hj := Finset.mem_range.1 hj
    exact Finset.mem_erase.2 ⟨hn j (by omega), Finset.mem_filter.2 ⟨Finset.mem_range.2 (lt j (by omega)), up j hj⟩⟩
  have h3 := Finset.card_le_card h2
  rw [Finset.card_image_of_injOn fun a ha b hb e => inj a (by have := Finset.mem_range.1 ha; omega) b (by have := Finset.mem_range.1 hb; omega) e, Finset.card_range] at h3
  have hpS : p ∈ S := Finset.mem_filter.2 ⟨Finset.mem_range.2 hp, by omega⟩
  have := Finset.card_erase_lt_of_mem hpS
  omega

/-- **What is left to choose from**, when the first `a` places are filled by `f`: the indices `I j` for `j` in `A`; no other score beats one of them. -/
structure Pool (k : KLaunch) (d : KDecoded) (ρ a : Nat) (f : Nat → Nat) (A : Nat → Prop) (I : Nat → Nat) : Prop where
  lt : ∀ j, A j → I j < len k ρ
  inj : ∀ i j, A i → A j → I i = I j → i = j
  off : ∀ i < a, ∀ j, A j → f i ≠ I j
  low : ∀ p < len k ρ, (∀ i < a, f i ≠ p) → (∀ j, A j → I j ≠ p) → ∀ j, A j → ek (sco k d ρ p) ≤ ek (sco k d ρ (I j))

/-- **Some of them put into the next places**: those at `P 0`, `P 1`, …, `m` of them, none of which a remaining one beats. -/
theorem Lead.choose {ρ a m : Nat} {f I P : Nat → Nat} {A : Nat → Prop} {M M' : Mem} (h : Lead k d ρ a f M) (ht : Pool k d ρ a f A I) (keep : ∀ i < a, ∀ l ∈ outw k ρ i, M' l = M l)
    (hP : ∀ j < m, A (P j)) (hPi : ∀ i < m, ∀ j < m, P i = P j → i = j) (word : ∀ j < m, M'.Has (outw k ρ (a + j)) (I (P j)))
    (top : ∀ j < m, ∀ j', A j' → (∀ i < m, P i ≠ j') → ek (sco k d ρ (I j')) ≤ ek (sco k d ρ (I (P j)))) : Lead k d ρ (a + m) (fun i => if i < a then f i else I (P (i - a))) M' := by
  have hs {i : Nat} (hi : a ≤ i) (h2 : i < a + m) : A (P (i - a)) := hP _ (by omega)
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi j hj e => ?_, fun i hi p hp hn => ?_⟩
  · beta_reduce; split
    · rename_i h1
      exact (h.word i h1).mono fun l hl b hb => (keep i h1 l hl).trans hb
    · have := word (i - a) (by omega); rwa [show a + (i - a) = i by omega] at this
  · beta_reduce; split
    · exact h.lt i ‹_›
    · exact ht.lt _ (hs (by omega) hi)
  · beta_reduce at e
    split at e <;> split at e
    · exact h.inj i ‹_› j ‹_› e
    · exact (ht.off i ‹_› _ (hs (by omega) hj) e).elim
    · exact (ht.off j ‹_› _ (hs (by omega) hi) e.symm).elim
    · have := hPi _ (by omega) _ (by omega) (ht.inj _ _ (hs (by omega) hi) (hs (by omega) hj) e); omega
  · beta_reduce at hn ⊢
    have h1 : ∀ i < a, f i ≠ p := fun i hi => by have := hn i (by omega); rwa [ite_eq_left hi] at this
    have h2 : ∀ j < m, I (P j) ≠ p := fun j hj => by have := hn (a + j) (by omega); rwa [ite_eq_right (by omega), Nat.add_sub_cancel_left] at this
    split
    · exact h.top i ‹_› p hp h1
    · by_cases hj : ∃ j, A j ∧ I j = p
      · obtain ⟨j, hj, rfl⟩ := hj
        exact top _ (by omega) j hj fun i hi e => h2 i hi (by rw [e])
      · exact ht.low p hp h1 (fun j h3 h4 => hj ⟨j, h3, h4⟩) _ (hs (by omega) hi)

/-- What then is left: some of the others, `A'`, which no other of them beats. -/
theorem Pool.choose {ρ a m : Nat} {f I P : Nat → Nat} {A A' : Nat → Prop} (ht : Pool k d ρ a f A I) (hA : ∀ j, A' j → A j) (hP : ∀ i < m, A (P i) ∧ ¬A' (P i)) (low : ∀ j, A' j → ∀ j', A j' → ¬A' j' → (∀ i < m, P i ≠ j') → ek (sco k d ρ (I j')) ≤ ek (sco k d ρ (I j))) :
    Pool k d ρ (a + m) (fun i => if i < a then f i else I (P (i - a))) A' I := by
  refine ⟨fun j hj => ht.lt j (hA j hj), fun i j hi hj => ht.inj i j (hA i hi) (hA j hj), fun i hi j hj => ?_, fun p hp h1 h2 j hj => ?_⟩
  · beta_reduce; split
    · exact ht.off i ‹_› j (hA j hj)
    · intro e
      obtain ⟨g1, g2⟩ := hP (i - a) (by omega)
      exact g2 (ht.inj _ _ g1 (hA j hj) e ▸ hj)
  · by_cases hx : ∃ j', A j' ∧ I j' = p
    · obtain ⟨j', h3, rfl⟩ := hx
      refine low j hj j' h3 (fun h4 => h2 j' h4 rfl) fun i hi e => ?_
      have := h1 (a + i) (by omega); beta_reduce at this; rw [ite_eq_right (by omega), Nat.add_sub_cancel_left, e] at this; exact this rfl
    · refine ht.low p hp (fun i hi => ?_) (fun j' h3 h4 => hx ⟨j', h3, h4⟩) j (hA j hj)
      have := h1 i (by omega); beta_reduce at this; rwa [ite_eq_left hi] at this

/-- **What is left to choose from as a list**: the `n` indices `I 0`, `I 1`, …, with their scores' bits `V`. -/
structure Ties (k : KLaunch) (d : KDecoded) (ρ a n : Nat) (f I V : Nat → Nat) : Prop where
  lt : ∀ j < n, I j < len k ρ
  val : ∀ j < n, V j = sco k d ρ (I j) * 65536
  inj : ∀ i < n, ∀ j < n, I i = I j → i = j
  off : ∀ i < a, ∀ j < n, f i ≠ I j
  low : ∀ p < len k ρ, (∀ i < a, f i ≠ p) → (∀ j < n, I j ≠ p) → ∀ j < n, ek (sco k d ρ p) ≤ ek (sco k d ρ (I j))
theorem Ties.pool {ρ a n : Nat} {f I V : Nat → Nat} (h : Ties k d ρ a n f I V) : Pool k d ρ a f (· < n) I := ⟨h.lt, fun i j hi hj => h.inj i hi j hj, h.off, h.low⟩

theorem Lead.extend {ρ a n m : Nat} {f I V P : Nat → Nat} {M M' : Mem} (h : Lead k d ρ a f M) (ht : Ties k d ρ a n f I V) (keep : ∀ i < a, ∀ l ∈ outw k ρ i, M' l = M l)
    (hP : ∀ j < m, P j < n) (hPi : ∀ i < m, ∀ j < m, P i = P j → i = j) (word : ∀ j < m, M'.Has (outw k ρ (a + j)) (I (P j)))
    (top : ∀ j < m, ∀ j' < n, (∀ i < m, P i ≠ j') → ek (sco k d ρ (I j')) ≤ ek (sco k d ρ (I (P j)))) : Lead k d ρ (a + m) (fun i => if i < a then f i else I (P (i - a))) M' :=
  h.choose ht.pool keep hP hPi word top

open Classical in
/-- What is known after a cluster's last step: of each byte what the block knows that may change it. -/
noncomputable def joined (O : Nat → Loc → Prop) (Ms : Nat → Mem) : Mem := fun l => if h : ∃ r < 8, O r l ∧ (Ms r l).plain then Ms h.choose l else .obj

theorem joined_ok (O : Nat → Loc → Prop) (Ms : Nat → Mem) (M : Mem) : Joined O Ms M (joined O Ms) := fun l => by
  by_cases h : ∃ r < 8, O r l ∧ (Ms r l).plain
  · obtain ⟨h1, h2, h3⟩ := h.choose_spec
    exact .inl ⟨_, h1, h2, by unfold joined; rw [dite_eq_left h]; exact .inr ⟨h3, .inl rfl⟩⟩
  · have e : joined O Ms l = .obj := by unfold joined; rw [dite_eq_right h]
    by_cases h' : ∃ r < 8, O r l
    · obtain ⟨r, h1, h2⟩ := h'; exact .inl ⟨r, h1, h2, .inl e⟩
    · exact .inr ⟨fun r h1 h2 => h' ⟨r, h1, h2⟩, .inl e⟩

theorem joined_eq {O : Nat → Loc → Prop} {Ms : Nat → Mem} (hO : ∀ r < 8, ∀ r' < 8, r' ≠ r → ∀ l, O r l → ¬O r' l) {r b : Nat} (hr : r < 8) {l : Loc} (hl : O r l) (hb : Ms r l = .num b) : joined O Ms l = .num b := by
  have h : ∃ r < 8, O r l ∧ (Ms r l).plain := ⟨r, hr, hl, by rw [hb]; trivial⟩
  obtain ⟨h1, h2, h3⟩ := h.choose_spec
  have e : h.choose = r := by by_contra hne; exact hO r hr _ h1 hne l hl h2
  unfold joined; rw [dite_eq_left h, e, hb]

theorem Won.mono {ρ : Nat} {M M' : Mem} (h : Won k d ρ M) (hm : ∀ i < 2048, ∀ l ∈ outw k ρ i, ∀ b, M l = .num b → M' l = .num b) : Won k d ρ M' := by
  obtain ⟨⟨f, h1⟩, h2⟩ := h
  exact ⟨⟨f, fun i hi => (h1.word i hi).mono (hm i (by omega)), h1.lt, h1.inj, h1.top⟩, fun i hi h' => (h2 i hi h').mono (hm i hi)⟩
end Lachesis.TopK
#print axioms Lachesis.TopK.Lead.of_pivot
#print axioms Lachesis.TopK.Lead.extend
#print axioms Lachesis.TopK.Pool.choose
#print axioms Lachesis.TopK.joined_eq
