import Proofs.Snapshot.Sampling.Lockstep.Meet

/-! # An execution follows the machine

`Along` relates one CTA's threads in a view to a configuration of the machine: `cnt u` steps of thread `u` are behind it,
`base u` of them before the phase, the `n`-th. A thread whose events stop earlier is let go on alone. -/
namespace Lachesis.Lockstep
open Front Project Exec Phased

/-- Byte `j` of a value, none for what holds no number. -/
def byteAt (x : Val) (j : Nat) : Val := match x.part 8 j with | some b => .num b | none => .leftover

variable {ℓ : KLaunch} {d : KDecoded}

namespace View
variable (v : View ℓ d) (plain : Plain d) (c : Fin ℓ.nctas)

/-- Byte `l` holds `x` once CTA `c`'s first `n` phases are done: its last write so far. -/
def Last (n : Nat) (l : Loc) (x : Val) : Prop :=
  ∃ w j, v.Past c n w l ∧ (v.G.fp w)[j]? = some l ∧ x = byteAt (v.G.wv w) j ∧ ∀ w', v.Past c n w' l → ¬v.G.co w w'

/-- Every byte an event reads is of a number. -/
def Fed (e : v.E) : Prop := ∀ w l, v.G.rf w l e → ∃ q, v.G.wv w = .num q

/-- What is known of a step the machine has taken with a thread. -/
structure Good (t : Thread ℓ) (i : Nat) : Prop where
  step : ∃ r, (v.rs t)[i]? = some r ∧ Valid ((ℓ.prog d).env t) (v.st t i) r (v.st t (i + 1)) ∧
    (v.st t (i + 1)).fault = false
  fed : ∀ {e fp}, v.Access e t i fp .read → v.Fed e
  apart : ∀ {r fp k}, (v.rs t)[i]? = some r → Acc r fp k → ∀ l ∈ fp, ∀ t' : Thread ℓ, t'.1 ≠ t.1 →
    ¬May (Honest ℓ d) (ℓ.env d t'.1 t'.2) false (ℓ.env d t'.1 t'.2).start l

/-- Record `i` of thread `u` of the CTA has an access. -/
def Has (u : Fin ℓ.nthreads) (i : Nat) (fp : List Loc) (k : Kind) : Prop := ∃ r, (v.rs (c, u))[i]? = some r ∧ Acc r fp k

/-- `did` are the accesses each thread makes from step `lo` up to `cnt`, as far as it is in view. -/
def Made (did : Fin ℓ.nthreads → List Loc → Kind → Prop) (lo cnt : Fin ℓ.nthreads → Nat) : Prop := ∀ u fp k,
  (∀ i, lo u ≤ i → i < cnt u → i < v.front (c, u) → v.Has c u i fp k → did u fp k) ∧
    (did u fp k → cnt u ≤ v.front (c, u) → ∃ i, lo u ≤ i ∧ i < cnt u ∧ v.Has c u i fp k)

/-- What is known of the CTA's threads after `cnt` steps of each, in states `st` with the accesses `did` made. -/
structure Going (st : Fin ℓ.nthreads → TState Reg) (did : Fin ℓ.nthreads → List Loc → Kind → Prop)
    (cnt : Fin ℓ.nthreads → Nat) : Prop where
  here : ∀ u, cnt u ≤ v.front (c, u) → v.st (c, u) (cnt u) = st u
  clear : ∀ u, (st u).fault = false
  level : ∀ u w : Fin ℓ.nthreads, u.val / 32 = w.val / 32 → (st u).meets = (st w).meets
  good : ∀ u i, i < cnt u → i < v.front (c, u) → v.Good (c, u) i
  counted : ∀ u i r l o ins, i < cnt u → i ≤ v.front (c, u) → (v.rs (c, u))[i]? = some r → Meets r l o ins →
    (v.st (c, u) i).meets < (st u).meets
  seen : v.Made c did (fun _ => 0) cnt
  peace : ∀ u w i j fp k fp' k', i < cnt u → i < v.front (c, u) → j < cnt w → j < v.front (c, w) →
    rnd (v.rs (c, u)) i = rnd (v.rs (c, w)) j → v.Has c u i fp k → v.Has c w j fp' k' →
    Compat u fp k w fp' k' ∨ Compat w fp' k' u fp k

/-- **The CTA is at configuration `C`**, its phase the `n`-th, begun after `base` steps of each thread. -/
structure Along (C : Cfg ℓ.nthreads) (cnt base : Fin ℓ.nthreads → Nat) (n : Nat) : Prop extends v.Going c C.st C.seen cnt where
  le : ∀ u, base u ≤ cnt u
  log : v.Made c C.log base cnt
  round : (∃ u, base u ≤ v.front (c, u)) → ∀ w, base w ≤ (v.rs (c, w)).length ∧ v.st (c, w) (base w) = C.head w ∧
    rnd (v.rs (c, w)) (base w) = n ∧ ∀ j, rnd (v.rs (c, w)) j = n → base w ≤ j
  flat : (∃ u, base u ≤ v.front (c, u)) → ∀ w i, base w ≤ i → i ≤ cnt w → i ≤ v.front (c, w) + 1 → rnd (v.rs (c, w)) i = n
  mem : (∃ u, base u ≤ v.front (c, u)) → ∀ l, v.Last c n l (byteAt (C.mem l) 0)
  full : ∀ u i fp x k, base u ≤ i → i < cnt u → i < v.front (c, u) → v.Has c u i fp (.atom x k) → ∃ m, Holds C.mem fp m
  older : ∀ u i fp x k e, i < base u → v.Access e (c, u) i fp (.atom x k) → v.Fed e

theorem Last.unique {c n l x} (h : v.Last c n l x) {w : v.E} (hp : v.Past c n w l) (hmax : ∀ w', v.Past c n w' l → ¬v.G.co w w') :
    ∃ w' j, w' = w ∧ (v.G.fp w)[j]? = some l ∧ x = byteAt (v.G.wv w) j := by
  obtain ⟨w', j', hp', hj, rfl, hmax'⟩ := h
  by_cases same : w' = w
  · subst same; exact ⟨_, j', rfl, hj, rfl⟩
  rcases v.admitted.wf.co_total w' w hp'.1 hp.1 ⟨l, hp'.2.1, hp.2.1⟩ same with h | h
  · exact (hmax' _ hp h).elim
  · exact (hmax _ hp' h).elim

theorem num_of_byteAt {x : Val} {j b : Nat} (h : byteAt x j = .num b) : ∃ q, x = .num q := by
  cases x <;> simp [byteAt, Val.part] at h; exact ⟨_, rfl⟩

/-- Whatever write event `e` reads one of the bytes `fp` from, that byte of it is the number `m`'s. -/
def Feeds (e : v.E) (fp : List Loc) (m : Nat) : Prop := ∀ w l, v.G.rf w l e → ∀ j : Nat, fp[j]? = some l →
  ∃ j', (v.G.fp w)[j']? = some l ∧ byteAt (v.G.wv w) j' = .num (bits m (8 * j) 8)

/-- A read all of whose sources hold a number's bytes returns the number. -/
theorem returns {t : Thread ℓ} {i m : Nat} {fp : List Loc} {k : Kind} {e : v.E} (he : v.Access e t i fp k)
    (hk : ∀ n, k ≠ .write n) (lm : m < 2 ^ (8 * fp.length)) (from_ : v.Feeds e fp m) : v.G.rv e = .num m ∧ v.Fed e := by
  have source {w l} (hrf : v.G.rf w l e) : ∃ j, fp[j]? = some l :=
    List.mem_iff_getElem?.mp (he.mem.mp (v.admitted.wf.rf_wf w l e hrf).2.2.2)
  refine ⟨?_, fun w l hrf => let ⟨j, hj⟩ := source hrf; let ⟨_, _, h⟩ := from_ w l hrf j hj; num_of_byteAt h⟩
  have rd := he.reads.mpr hk
  have hrv := v.admitted.wf.rv_wf e rd
  rw [he.fp_eq] at hrv
  have bits8 : ∀ l ∈ fp, (v.G.space l).bits = 8 := by
    intro l hl
    obtain ⟨_, -, -, -, -, -, -, hs, -⟩ := v.index.part.events
    rw [hs]
    rcases he.near l hl with h | ⟨_, _, rfl⟩
    · cases l <;> simp at h
      · subst h; simp [KLaunch.prog, Vars.spaceOf]; split <;> rfl
      · rfl
    · rfl
  have sum : (fp.map fun l => (v.G.space l).bits).sum = 8 * fp.length := by
    rw [List.map_congr_left bits8]; simp [Nat.mul_comm]
  rcases hrv with ⟨hobj, w, l, hrf, hv⟩ | ⟨⟨n, hn, lt⟩, parts⟩
  · obtain ⟨j, hj⟩ := source hrf
    obtain ⟨j', -, h⟩ := from_ w l hrf j hj
    rw [hv] at hobj
    cases hw : v.G.wv w <;> simp [hw, byteAt, Val.part] at h hobj
    simp [Val.obj] at hobj
  rw [hn] at parts ⊢
  rw [sum] at lt
  congr 1
  refine num_eq_of_parts lt lm fun j hj => ?_
  obtain ⟨w, hrf⟩ := v.admitted.wf.rf_total e fp[j] rd (he.mem.mpr (List.getElem_mem _))
  have hj' := List.getElem?_eq_getElem hj
  obtain ⟨j', h1, h2⟩ := from_ w _ hrf j hj'
  have b8 := bits8 _ (List.getElem_mem hj)
  cases hp : (v.G.wv w).part 8 j' with
  | none => simp [byteAt, hp] at h2
  | some b =>
    have := (parts w _ hrf).2 j j' b hj' h1 (by rw [b8]; exact hp)
    rw [b8] at this
    simp [byteAt, hp] at h2
    simp only [Val.part, Option.some.injEq] at this
    rw [this, h2]

include plain in
/-- **A load returns what the memory of its phase holds.** -/
theorem load {mem : Loc → Val} {t : Thread ℓ} {i m : Nat} {fp : List Loc} {e : v.E} (he : v.Access e t i fp .read)
    (hm : Holds mem fp m) (last : ∀ l ∈ fp, v.Last t.1 (rnd (v.rs t) i) l (byteAt (mem l) 0))
    (quiet : ∀ t' j, t'.1 = t.1 → (t' = t → j ≤ i) → rnd (v.rs t') j = rnd (v.rs t) i → ∀ l ∈ fp, ¬v.Wrote t' j l)
    (apart : ∀ t' j, t'.1 ≠ t.1 → ∀ l ∈ fp, ¬v.Wrote t' j l) : v.G.rv e = .num m ∧ v.Fed e := by
  refine v.returns he (by simp) hm.1 fun w l hrf j hj => ?_
  have hl : l ∈ fp := List.mem_of_getElem? hj
  obtain ⟨past, top⟩ := v.source plain he hl hrf (fun t' j h1 h2 h3 => quiet t' j h1 h2 h3 l hl) fun t' j h => apart t' j h l hl
  obtain ⟨_, j', rfl, hj', h⟩ := Last.unique v (last l hl) past top
  refine ⟨j', hj', ?_⟩
  rw [← h, hm.2 j l hj]
  simp [byteAt, Val.part, bits]

end View
end Lachesis.Lockstep
