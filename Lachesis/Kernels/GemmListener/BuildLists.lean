import Kernels.GemmListener.AnswersList
import Kernels.GemmListener.Told

/-! # What stands on the lists only once, or only in some places -/

namespace Lachesis.GemmListener
open Front Ans

variable {k : KLaunch} {c w l W : Nat} {a : Nat → Nat} {V : Nat} {x : Entry}

instance (k : KLaunch) (c w l W : Nat) : Decidable (Reads k c w l W) := by unfold Reads; infer_instance

/-- How the barriers of the answers' slots are set up. -/
def slotInits (w : Nat) : List Entry := [⟨0, 0, 178, u4 w, .init (ansAt 0) 1, true⟩, ⟨0, 0, 181, u4 w, .init (backAt 0) 802, true⟩, ⟨0, 0, 183, u4 w, .init (ansAt 1) 1, true⟩, ⟨0, 0, 185, u4 w, .init (backAt 1) 802, true⟩]

/-- Where an entry stands, by its action. -/
def Fits (k : KLaunch) (c w l W V : Nat) (x : Entry) : Prop := (x.lead = true → x.act.isMeet = false ∧ ansOf x = none ∧ (0 < x.v ∨ 9 < x.i)) ∧ match x.act with
  | .clu true => x = op 252 (u6 w) (.clu true)
  | .clu false => x = op 362 (u6 w + 1) (.clu false)
  | .shfl => x.v = 0
  | .ptr => x = op 823 (m0 w + 3) .ptr ∧ w = 0 ∨ x = op 1095 (m0 w + 1) .ptr ∧ 4 ≤ w
  | .alloc => x = op 818 (m0 w) .alloc ∧ w = 0
  | .wbar => x.v = 0 → x = op 819 (m0 w + 1) .wbar ∧ w = 0
  | .barArr id n => x = op 822 (m0 w + 2) (.barArr 6 160) ∧ w = 0 ∧ id = 6 ∧ n = 160
  | .barSync id n => 4 ≤ w ∧ (x = op 1094 (m0 w) (.barSync 6 160) ∧ id = 6 ∧ n = 160 ∨ id = 1 ∧ 0 < x.v)
  | .init o _ => x.v = 0 ∧ x.j = 0 ∧ x.i < 251 ∧ o % 8 = 0 ∧ (208 ≤ o → o < 240 → w = 4 ∧ x ∈ slotInits w)
  | .wait o _ _ _ => 0 < x.v ∧ o % 8 = 0 ∧ (208 ≤ o → o < 240 → (Reads k c w l W ∧ ∃ v < V, x = readE k c w v 0 (.wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta)) ∨
      w = 1 ∧ rk k c = 0 ∧ 224 ≤ o)
  | .arrive r o _ _ _ => 0 < x.v ∧ o % 8 = 0 ∧ (224 ≤ o → o < 240 → r = 0) ∧ (208 ≤ o → o < 224 → w = 1 ∧ rk k c = 0 ∧ l < 4 ∧ ∃ v < V, x = ⟨v + 1, 0, 746, m0 w + v, .arrive l (ansAt (v % 2)) 16 .release .cta, false⟩)
  | .ask _ | .answer .. | .tcld _ | .dealloc | .tcwait | .relinquish | .store .. | .row _ | .colOne _ | .mma .. => 0 < x.v
  | .load _ _ o' _ _ _ _ => 0 < x.v ∧ o' % 8 = 0 ∧ o' < 208
  | .commit o _ | .query o _ _ => 0 < x.v ∧ o % 8 = 0 ∧ (o < 208 ∨ 240 ≤ o)
  | _ => True

/-- What holds of every entry of a list that is written out, one by one. -/
local macro "each" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp only [List.forall_mem_append, List.forall_mem_cons, List.forall_mem_nil, List.forall_mem_map, List.mem_range, all_loop, List.not_mem_nil, false_imp_iff, implies_true, and_true, true_and, Fits, ansOf, Act.isMeet, Bool.false_eq_true, true_imp_iff, forall_const,
    Nat.succ_pos, Nat.zero_lt_succ, $ls,*]
  try (repeat' apply And.intro)
  all_goals try (intros; first | omega | rfl | decide)))

theorem fits_setUp {i m : Nat} {xs : List (Nat × Nat × Nat)} (h : ∀ p ∈ xs, 9 < p.1 ∧ p.1 < 251 ∧ p.2.1 % 8 = 0 ∧ (208 ≤ p.2.1 → p.2.1 < 240 → w = 4 ∧ (⟨0, 0, p.1, m, .init p.2.1 p.2.2, true⟩ : Entry) ∈ slotInits w)) : ∀ x ∈ setUp i m xs, Fits k c w l W V x := by
  intro x hx
  rcases List.mem_cons.1 hx with rfl | hx
  · exact ⟨nofun, trivial⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    obtain ⟨h1, h2, h3, h4⟩ := h p hp
    exact ⟨fun _ => ⟨rfl, rfl, .inr h1⟩, rfl, rfl, h2, h3, h4⟩
theorem fits_ite {q : Prop} [Decidable q] {F : List Entry} (h : q → ∀ x ∈ F, Fits k c w l W V x) : ∀ x ∈ (if q then F else []), Fits k c w l W V x := by split <;> [exact h ‹_›; exact nofun]
theorem fits_opening : ∀ x ∈ opening k c w l W, Fits k c w l W V x := by
  unfold opening
  have one {i m : Nat} {y : Act} (h : Fits k c w l W V (op i m y)) : ∀ x ∈ [op i m y], Fits k c w l W V x := fun x hx => by obtain rfl := List.mem_singleton.1 hx; exact h
  have fence {i m : Nat} : Fits k c w l W V (initFence i m) := ⟨nofun, trivial⟩
  have shfl {i m : Nat} : Fits k c w l W V (op i m .shfl) := ⟨nofun, rfl⟩
  have el {i m : Nat} : Fits k c w l W V (op i m .elect) := ⟨nofun, trivial⟩
  simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, fence, shfl, el, true_and, and_assoc]
  refine ⟨fits_ite fun hw => fits_setUp ?_, fits_ite fun hw => fits_setUp ?_, fits_ite fun hw => fits_setUp ?_, fits_ite fun hw => fits_setUp ?_, fits_ite fun hw => fits_setUp ?_, fits_ite fun hw => fits_setUp ?_, fits_ite fun hw => ?_, ⟨nofun, rfl⟩, nofun, rfl⟩
  · intro p hp
    obtain ⟨s, -, hs, hp⟩ := mem_loop.1 hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (simp only [fullAt, emptyAt]; exact ⟨by omega, by omega, by omega, fun h => by omega⟩)
  · unfold inits1; simp
  · unfold inits3; simp
  · subst hw; simp [inits4, slotInits, ansAt, backAt]
  · simp [inits5, tfullAt, temptyAt]
  · simp [inits6, goAt, askedAt]
  · exact one ⟨nofun, rfl, rfl, (by decide : 249 < 251), by decide, by unfold doneAt; omega⟩
theorem fits_before : ∀ x ∈ before w, Fits k c w l W V x := by
  unfold before op
  split
  · subst w; each [op]; exact .inl trivial
  split
  · each [op]
    all_goals simp [*]
  · each []
theorem fits_reading {v : Nat} (h : Reads k c w l W) (hv : v < V) : ∀ x ∈ reading v (stepR k w) (meetR k c w v) (line5 w), Fits k c w l W V x := by
  intro x hx
  simp only [reading, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact ⟨nofun, Nat.succ_pos _, by unfold ansAt; omega, fun _ _ => .inl ⟨h, v, hv, rfl⟩⟩
  · exact ⟨nofun, Nat.succ_pos _⟩
  · exact ⟨nofun, trivial⟩
  · exact ⟨nofun, trivial⟩
  · exact ⟨nofun, Nat.succ_pos _, by unfold backAt; omega, fun _ _ => rfl, fun _ h => by unfold backAt at h; omega⟩
theorem fits_loading {v : Nat} (hv : v < V) : ∀ x ∈ loading k c 2 l W a v, Fits k c 2 l W V x := by
  unfold loading
  dsimp only
  simp only [List.forall_mem_append]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, fits_reading (w := 2) ⟨nofun, nofun⟩ hv⟩
  · each [all_ite, askedAt, goAt]
  · each [emptyAt]
  · unfold load1
    each [all_ite, fullAt, emptyAt]
  · each []
theorem fits_listening {v : Nat} (hv : v < V) (hr : rk k c % 2 = 1) : ∀ x ∈ listening k c 3 v, Fits k c 3 W W V x := by
  unfold listening
  dsimp only
  simp only [List.forall_mem_append]
  refine ⟨?_, by have := fits_reading (l := W) (W := W) (k := k) (c := c) (w := 3) ⟨nofun, fun _ => ⟨hr, rfl⟩⟩ hv; simpa [stepR, meetR, line5] using this⟩
  unfold hear1
  each [fullAt, emptyAt]
theorem fits_asking {v : Nat} (hv : v < V) (hr : rk k c = 0) : ∀ x ∈ asking 1 l v, Fits k c 1 l W V x := by
  unfold asking
  dsimp only
  simp only [List.forall_mem_append]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, by have := fits_reading (l := l) (W := W) (k := k) (c := c) (w := 1) ⟨fun _ => hr, nofun⟩ hv; simpa [stepR, meetR, line5] using this⟩
  · each [backAt, askedAt, goAt]
  · each [all_ite, ansAt]
    exact fun hl => ⟨by omega, fun h => by omega, fun _ _ => ⟨hr, hl, v, hv, rfl⟩⟩
  · each []
theorem fits_multiplying {v : Nat} (hv : v < V) : ∀ x ∈ multiplying k c 0 v, Fits k c 0 l W V x := by
  have hR : Reads k c 0 l W := ⟨nofun, nofun⟩
  unfold multiplying
  dsimp only
  split
  · simp only [List.forall_mem_append]
    refine ⟨⟨⟨by have := fits_reading (l := l) hR hv; simpa [stepR, meetR, line5, *] using this, ?_⟩, ?_⟩, ?_⟩
    · each [fullAt, temptyAt]
    · unfold mul1
      each [all_ite, fullAt, emptyAt]
    · each [tfullAt]
  · have := fits_reading (l := l) hR hv; simpa [stepR, meetR, line5, *] using this
theorem fits_storing {v : Nat} (hv : v < V) (hw : 4 ≤ w) : ∀ x ∈ storing k c w l a v, Fits k c w l W V x := by
  have hR : Reads k c w l W := ⟨fun h => by omega, fun h => by omega⟩
  have s {q m i : Nat} : ∀ x ∈ scales k v q m i, Fits k c w l W V x := by unfold scales; each [all_ite]
  have s' {q m i i' i'' : Nat} : ∀ x ∈ scaled k c w l a v q m i i' i'', Fits k c w l W V x := by
    unfold scaled; dsimp only; each [all_ite, tfullAt, temptyAt, or_true]
  have s'' {q m i i' : Nat} : ∀ x ∈ copied k c w a v q m i i', Fits k c w l W V x := by unfold copied; dsimp only; each [all_ite, or_true]
  have s3 {m : Nat} : ∀ x ∈ scaleRow k c w l a v m, Fits k c w l W V x := by unfold scaleRow; split <;> [split; skip] <;> each []
  have s4 {m : Nat} : ∀ x ∈ scaleCol k c w l a v m, Fits k c w l W V x := by unfold scaleCol; split <;> [split; skip] <;> each [or_true]
  unfold storing
  dsimp only
  simp only [List.forall_mem_append]
  have s5 {m : Nat} : ∀ x ∈ [(⟨v + 1, 0, 1376, m, .query (tfullAt (v % 4)) (odd (v / 4 + 1)) .cta, false⟩ : Entry)], Fits k c w l W V x := by each [tfullAt]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨by have := fits_reading (l := l) hR hv; simpa [stepR, meetR, line5, show w ≠ 2 by omega, show w ≠ 3 by omega, show w ≠ 1 by omega, show w ≠ 0 by omega] using this, s3⟩, s4⟩, s5⟩, s⟩, s'⟩, s''⟩, s⟩, s'⟩, s''⟩, s⟩, s'⟩, s''⟩, s⟩, s'⟩, s''⟩
theorem fits_visit {v : Nat} (hv : v < V) : ∀ x ∈ visit k c w l W a v, Fits k c w l W V x := by
  unfold visit
  split
  · subst w; exact fits_loading hv
  split
  · rename_i h; obtain ⟨rfl, hr, rfl⟩ := h; exact fits_listening hv hr
  split
  · rename_i h; obtain ⟨rfl, hr⟩ := h; exact fits_asking hv hr
  split
  · subst w; exact fits_multiplying hv
  split
  · exact fits_storing hv ‹_›
  · exact nofun
theorem fits_closing : ∀ x ∈ closing k c w V, Fits k c w l W V x := by
  unfold closing
  dsimp only
  split
  · each [emptyAt]
  split
  · each [backAt]
  split
  · split <;> each [temptyAt, doneAt]
  · each []

theorem stands (h : x ∈ acts k c w l W a V) : Fits k c w l W V x := by
  rcases parts h with h | h | ⟨v, hv, h⟩ | h
  exacts [fits_opening _ h, fits_before _ h, fits_visit hv _ h, fits_closing _ h]

/-! ## Order -/

variable {l' : Nat} {a' : Nat → Nat} {V' : Nat} {y : Entry}

theorem Entry.lt_asymm (h : x.lt y) : ¬y.lt x := by unfold Entry.lt at *; omega
theorem Entry.lt_trans {z : Entry} (h : x.lt y) (h' : y.lt z) : x.lt z := by unfold Entry.lt at *; omega

/-- Two entries of a list are the same, or one comes before the other, with its meetings. -/
theorem apart_ (hx : x ∈ acts k c w l W a V) (hy : y ∈ acts k c w l W a V) : x = y ∨ (x.lt y ∧ x.m ≤ y.m ∧ (x.act.isMeet = true → x.m < y.m)) ∨ y.lt x ∧ y.m ≤ x.m ∧ (y.act.isMeet = true → y.m < x.m) := by
  obtain ⟨_, h⟩ := run_acts k c w l W a V
  have h := h.pairwise
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
  rcases Nat.lt_trichotomy i j with e | rfl | e
  · exact .inr (.inl (List.pairwise_iff_getElem.1 h _ _ hi hj e))
  · exact .inl rfl
  · exact .inr (.inr (List.pairwise_iff_getElem.1 h _ _ hj hi e))
theorem meet_uniq (hx : x ∈ acts k c w l W a V) (hy : y ∈ acts k c w l W a V) (h1 : x.act.isMeet = true) (h2 : y.act.isMeet = true) (hm : x.m = y.m) : x = y := by
  rcases apart_ hx hy with h | h | h
  · exact h
  · have := h.2.2 h1; omega
  · have := h.2.2 h2; omega

/-- What the opening has. -/
theorem opens (hx : x ∈ acts k c w l W a V) (hv : x.v = 0) : x ∈ opening k c w l W ∧ x.j = 0 ∧ x.i < 363 ∨ x ∈ before w := by
  unfold acts at hx
  rw [List.mem_append, List.mem_append, List.mem_append] at hx
  rcases hx with ((hx | hx) | hx) | hx
  · have := ((run_opening k c w l W).at hx).2.1
    refine .inl ⟨hx, ?_⟩
    unfold Spot.le at this; dsimp only at this; omega
  · exact .inr hx
  · exfalso
    obtain ⟨v, -, -, h⟩ := mem_loop.1 hx
    have := ((run_visit k c w l W a v).at h).1
    unfold Spot.le at this; dsimp only at this; omega
  · exfalso
    obtain ⟨_, h⟩ := run_closing k c w V
    have := (h.at hx).1
    unfold Spot.le at this; dsimp only at this; omega

/-- The meetings of the opening are every lane's. -/
theorem same_open (hx : x ∈ acts k c w l W a V) (hv : x.v = 0) (hs : x.act.isMeet = true) : x ∈ acts k c w l' W a' V' := by
  unfold acts
  rcases opens hx hv with ⟨h, -⟩ | h
  · have : x ∈ mts (opening k c w l W) := List.mem_filter.2 ⟨h, hs⟩
    rw [mts_opening k c w l W l'] at this
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_filter.1 this).1))
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))

/-- The base of Tensor Memory is read last in the opening. -/
theorem last_ptr (hx : x ∈ acts k c w l W a V) (hv : x.v = 0) (hy : y ∈ acts k c w l W a V) (ha : y.act = .ptr) : ¬y.lt x := by
  have h1 := (stands hy).2
  rw [ha] at h1; simp only at h1
  intro hlt
  rcases opens hx hv with ⟨-, h0, h⟩ | h
  · rcases h1 with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> (unfold Entry.lt op at hlt; dsimp only at hlt; omega)
  · unfold before at h
    rcases h1 with ⟨rfl, hw⟩ | ⟨rfl, hw⟩
    · rw [ite_eq_left hw] at h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl <;> (unfold Entry.lt op at hlt; dsimp only at hlt; omega)
    · rw [ite_eq_right (by omega), ite_eq_left hw] at h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> (unfold Entry.lt op at hlt; dsimp only at hlt; omega)

/-- The first election, before all that one lane does. -/
abbrev elect0 : Entry := op 9 1 .elect
theorem elect0_mem : elect0 ∈ acts k c w l W a V := by unfold acts opening; simp
theorem elect0_lt (hx : x ∈ acts k c w l W a V) (h : x.lead = true) : elect0.lt x := by
  have := ((stands hx).1 h).2.2
  unfold Entry.lt elect0 op; dsimp only; omega

/-! ## Answers -/

theorem range_loop {st : Nat → List Entry} (h : ∀ v, (st v).filterMap ansOf = [v]) : ∀ n g, (loop st n g).filterMap ansOf = List.range' g n
  | 0, _ => rfl
  | n + 1, g => by rw [loop, List.filterMap_append, h g, range_loop h n, List.range'_succ]; rfl
theorem none_loop {st : Nat → List Entry} (h : ∀ v, (st v).filterMap ansOf = []) : ∀ n g, (loop st n g).filterMap ansOf = []
  | 0, _ => rfl
  | n + 1, g => by rw [loop, List.filterMap_append, h g, none_loop h n]; rfl

theorem ans_none {F : List Entry} (h : ∀ x ∈ F, ansOf x = none) : F.filterMap ansOf = [] := List.filterMap_eq_nil_iff.2 h
theorem ansOf_some {n : Nat} (h : ansOf x = some n) : ∃ s, x.act = .answer s n := by unfold ansOf at h; split at h <;> cases h; exact ⟨_, ‹_›⟩

/-- No answer among the entries of a list that is written out. -/
local macro "none!" : tactic => `(tactic| (
  refine ans_none ?_
  simp only [List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map, all_ite, List.not_mem_nil, false_imp_iff, implies_true, ansOf, and_self]))
theorem ans_load1 {v j g m i : Nat} : (load1 k c l W a v j g m i).filterMap ansOf = [] := by unfold load1; none!
theorem ans_hear1 {v j g m : Nat} : (hear1 k c v j g m).filterMap ansOf = [] := by unfold hear1; none!
theorem ans_mul1 {v j g m : Nat} : (mul1 k v j g m).filterMap ansOf = [] := by unfold mul1; none!
theorem ans_reading {v j m : Nat} {i : Fin 5 → Nat} : (reading v j m i).filterMap ansOf = [v] := rfl
theorem ans_visit (hw : w < 8) (v : Nat) : (visit k c w l W a v).filterMap ansOf = if Reads k c w l W then [v] else [] := by
  have e {A B : List Entry} (h : A.filterMap ansOf = []) (h' : B.filterMap ansOf = [v]) : (A ++ B).filterMap ansOf = [v] := by rw [List.filterMap_append, h, h']; rfl
  have e' {A B : List Entry} (h : A.filterMap ansOf = [v]) (h' : B.filterMap ansOf = []) : (A ++ B).filterMap ansOf = [v] := by rw [List.filterMap_append, h, h']; rfl
  have e0 {A B : List Entry} (h : A.filterMap ansOf = []) (h' : B.filterMap ansOf = []) : (A ++ B).filterMap ansOf = [] := by rw [List.filterMap_append, h, h']; rfl
  unfold visit
  by_cases h2 : w = 2
  · subst h2
    rw [ite_eq_left rfl, ite_eq_left (by simp [Reads])]
    exact e (e0 (e0 (e0 (by none!) (by none!)) (none_loop (fun _ => ans_load1) _ _)) (by none!)) ans_reading
  by_cases h3 : w = 3
  · subst h3
    by_cases h : rk k c % 2 = 1 ∧ l = W
    · rw [ite_eq_right h2, ite_eq_left ⟨rfl, h⟩, ite_eq_left (by simp [Reads, h])]
      exact e (none_loop (fun _ => ans_hear1) _ _) ans_reading
    · simp [h, Reads]
  by_cases h1 : w = 1
  · subst h1
    by_cases hr : rk k c = 0
    · rw [ite_eq_right h2, ite_eq_right (fun h => h3 h.1), ite_eq_left ⟨rfl, hr⟩, ite_eq_left (by simp [Reads, hr])]
      exact e (e0 (e0 (by none!) (by none!)) (by none!)) ans_reading
    · simp [hr, Reads]
  by_cases h0 : w = 0
  · subst h0
    rw [ite_eq_right h2, ite_eq_right (fun h => h3 h.1), ite_eq_right (by simp), ite_eq_left rfl, ite_eq_left (by simp [Reads])]
    unfold multiplying; dsimp only
    split
    · exact e' (e' (e' ans_reading (by none!)) (none_loop (fun _ => ans_mul1) _ _)) (by none!)
    · exact ans_reading
  · have h4 : 4 ≤ w := by omega
    rw [ite_eq_right h2, ite_eq_right (fun h => h3 h.1), ite_eq_right (fun h => h1 h.1), ite_eq_right h0, ite_eq_left h4, ite_eq_left (show Reads k c w l W from ⟨fun h => (h1 h).elim, fun h => (h3 h).elim⟩)]
    have s {q m i : Nat} : (scales k v q m i).filterMap ansOf = [] := by unfold scales; none!
    have s' {q m i i' i'' : Nat} : (scaled k c w l a v q m i i' i'').filterMap ansOf = [] := by unfold scaled; dsimp only; none!
    have s'' {q m i i' : Nat} : (copied k c w a v q m i i').filterMap ansOf = [] := by unfold copied; dsimp only; none!
    have s3 {m : Nat} : (scaleRow k c w l a v m).filterMap ansOf = [] := by unfold scaleRow; split <;> [split; skip] <;> none!
    have s4 {m : Nat} : (scaleCol k c w l a v m).filterMap ansOf = [] := by unfold scaleCol; split <;> [split; skip] <;> none!
    exact e' (e' (e' (e' (e' (e' (e' (e' (e' (e' (e' (e' (e' (e' (e' ans_reading s3) s4) rfl) s) s') s'') s) s') s'') s) s') s'') s) s') s''

/-- **A thread's answers are numbered from 0 on**; the threads that read them read one a square. -/
theorem acts_answers (hw : w < 8) : (acts k c w l W a V).filterMap ansOf = List.range' 0 (if Reads k c w l W then V else 0) := by
  have h0 {F : List Entry} (h : ∀ x ∈ F, x ∈ acts k c w l W a V) (hv : ∀ x ∈ F, x.v = 0 ∨ x.v = V + 1) : F.filterMap ansOf = [] := ans_none fun x hx => by
    cases e : ansOf x with
    | none => rfl
    | some n =>
      obtain ⟨s, e⟩ := ansOf_some e
      have := only (h x hx); unfold Only at this; rw [e] at this
      obtain ⟨-, v, hv', rfl⟩ := this
      rcases hv _ hx with h | h <;> simp only [readE] at h <;> omega
  have e : acts k c w l W a V = opening k c w l W ++ before w ++ loop (visit k c w l W a) V 0 ++ closing k c w V := rfl
  rw [e, List.filterMap_append, List.filterMap_append, h0 (F := opening k c w l W ++ before w) (fun x hx => by rw [e]; simp only [List.mem_append] at hx ⊢; exact .inl (.inl hx)) ?_, h0 (F := closing k c w V) (fun x hx => by rw [e]; exact List.mem_append_right _ hx) ?_]
  · rw [List.nil_append, List.append_nil]
    split
    · exact range_loop (fun v => by rw [ans_visit hw, ite_eq_left ‹_›]) _ _
    · rw [none_loop (fun v => by rw [ans_visit hw, ite_eq_right ‹_›])]; rfl
  · intro x hx
    obtain ⟨_, h⟩ := run_closing k c w V
    have := h.at hx
    unfold Spot.le at this; dsimp only at this; omega
  · intro x hx
    have := ((run_opening k c w l W).append (run_before k c w)).at hx
    unfold Spot.le at this; dsimp only at this
    rcases List.mem_append.1 hx with hx | hx
    · have := (run_opening k c w l W).at hx; unfold Spot.le at this; dsimp only at this; omega
    · unfold before at hx; split at hx
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> exact .inl rfl
      · split at hx
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> exact .inl rfl
        · cases hx
end Lachesis.GemmListener
