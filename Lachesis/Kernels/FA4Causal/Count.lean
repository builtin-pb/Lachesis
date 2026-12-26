import Kernels.FA4Causal.Walk

/-! # The lists: their members, their meetings, their order -/

namespace Lachesis.FA4Causal
open Front

variable {k : KLaunch} {q : Call} {c : Nat} {W : World} {w l l' : Nat}

/-! ## Members -/

theorem mem_run {f : Nat → Nat → List Entry} {x : Entry} : ∀ {n j m : Nat}, x ∈ run f n j m → ∃ i m', j ≤ i ∧ i < j + n ∧ x ∈ f i m'
  | 0, _, _, h => by cases h
  | n + 1, j, m, h => by
    rcases List.mem_append.1 h with h | h
    · exact ⟨j, m, le_rfl, by omega, h⟩
    · obtain ⟨i, m', h1, h2, h3⟩ := mem_run h; exact ⟨i, m', by omega, by omega, h3⟩

theorem run_mem {f : Nat → Nat → List Entry} {x : Entry} : ∀ {n j m i : Nat}, j ≤ i → i < j + n → (∀ m', x ∈ f i m') → x ∈ run f n j m
  | 0, _, _, _, h1, h2, _ => by omega
  | n + 1, j, m, i, h1, h2, h => by
    by_cases e : i = j
    · subst e; exact List.mem_append_left _ (h m)
    · exact List.mem_append_right _ (run_mem (by omega) (by omega) h)

theorem mem_only {p : Prop} [Decidable p] {xs : List Entry} {x : Entry} : x ∈ only p xs ↔ p ∧ x ∈ xs := by unfold only; split <;> simp_all

/-! ## Meetings -/

abbrev meetsOf (F : List Entry) : List Entry := F.filter (·.act.site.isSome)

theorem meetsOf_append (F G : List Entry) : meetsOf (F ++ G) = meetsOf F ++ meetsOf G := List.filter_append ..
theorem mets_eq (F : List Entry) : mets F = (meetsOf F).length := rfl

theorem items_append : ∀ (F G : List Entry) (m : Nat), items m (F ++ G) = items m F ++ items (m + mets F) G
  | [], _, _ => rfl
  | a :: F, G, m => by
    have e : m + mets (a :: F) = m + a.act.meets + mets F := by
      unfold mets Act.meets; rw [List.filter_cons]; split <;> simp_all <;> omega
    rw [List.cons_append, items, items_append F G, e]; rfl

theorem of_items {x : Item} : ∀ {F : List Entry} {m : Nat}, x ∈ items m F → x.toEntry ∈ F ∧ m ≤ x.m
  | [], _, h => by cases h
  | a :: F, m, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨.head _, le_rfl⟩
    · obtain ⟨h1, h2⟩ := of_items h; exact ⟨.tail _ h1, by omega⟩

/-- A meeting is where its number says. -/
theorem meeting_at {x : Item} (hs : x.act.site.isSome) : ∀ {F : List Entry} {m : Nat}, x ∈ items m F → (meetsOf F)[x.m - m]? = some x.toEntry
  | [], _, h => by cases h
  | a :: F, m, h => by
    rcases List.mem_cons.1 h with rfl | h
    · rw [meetsOf, List.filter_cons, ite_eq_left hs, Nat.sub_self]; rfl
    · have ih := meeting_at hs h
      obtain ⟨-, h2⟩ := of_items h
      unfold Act.meets at ih h2
      rw [meetsOf, List.filter_cons]
      split
      · rename_i hz
        rw [ite_eq_left hz] at ih h2
        rw [show x.m - m = x.m - (m + 1) + 1 by omega]; exact ih
      · rename_i hz
        rw [ite_eq_right hz] at ih; exact ih

theorem meets_run {f f' : Nat → Nat → List Entry} (h : ∀ j m, meetsOf (f j m) = meetsOf (f' j m)) : ∀ n j m, meetsOf (run f n j m) = meetsOf (run f' n j m)
  | 0, _, _ => rfl
  | n + 1, j, m => by
    unfold run
    rw [meetsOf_append, meetsOf_append, h j m, mets_eq, mets_eq, h j m, meets_run h n]

theorem meets_only {p : Prop} [Decidable p] {xs : List Entry} (h : meetsOf xs = []) : meetsOf (only p xs) = [] := by unfold only; split <;> [exact h; rfl]

theorem meets_skip {a : Entry} {F : List Entry} (h : a.act.site = none) : meetsOf (a :: F) = meetsOf F := by rw [meetsOf, List.filter_cons, h]; rfl
theorem meets_keep {a : Entry} {F : List Entry} (h : a.act.site.isSome) : meetsOf (a :: F) = a :: meetsOf F := by rw [meetsOf, List.filter_cons, ite_eq_left h]

/-- What some lanes alone do is no meeting, so the meetings of a warp's lanes are the same. -/
macro "same" : tactic => `(tactic| (simp only [meetsOf_append, List.filter_cons, List.filter_nil, only, Act.site, Option.isSome_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, apply_ite meetsOf, ite_self] <;> try rfl))

theorem meets_bring (t j s i : Nat) (y : Input) (row : Int) (h b p0 p1 p2 : Nat) : meetsOf (bring W w l t j s i y row h b p0 p1 p2) = meetsOf (bring W w l' t j s i y row h b p0 p1 p2) := by
  unfold bring; same

theorem meets_bringQ (t s u : Nat) (row : Int) (h b p0 p1 p2 : Nat) : meetsOf (bringQ W w l t s u row h b p0 p1 p2) = meetsOf (bringQ W w l' t s u row h b p0 p1 p2) := by
  unfold bringQ; same
theorem meets_part14 (t j : Nat) : meetsOf (part14 k q c W w l t j) = meetsOf (part14 k q c W w l' t j) := by
  unfold part14; dsimp only
  split <;> simp only [meetsOf_append, meets_bring (l := l) (l' := l'), meets_bringQ (l := l) (l' := l')]
theorem meets_step14 (t m : Nat) : meetsOf (step14 k q c W w l t m) = meetsOf (step14 k q c W w l' t m) := by
  unfold step14; dsimp only
  simp only [meetsOf_append, meets_run (fun j _ => meets_part14 (l := l) (l' := l') t j)]; same
theorem meets_eight (t j s u st : Nat) : meetsOf (eight W w l t j s u st) = [] := by
  unfold eight; exact meets_only (by simp [Act.site])
theorem meets_six (t j s u st x y : Nat) (acc : Bool) : meetsOf (six W w l t j s u st x y acc) = [] := by
  unfold six; exact meets_only (by simp [Act.site])
theorem meets_done (t j s p o : Nat) : meetsOf (done_ W w l t j s p o) = [⟨t + 1, j, s, .elect p⟩] := by
  unfold done_; rw [meets_keep rfl, meets_only rfl]
theorem meets_weigh (t j s u st g : Nat) (acc : Bool) (p0 p1 p2 p3 : Nat) (v : Bool) : meetsOf (weigh W w l t j s u st g acc p0 p1 p2 p3 v) = meetsOf (weigh W w l' t j s u st g acc p0 p1 p2 p3 v) := by
  unfold weigh; simp only [meetsOf_append, meets_six]
theorem meets_part12 (t j : Nat) : meetsOf (part12 k q c W w l t j) = meetsOf (part12 k q c W w l' t j) := by
  unfold part12; dsimp only
  split <;> simp only [meetsOf_append, meets_eight, meets_done, meets_weigh (l := l) (l' := l')]
theorem meets_step12 (t m : Nat) : meetsOf (step12 k q c W w l t m) = meetsOf (step12 k q c W w l' t m) := by
  unfold step12; dsimp only
  simp only [meetsOf_append, meets_done, meets_weigh (l := l) (l' := l'), meets_run (fun j _ => meets_part12 (l := l) (l' := l') t j)]
theorem meets_soft (t j g v : Nat) (p : Nat → Nat) : meetsOf (soft W w l t j g v p) = meetsOf (soft W w l' t j g v p) := by
  unfold soft; dsimp only; same
theorem meets_part0 (t j : Nat) : meetsOf (part0 k q c W w l t j) = meetsOf (part0 k q c W w l' t j) := by
  unfold part0; dsimp only
  split
  · rw [meets_skip rfl, meets_skip rfl]; exact meets_soft ..
  · exact meets_soft ..
theorem meets_step0 (t m : Nat) : meetsOf (step0 k q c W w l t m) = meetsOf (step0 k q c W w l' t m) := by
  unfold step0; dsimp only
  simp only [meetsOf_append, meets_run (fun j _ => meets_part0 (l := l) (l' := l') t j)]
theorem meets_step8 (t m : Nat) : meetsOf (step8 k q c W w l t m) = meetsOf (step8 k q c W w l' t m) := by
  unfold step8; dsimp only
  have (p : Prop) [Decidable p] (h b r s : Nat) : meetsOf (only p [⟨t + 1, W.n k q c t, s, .stl h b r⟩]) = [] := meets_only rfl
  simp only [meetsOf_append, this]
theorem meets_start : meetsOf (start W w l) = meetsOf (start W w l') := by
  have key (l : Nat) : ∀ xs : List ((Nat × List Nat × Nat) × Nat), meetsOf (xs.flatMap fun ((p, os, n), i) => ⟨0, 1 + i, 0, .elect p⟩ :: only (l = W.lead w) (os.zipIdx.map fun (o, h) => ⟨0, 1 + i, 1 + h, .init o n⟩)) =
      xs.map fun ((p, _, _), i) => ⟨0, 1 + i, 0, .elect p⟩ := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.flatMap_cons, meetsOf_append, ih, List.map_cons, meets_keep rfl, meets_only (by simp [Act.site])]
      rfl
  unfold start
  by_cases h : w = 0
  · subst h
    have one (l p s : Nat) (a : Entry) (h : a.act.site = none) : meetsOf (⟨0, 21, s, .elect p⟩ :: only (l = W.lead 0) [a]) = [⟨0, 21, s, .elect p⟩] := by
      rw [meets_keep rfl, meets_only (by rw [meets_skip h]; rfl)]
    simp only [↓reduceIte, meetsOf_append, key]
    rw [one _ _ _ _ rfl, one _ _ _ _ rfl, one _ _ _ _ rfl, one _ _ _ _ rfl]
  · simp only [h, ↓reduceIte]
theorem meets_fin14 : meetsOf (fin14 k q c W w l) = meetsOf (fin14 k q c W w l') := by unfold fin14; dsimp only; same

theorem meets_prog : meetsOf (prog k q c W w l) = meetsOf (prog k q c W w l') := by
  have h1 : meetsOf (before W w l) = meetsOf (before W w l') := by unfold before; rw [meetsOf_append, meetsOf_append, meets_start (l := l) (l' := l')]
  have h2 (t m : Nat) : meetsOf (step k q c W w l t m) = meetsOf (step k q c W w l' t m) := by
    unfold step
    split_ifs
    exacts [meets_step0 .., meets_step8 .., meets_step12 .., rfl, meets_step14 .., rfl]
  have h3 : meetsOf (fin k q c W w l) = meetsOf (fin k q c W w l') := by unfold fin; split_ifs; exacts [rfl, rfl, rfl, meets_fin14, rfl]
  unfold prog
  rw [meetsOf_append, meetsOf_append, meetsOf_append, meetsOf_append, h1, mets_eq, mets_eq, h1, h3, meets_run h2]

/-- **Two lanes of a warp are at the same entry when they meet for the same time.** -/
theorem same_meet {x y : Item} (hx : x ∈ items 0 (prog k q c W w l)) (hy : y ∈ items 0 (prog k q c W w l')) (hs : x.act.site.isSome) (hs' : y.act.site.isSome) (hm : x.m = y.m) : x = y := by
  have h1 := meeting_at hs hx
  have h2 := meeting_at hs' hy
  rw [meets_prog (l' := l'), hm, h2] at h1
  cases x; cases y; simp only at hm; subst hm; cases Option.some.inj h1; rfl

theorem item_of_meet {e : Entry} : ∀ {F : List Entry} {m i : Nat}, (meetsOf F)[i]? = some e → (⟨e, m + i⟩ : Item) ∈ items m F
  | [], _, _, h => by simp [meetsOf] at h
  | a :: F, m, i, h => by
    by_cases hs : a.act.site.isSome
    · rw [meets_keep hs] at h
      cases i with
      | zero => cases h; exact .head _
      | succ i =>
        have := item_of_meet (m := m + 1) (F := F) (i := i) (by simpa using h)
        refine .tail _ ?_
        rw [Act.meets, ite_eq_left hs, show m + (i + 1) = m + 1 + i by omega]; exact this
    · rw [meets_skip (by simpa using hs)] at h
      refine .tail _ ?_
      rw [Act.meets, ite_eq_right hs]; exact item_of_meet h

theorem items_lt {x y : Item} : ∀ {F : List Entry} {m : Nat} {I1 I2 : List Item}, items m F = I1 ++ x :: I2 → y ∈ I1 → y.act.site.isSome → y.m < x.m
  | [], _, I1, I2, h, _, _ => by simp [items] at h
  | a :: F, m, [], I2, h, hy, _ => by cases hy
  | a :: F, m, z :: I1, I2, h, hy, hs => by
    simp only [items, List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    rcases List.mem_cons.1 hy with rfl | hy
    · have := (of_items (show x ∈ items (m + a.act.meets) F by rw [h]; simp)).2
      have e : a.act.meets = 1 := by rw [Act.meets, ite_eq_left hs]
      simp only at *; omega
    · exact items_lt h hy hs

theorem items_split {x : Item} : ∀ {F : List Entry} {m : Nat} {I1 I2 : List Item}, items m F = I1 ++ x :: I2 → F = I1.map (·.toEntry) ++ x.toEntry :: I2.map (·.toEntry) ∧ (x.m = m ∨ ∃ y ∈ I1, y.act.site.isSome ∧ y.m + 1 = x.m)
  | [], _, I1, I2, h => by simp [items] at h
  | a :: F, m, [], I2, h => by
    simp only [items, List.nil_append, List.cons.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨?_, .inl rfl⟩
    simp only [List.map_nil, List.nil_append, List.cons.injEq, true_and]
    generalize m + a.act.meets = m'
    clear * -
    induction F generalizing m' with
    | nil => rfl
    | cons b F ih => simp only [items, List.map_cons, List.cons.injEq, true_and]; exact ih _
  | a :: F, m, y :: I1, I2, h => by
    simp only [items, List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨h1, h2⟩ := items_split h
    refine ⟨by rw [h1]; simp, ?_⟩
    rcases h2 with h2 | ⟨y, hy, h2⟩
    · by_cases hs : a.act.site.isSome
      · exact .inr ⟨⟨a, m⟩, .head _, hs, by rw [h2, Act.meets, ite_eq_left hs]⟩
      · exact .inl (by rw [h2, Act.meets, ite_eq_right hs]; rfl)
    · exact .inr ⟨y, .tail _ hy, h2⟩

end Lachesis.FA4Causal
