import Kernels.FA4Causal.Asc

/-! # The votes of a trace -/

namespace Lachesis.FA4Causal
open Front

variable {k : KLaunch} {q : Call} {c : Nat} {W : World} {w l : Nat}

theorem items_run {f : Nat → Nat → List Entry} {P : Item → Prop} (h : ∀ j m, ∀ y ∈ items m (f j m), P y) : ∀ n j m, ∀ y ∈ items m (run f n j m), P y
  | 0, _, _, _, hy => by cases hy
  | n + 1, j, m, y, hy => by
    unfold run at hy
    rw [items_append] at hy
    rcases List.mem_append.1 hy with hy | hy
    · exact h j m y hy
    · exact items_run h n _ _ y hy

/-- A vote goes as the world says of the warp's meeting. -/
def Votes (W : World) (w : Nat) (y : Item) : Prop := match y.act with | .vote _ f => f = W.hot w y.m | _ => True
/-- There is no vote. -/
structure Mute (F : List Entry) : Prop where
  all : ∀ x ∈ F, match x.act with | .vote .. => False | _ => True
theorem Mute.append {F G : List Entry} (h : Mute F) (h' : Mute G) : Mute (F ++ G) := ⟨fun x hx => (List.mem_append.1 hx).elim (h.all x) (h'.all x)⟩
theorem Mute.cons {x : Entry} {F : List Entry} (h : match x.act with | .vote .. => False | _ => True) (h' : Mute F) : Mute (x :: F) := ⟨fun y hy => by rcases List.mem_cons.1 hy with rfl | hy <;> [exact h; exact h'.all y hy]⟩
theorem Mute.nil : Mute [] := ⟨fun x hx => by cases hx⟩
theorem Mute.only {p : Prop} [Decidable p] {F : List Entry} (h : Mute F) : Mute (only p F) := ⟨fun x hx => h.all x (mem_only.1 hx).2⟩
theorem Mute.items {F : List Entry} (h : Mute F) (m : Nat) : ∀ y ∈ items m F, Votes W w y := fun y hy => by
  have := h.all _ (of_items hy).1
  unfold Votes; revert this; cases y.act <;> simp
theorem Mute.run {f : Nat → Nat → List Entry} (h : ∀ j m, Mute (f j m)) (n j m : Nat) : Mute (run f n j m) := ⟨fun x hx => by
  obtain ⟨i, m', -, -, hx⟩ := mem_run hx; exact (h i m').all x hx⟩
macro "mute" : tactic => `(tactic| (repeat' first | exact Mute.nil | apply Mute.append | refine Mute.cons trivial ?_ | apply Mute.only))

/-- All the items of two stretches. -/
theorem items_both {F G : List Entry} {m : Nat} (h : ∀ y ∈ items m F, Votes W w y) (h' : ∀ y ∈ items (m + mets F) G, Votes W w y) : ∀ y ∈ items m (F ++ G), Votes W w y := by
  rw [items_append]; exact fun y hy => (List.mem_append.1 hy).elim (h y) (h' y)

theorem votes_scale (t j u m p0 p1 p2 p3 : Nat) (p : List (Nat × Nat)) : ∀ y ∈ items m (scale_ W w t j u m p0 p1 p2 p3 p), Votes W w y := by
  unfold scale_; dsimp only
  refine items_both (items_both ?_ (Mute.items ?_ _)) (Mute.items (by mute) _)
  · intro y hy
    simp only [items, Act.meets, Act.site, Option.isSome_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> first | exact trivial | exact rfl
  · split
    · refine .cons trivial (.append ⟨fun x hx => ?_⟩ (by mute))
      obtain ⟨⟨⟨_, _⟩, _⟩, -, hx⟩ := List.mem_flatMap.1 hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> trivial
    · exact .nil
theorem mute_lay (t n u p0 p1 : Nat) (p : List Nat) : Mute (layOut w t n u p0 p1 p) := by
  unfold layOut; dsimp only
  refine .append (.append (by mute) ⟨fun x hx => ?_⟩) (by mute)
  obtain ⟨⟨_, _⟩, -, hx⟩ := List.mem_flatMap.1 hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> trivial
theorem votes8 (t m : Nat) : ∀ y ∈ items m (step8 k q c W w l t m), Votes W w y := by
  unfold step8; dsimp only
  simp only [List.append_assoc]
  refine items_both (items_run (fun j m => ?_) _ _ _) (Mute.items ?_ _)
  · unfold part8; dsimp only
    split
    · exact Mute.items (by mute) _
    · exact items_both (votes_scale _ _ _ _ _ _ _ _ _) (votes_scale _ _ _ _ _ _ _ _ _)
  · exact .append (mute_lay ..) (.append (mute_lay ..) (.append (by mute) (.append (by mute) (by unfold answer; mute))))

theorem votes_prog (h1 : 8 ≤ w) (h2 : w < 12) : ∀ y ∈ items 0 (prog k q c W w l), Votes W w y := by
  unfold prog
  refine items_both (items_both ?_ ?_) (Mute.items ?_ _)
  · refine Mute.items ?_ _
    unfold before start
    rw [ite_eq_right (show ¬w = 0 by omega), ite_eq_right (show ¬w = 0 by omega), ite_eq_right (show ¬12 ≤ w by omega), ite_eq_right (show ¬w < 8 by omega), ite_eq_left h2]
    unfold start8; mute
  · rw [Nat.zero_add]
    refine items_run (fun t m => ?_) _ _ _
    unfold step
    rw [ite_eq_right (show ¬w < 8 by omega), ite_eq_left h2]
    exact votes8 _ _
  · unfold fin
    rw [ite_eq_right (show ¬w < 8 by omega), ite_eq_left h2]
    unfold fin8; mute

/-! ## The warps that do not vote -/

theorem mute_answer (t j s : Nat) : Mute (answer W t j s) := by unfold answer; mute
theorem mute_bring (t j s i : Nat) (y : Input) (row : Int) (h b p0 p1 p2 : Nat) : Mute (bring W w l t j s i y row h b p0 p1 p2) := by unfold bring; mute
theorem mute_bringQ (t s u : Nat) (row : Int) (h b p0 p1 p2 : Nat) : Mute (bringQ W w l t s u row h b p0 p1 p2) := by unfold bringQ; mute
theorem mute14 (t m : Nat) : Mute (step14 k q c W 14 l t m) := by
  unfold step14; dsimp only
  refine .append (.append (.append (.append (.append (.run (fun j m => ?_) _ _ _) ?_) ?_) ?_) ?_) (mute_answer ..) <;> [skip; mute; mute; mute; mute]
  unfold part14; dsimp only
  split
  · exact .append (.append (.append (mute_bring ..) (mute_bringQ ..)) (mute_bringQ ..)) (mute_bring ..)
  · exact .append (mute_bring ..) (mute_bring ..)
theorem mute_eight (t j s u st : Nat) : Mute (eight W w l t j s u st) := .only ⟨fun x hx => by obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx; trivial⟩
theorem mute_six (t j s u st x y : Nat) (acc : Bool) : Mute (six W w l t j s u st x y acc) := .only ⟨fun x hx => by obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx; trivial⟩
theorem mute_done (t j s p o : Nat) : Mute (done_ W w l t j s p o) := by unfold done_; mute
theorem mute_weigh (t j s u st g : Nat) (acc : Bool) (p0 p1 p2 p3 : Nat) (v : Bool) : Mute (weigh W w l t j s u st g acc p0 p1 p2 p3 v) := by
  unfold weigh
  refine .append (.append (.append (.append (.append ?_ ?_) ?_) (mute_six ..)) ?_) (mute_six ..)
  · mute
  · split <;> mute
  · mute
  · mute
theorem mute12 (t m : Nat) : Mute (step12 k q c W 12 l t m) := by
  unfold step12; dsimp only
  refine .append (.append (.append (.append (.append (.append (.append (.append (.append (.run (fun j m => ?_) _ _ _) (mute_done ..)) (mute_done ..)) ?_) (mute_weigh ..)) (mute_done ..)) (mute_weigh ..)) (mute_done ..)) (mute_done ..)) (mute_answer ..) <;> [skip; mute]
  unfold part12; dsimp only
  split <;> repeat' first | exact mute_done .. | exact mute_eight .. | exact mute_weigh .. | exact .nil | apply Mute.append | refine Mute.cons trivial ?_
theorem mute_soft (t j g v : Nat) (p : Nat → Nat) : Mute (soft W w l t j g v p) := by
  unfold soft; dsimp only
  refine .append (.append (.append (.append ?_ ?_) ?_) ?_) ?_ <;> [mute; (split <;> mute); mute; mute; mute]
theorem mute0 (t m : Nat) : Mute (step0 k q c W w l t m) := by
  unfold step0; dsimp only
  refine .append (.append (.run (fun j m => ?_) _ _ _) ?_) (mute_answer ..) <;> [skip; mute]
  unfold part0; dsimp only
  split
  · exact .cons trivial (mute_soft ..)
  · exact mute_soft ..
theorem mute13 (t m : Nat) : Mute (step13 k q c W t m) := by unfold step13; dsimp only; exact .append (by mute) (mute_answer ..)
theorem mute_start : Mute (start W w l) := by
  unfold start
  by_cases h : w = 0
  · subst h
    simp only [↓reduceIte, inits, List.zipIdx_cons, List.zipIdx_nil, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, Nat.not_succ_le_zero, List.append_nil]
    mute
  · simp only [h, ↓reduceIte, List.append_nil]
    split <;> mute
theorem mute_prog (hw : w < 16) (h8 : ¬(8 ≤ w ∧ w < 12)) : Mute (prog k q c W w l) := by
  unfold prog
  refine .append (.append ?_ (.run (fun t m => ?_) _ _ _)) ?_
  · unfold before
    refine .append mute_start ?_
    split_ifs
    · unfold start0; mute
    · omega
    · unfold start12; mute
    · exact .nil
  · unfold step
    split_ifs
    · exact mute0 ..
    · omega
    · subst w; exact mute12 ..
    · exact mute13 ..
    · subst w; exact mute14 ..
    · exact mute_answer ..
  · unfold fin
    split_ifs
    · unfold fin0; mute
    · omega
    · unfold fin12; mute
    · unfold fin14; dsimp only; mute
    · exact .nil

/-- An item is known by its place. -/
theorem item_at (hw : w < 16) {F1 F2 : List Entry} {x : Entry} {y : Item} (h : prog k q c W w l = F1 ++ x :: F2) (hy : y ∈ items 0 (prog k q c W w l)) (hp : y.place = x.place) : y.m = mets F1 := by
  have ha := asc (k := k) (q := q) (c := c) (W := W) (l := l) hw
  rw [h] at ha hy
  rw [items_append, Nat.zero_add] at hy
  rw [List.pairwise_append] at ha
  obtain ⟨-, h2, h3⟩ := ha
  have ne {a b : Entry} (h : a.lt b) (e : a.place = b.place) : False := by
    unfold Entry.lt at h; simp only [Entry.place, Prod.mk.injEq] at e; omega
  rcases List.mem_append.1 hy with hy | hy
  · exact (ne (h3 _ (of_items hy).1 x (.head _)) hp).elim
  · rcases List.mem_cons.1 hy with rfl | hy
    · rfl
    · exact (ne ((List.pairwise_cons.1 h2).1 _ (of_items hy).1) hp.symm).elim

/-- **All votes of a trace** go as the world says. -/
theorem vote_hot (hw : w < 16) {y : Item} {p : Nat} {f : Bool} (hy : y ∈ items 0 (prog k q c W w l)) (ha : y.act = .vote p f) : f = W.hot w y.m := by
  have : Votes W w y := if h8 : 8 ≤ w ∧ w < 12 then votes_prog h8.1 h8.2 y hy else (mute_prog hw h8).items 0 y hy
  rw [Votes, ha] at this; exact this

end Lachesis.FA4Causal
