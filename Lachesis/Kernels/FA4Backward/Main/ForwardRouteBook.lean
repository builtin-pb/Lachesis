import Kernels.FA4Backward.Main.ForwardClear

/-! # Applying synchronized cuts to interval books

A final partial interval is useful at the split between the two
halves of an iteration. At the last turn it can instead be the
beginning of the epilogue. -/

namespace Lachesis.Backward.Main.Forward
open Front Setup Script Named Load

set_option maxRecDepth 12288
set_option maxHeartbeats 1150000

variable {S : Launches} {D : Setup S} {σ : Stall S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {i j n : Nat}
  {P : S.Thread → Prop} {B : Book} {b : S.Thread → Book}
  {l tail : List Act} {f : S.Thread → List Act}

theorem next_page (B : Book) (i : Nat) : B.page (i+1) = B.page i ++ B.turn i := by
  rw [Book.page,List.range'_concat,List.flatMap_append,List.flatMap_singleton,
    zero_add,one_mul]
  rfl

theorem next_base (B : Book) (i : Nat) :
    B.baseAt (i+1) = B.baseAt i + (B.turn i).length := by
  rw [Book.baseAt,next_page,List.length_append,Book.baseAt,Nat.add_assoc]

theorem base_le (B : Book) (le : i ≤ j) : B.baseAt i ≤ B.baseAt j := by
  induction j,le using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => rw [next_base]; exact le_trans ih (Nat.le_add_right ..)

def through (B : Book) (i : Nat) (l : List Act) :=
  B.pre ++ B.page i ++ l

theorem through_length (B : Book) (i : Nat) (l : List Act) :
    (through B i l).length = B.baseAt i + l.length := by
  rw [through,Book.baseAt,List.length_append,List.length_append]

theorem pages (B : Book) (le : i ≤ j) : List.IsPrefix (B.page i) (B.page j) := by
  induction j,le using Nat.le_induction with
  | base => exact ⟨[],by rw [List.append_nil]⟩
  | succ k _ ih =>
    rw [next_page]
    exact ih.trans ⟨_,rfl⟩

theorem through_cut (exact_ : B.Exact (Main.actions D t)) (lo : i < B.count)
    (part : List.IsPrefix l (B.turn i)) :
    List.IsPrefix (through B i l) (Main.actions D t) := by
  obtain ⟨x,eq⟩ := exact_
  obtain ⟨z,hz⟩ := pages B (show i+1 ≤ B.count from lo)
  obtain ⟨y,hy⟩ := part
  rw [next_page] at hz
  refine ⟨y ++ z ++ x,?_⟩
  rw [eq,← hz,← hy]
  simp only [through,List.append_assoc]

theorem crop (path : List.IsPrefix (through B i l) (Main.actions D t)) :
    (Main.actions D t).take (B.baseAt i + l.length) = through B i l := by
  obtain ⟨y,eq⟩ := path
  rw [← through_length,← eq,List.take_left]

theorem votes (x : List.IsPrefix (through B i l) (Main.actions D t)) :
    slot D t (B.baseAt i + l.length) =
      ((B.pre ++ B.page i).filterMap point).length + (l.filterMap point).length := by
  rw [slot,crop x,through,List.filterMap_append,List.length_append]

theorem counts (x : List.IsPrefix (through B i l) (Main.actions D t)) :
    (marks D t (B.baseAt i + l.length)).length =
      ((B.pre ++ B.page i).filterMap mark).length + (l.filterMap mark).length := by
  rw [marks,crop x,through,List.filterMap_append,List.length_append]

def edgeAt (b : S.Thread → Book) (i : Nat) (f : S.Thread → List Act) (t : S.Thread) :=
  (b t).baseAt i + (f t).length

theorem cross (before : σ.Earlier 1)
    (emb : ∀ t, Active D t →
      (schedule (Main.actions D) (finish D) t).Embedding σ.H t (Main.actions D t) (pos t))
    (band : Band D P (edgeAt b i f))
    (prefixes : ∀ ⦃t⦄, Active D t → P t →
      List.IsPrefix (through (b t) i (f t)) (Main.actions D t))
    (start : ∀ ⦃t⦄, Active D t → P t → ∀ k < (b t).pre.length,
      PollAt D t k → ¬Stopped σ D t (pos t) k)
    (earlier : ∀ ⦃t⦄, Active D t → P t → ∀ j < i,
      Clear σ D pos t ((b t).baseAt j) ((b t).turn j))
    (last : ∀ ⦃t⦄, Active D t → P t → Clear σ D pos t ((b t).baseAt i) (f t))
    (h : Active D t) (who : P t) : Passed σ D pos t (edgeAt b i f t) := by
  refine band.advance before emb ?_ h who
  intro u hu w k lt poll
  by_cases prev : k < (b u).pre.length
  · exact start hu w _ prev poll
  have list : Clear σ D pos u (b u).pre.length ((b u).page i ++ f u) :=
    Tagged.append (Tagged.loop (b:=b u) (earlier hu w)) (last hu w)
  refine walk_clear list ?_ (le_of_not_gt prev) ?_ poll
  · intro j a hj
    obtain ⟨ys,eq⟩ := prefixes hu w
    rw [← eq,through,List.append_assoc,List.append_assoc,
      List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left,
      ← List.append_assoc,List.getElem?_append_left (List.getElem?_eq_some_iff.mp hj).1,hj]
  simp only [List.length_append,← Nat.add_assoc]
  exact lt

end Lachesis.Backward.Main.Forward
#print axioms Lachesis.Backward.Main.Forward.cross
