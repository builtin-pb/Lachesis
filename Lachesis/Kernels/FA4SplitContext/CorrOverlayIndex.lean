import Kernels.FA4SplitContext.CorrOverlaySplit
import Kernels.FA4SplitContext.PreparePositions

/-! # Every final signal lands on the selected matrix issue -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Overlay
open Front Flow Prepare Tile
open Dispatch (Location Record)
variable {S : Launches} {c : FA4SplitContext.Call} {p f : Launched} {t : S.Thread}
  {b u j k m d : Nat} {r : Record} {y : Entry Location} {ι : Nat → Nat}
  {left right : List (Entry Location)}

def Stamped (x u : Nat) (r : Record) :=
  Ev.issue .commit ∈ r.own.flatten ∧
    ∃ v, Access.signal (shared x (160+8*u) 8) (.mb 1 0) v ∈ r.unit.flatten

private theorem late
    (early : ∀ y ∈ left, Site (S.prog.env t) (elect f t) t.2.1.val false y)
    (after : ∀ y ∈ right, Site (S.prog.env t) (elect f t) t.2.1.val true y)
    (get : (left++right)[j]?=some y)
    (shape : y.shape m r) (fire : Stamped t.2.1.val u r) :
    elect f t = (S.prog.env t).lane ∧ left.length ≤ j ∧
    right[j-left.length]?=some y ∧ y.pc=2110+30*u := by
  obtain ⟨issue,v,signal⟩ := fire
  have unit : r.unit ≠ [] := by intro eq; simp [eq] at signal
  rcases lt_or_ge j left.length with before|bound
  · rw [List.getElem?_append_left before] at get
    have bad := (early _ (List.mem_of_getElem? get) shape unit).2.2.1 _ _ issue signal
    cases bad.1
  rw [List.getElem?_append_right bound] at get
  obtain ⟨win,_,pc,_⟩ := after _ (List.mem_of_getElem? get) shape unit
  exact ⟨win,bound,get,(pc _ _ issue signal).2⟩

theorem scheduled (sched : Schedule c p f t b ι) (hu : u<2) :
    ∃ y r, (Matrix.working c p f t b)[ι (5+u)]? = some y ∧
      y.shape 0 r ∧ Stamped t.2.1.val u r := by
  have entry : (sites t.2.1.val)[5+u]? =
      some (Matrix.signal (2110+30*u) t.2.1.val (160+8*u)) := by
    rcases show u=0 ∨ u=1 by omega with rfl|rfl <;> rfl
  let ev := Access.signal (R:=Nat) (shared t.2.1.val (160+8*u) 8) (.mb 1 0) (.num 0)
  exact ⟨_,⟨[[.issue .commit]],[[ev]]⟩,sched.2 _ _ entry,⟨.num 0,rfl⟩,by simp,
    .num 0,by simp [ev]⟩

theorem winner (get : (Matrix.working c p f t b)[j]?=some y)
    (shape : y.shape m r) (unit : r.unit ≠ []) : elect f t = (S.prog.env t).lane := by
  obtain ⟨_,_,eq,early,after,_⟩ := parts c p f t b
  rw [eq] at get
  rcases List.mem_append.mp (List.mem_of_getElem? get) with here|here
  · exact (early _ here shape unit).1
  exact (after _ here shape unit).1

theorem index (sched : Schedule c p f t b ι) (hu : u<2)
    (get : (Matrix.working c p f t b)[j]?=some y)
    (shape : y.shape m r) (fire : Stamped t.2.1.val u r) : j=ι (5+u) := by
  obtain ⟨left,right,eq,early,after,sorted⟩ := parts c p f t b
  obtain ⟨_,_,get',shape',fire'⟩ := scheduled sched hu
  rw [eq] at get get'
  obtain ⟨win,lo,hj,pc⟩ := late early after get shape fire
  obtain ⟨_,lo',hk,pc'⟩ := late early after get' shape' fire'
  have lt := pc_lt (sorted win) hj hk
  have gt := pc_lt (sorted win) hk hj
  omega

theorem query_before (sched : Schedule c p f t b ι) (hu : u<2)
    (get : (Matrix.working c p f t b)[j]?=some y)
    (shape : y.shape m r) (unit : r.unit ≠ [])
    (issue : Ev.issue (.mma d (128,64) false) ∈ r.own.flatten) : j < ι (5+u) := by
  obtain ⟨left,right,eq,early,after,_⟩ := parts c p f t b
  obtain ⟨_,_,get',shape',fire'⟩ := scheduled sched hu
  rw [eq] at get get'
  obtain ⟨_,bound,_⟩ := late early after get' shape' fire'
  refine lt_of_lt_of_le ?_ bound
  by_contra! later
  rw [List.getElem?_append_right later] at get
  cases (after _ (List.mem_of_getElem? get) shape unit).2.1 _ issue

end Lachesis.FA4SplitContext.Corr.Fix.Overlay
#print axioms Lachesis.FA4SplitContext.Corr.Fix.Overlay.query_before
