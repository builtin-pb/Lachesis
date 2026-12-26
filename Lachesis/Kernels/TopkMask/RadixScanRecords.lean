import Kernels.TopkMask.RadixLocalRecords

/-! # The two barrier intervals of each scan stage

Store a full list even after a bad rendezvous. The real prefix can end
early only at a recorded failed barrier. -/

namespace Lachesis.TopkMask.Radix
open Front

variable {S : Launches} {t : S.Thread}

def advance (o : Replies) : Replies := fun i => o (i+1)

theorem before {pre xs ys : Actions} {pc m : Nat} {tail : Route} {o : Replies}
    (h : xs = pre ++ Bar.sync (S.prog.env t) pc tail m o)
    (next : Cut (tail (m+1) (advance o)) ys) :
    Cut xs ((pre ++ Bar.item t pc m (o 0).1) ++ ys) := by
  rw [h,List.append_assoc]
  exact Cut.front _ ((Bar.cut _ _ _ _ _).trans (Cut.front _ next))

namespace Scan

structure Data where
  self : Told × Pick
  other : Told × Pick
  first : Told
  last : Told

variable (t : S.Thread) (a : Nat)

def loads (x y : Told × Pick) : Actions :=
  let u := t.2.2.val
  if u < 256 then
    (pc a + 3, Action.reads [word t u] x.1) ::
      if u+2^a < 256 then [(pc a + 5, Action.reads [word t (u+2^a)] y.1)]
      else []
  else []

def value (x y : Told × Pick) : Nat :=
  let u := t.2.2.val
  if u < 256 then
    if u+2^a < 256 then AluOp.apply (.add 32) [loaded y 0,loaded x 0]
    else loaded x 0
  else 0

def save (v : Nat) : Actions :=
  if t.2.2.val < 256 then
    [(pc a + 9, Action.writes .weak [word t t.2.2.val] [v])]
  else []

def Data.actions (x : Data) (t : S.Thread) (a m : Nat) : Actions :=
  (loads t a x.self x.other ++ Bar.item t (readEnd a) m x.first) ++
  (save t a (value t a x.self x.other) ++ Bar.item t (writeEnd a) (m+1) x.last)

private theorem read_eq (tail : Route) (m : Nat) (o : Replies) :
    ∃ s, stage t a tail m o = loads t a (o 0) (o 1) ++
      finish t a (value t a (o 0) (o 1)) tail m s := by
  dsimp only [stage,loads,value]
  by_cases hu : t.2.2.val < 256
  · simp only [hu,↓reduceIte]
    by_cases near : t.2.2.val + 2^a < 256
    · exact ⟨advance (advance o),by simp only [near,↓reduceIte]; rfl⟩
    · exact ⟨advance o,by simp only [near,↓reduceIte]; rfl⟩
  · exact ⟨o,by simp only [hu,↓reduceIte]; rfl⟩

private theorem stage_records (tail : Route) (m : Nat) (o : Replies) :
    ∃ (x : Data) (w : Replies), Cut (stage t a tail m o) (x.actions t a m ++ tail (m+2) w) := by
  obtain ⟨s,eq⟩ := read_eq t a tail m o
  let v := value t a (o 0) (o 1)
  let last := Bar.sync (S.prog.env t) (writeEnd a) tail
  let put := if t.2.2.val < 256 then
    Script.put (pc a+9) (Action.writes .weak [word t t.2.2.val] [v]) last else last
  refine ⟨⟨o 0,o 1,(s 0).1,(advance s 0).1⟩, advance (advance s), ?_⟩
  dsimp only [Data.actions]
  rw [List.append_assoc]
  refine before (o := s) (tail := put) eq ?_
  refine before (o := advance s) (tail := tail) ?_ (Cut.refl _)
  unfold put save
  split <;> rfl

private theorem fold (tail : Route) (m count : Nat) (o : Replies) :
    ∃ (x : Nat → Data) (w : Replies), Cut (script t tail a count (m+2*a) o)
      ((List.range' a count).flatMap (fun b => (x b).actions t b (m+2*b)) ++
        tail (m+2*(a+count)) w) := by
  induction count generalizing a o with
  | zero => exact ⟨fun _ => ⟨o 0,o 1,(o 0).1,(o 1).1⟩,o,Cut.refl _⟩
  | succ count ih =>
    obtain ⟨x, w, head⟩ := stage_records t a (script t tail (a+1) count) (m+2*a) o
    obtain ⟨y, z, rest⟩ := ih (a+1) w
    let data := fun b => if b = a then x else y b
    have suffix : (List.range' (a+1) count).flatMap (fun b => (data b).actions t b (m+2*b)) =
        (List.range' (a+1) count).flatMap (fun b => (y b).actions t b (m+2*b)) := by
      apply List.flatMap_congr
      intro b hb
      have := List.left_le_of_mem_range' hb
      rw [show data b = y b from ite_eq_right (by omega)]
    refine ⟨data,z,?_⟩
    rw [script,List.range'_succ,List.flatMap_cons,suffix,List.append_assoc,
      show data a = x from ite_eq_left rfl]
    rw [show m+2*(a+1) = m+2*a+2 by omega, show a+1+count = a+(count+1) by omega] at rest
    exact head.trans (Cut.front _ rest)

theorem records (tail : Route) (m : Nat) (o : Replies) :
    ∃ (x : Nat → Data) (w : Replies), Cut (script t tail 0 8 m o)
      ((List.range 8).flatMap (fun b => (x b).actions t b (m+2*b)) ++ tail (m+16) w) := by
  rw [List.range_eq_range']
  exact fold t 0 tail m 8 o

end Scan
end Lachesis.TopkMask.Radix
#print axioms Lachesis.TopkMask.Radix.Scan.records
