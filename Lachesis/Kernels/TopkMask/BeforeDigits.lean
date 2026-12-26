import Kernels.TopkMask.Setup
import Kernels.TopkMask.Handoff
import Kernels.TopkMask.ProtocolTape

/-! # Setup and copy actions between barriers

The initial meeting on a radix row has a barrier on each side of
prefix initialization. After the poll, both paths have two consecutive
block barriers. -/

namespace Lachesis.TopkMask
open Front
variable {S : Launches}

namespace Copy
def erased (t : S.Thread) (i : Nat) : Actions :=
  if t.2.1.val % 3 = 0 ∧ t.2.2.val < 256 then
    [(194, Action.writes .weak [stateWord t (4 * t.2.2.val + 1024 * ((4*i+4)%3))] [0])]
  else []

def Handoff (t : S.Thread) (i phase m : Nat) (xs : Actions) : Prop :=
  ∃ a x y b c, xs =
    Signal.actions t 174 181 (3*(phase+1)) a x y ++
    Bar.item t Site.copyWait m b ++ Bar.item t Site.copyClear (m+1) c ++ erased t i

theorem handoff_cut (t : S.Thread) (i phase : Nat) (tail : Route) (m : Nat) (o : Replies) :
    ∃ xs o', Handoff t i phase m xs ∧ Cut (handoff t i phase tail m o) (xs ++ tail (m+2) o') := by
  let last := clean t i tail
  let rest := Bar.sync (S.prog.env t) Site.copyClear last
  let q := Bar.sync (S.prog.env t) Site.copyWait rest
  obtain ⟨a,x,y,s,hs⟩ := Signal.records t 174 181 (3*(phase+1)) q m o
  let u := fun j => s (j+1)
  let v := fun j => u (j+1)
  have he : last (m+2) v = erased t i ++ tail (m+2) v := by
    dsimp only [last, clean, erased]
    split <;> rfl
  refine ⟨_,v,⟨a,x,y,(s 0).1,(u 0).1,rfl⟩,?_⟩
  change Cut ((if t.2.2.val = 0 then Signal.mark t 174 (Signal.listen t 181 (3*(phase+1)) q)
    else q) m o) _
  rw [hs, List.append_assoc, List.append_assoc, List.append_assoc, ← he]
  exact Cut.front _ ((Bar.cut t Site.copyWait m rest s).trans
    (Cut.front _ (Bar.cut t Site.copyClear (m+1) last u)))

end Copy

namespace Setup

def aux (t : S.Thread) : Actions :=
  if t.2.1.val % 3 = 0 ∧ t.2.2.val = 0 then
    [(363, ⟨[[.fence (.thread .acqRel .gpu)]], []⟩),
     (366, Action.writes (.strong .release .gpu) [stateWord t 3084] [0])]
  else []

def initial (t : S.Thread) (k : Nat) : Actions :=
  if t.2.2.val = 0 then [(348, Action.writes .weak (Radix.Election.pair t 2048) [0,k])]
  else []

def Start (t : S.Thread) (k phase m : Nat) (xs : Actions) : Prop :=
  ∃ u v a x y b c, xs =
    Bar.item t Site.keys m u ++ initial t k ++ Bar.item t Site.seed (m+1) v ++
    Signal.actions t 352 358 (3*(phase+1)) a x y ++
    Bar.item t Site.startWait (m+2) b ++ Bar.item t Site.aux (m+3) c ++ aux t

private theorem after (t : S.Thread) (phase : Nat) (tail : Route) (m : Nat) (o : Replies) :
    ∃ v a x y b c o', Cut (publish t phase tail m o)
      (Bar.item t Site.seed m v ++ Signal.actions t 352 358 (3*(phase+1)) a x y ++
        Bar.item t Site.startWait (m+1) b ++ Bar.item t Site.aux (m+2) c ++ aux t ++ tail (m+3) o') := by
  let last := zeroAux t tail
  let rest := Bar.sync (S.prog.env t) Site.aux last
  let q := Bar.sync (S.prog.env t) Site.startWait rest
  let w := fun i => o (i+1)
  obtain ⟨a,x,y,s,hs⟩ := Signal.records t 352 358 (3*(phase+1)) q (m+1) w
  let u := fun j => s (j+1)
  let v := fun j => u (j+1)
  have he : last (m+3) v = aux t ++ tail (m+3) v := by
    dsimp only [last, zeroAux, aux]
    split <;> rfl
  refine ⟨(o 0).1,a,x,y,(s 0).1,(u 0).1,v,?_⟩
  refine (Bar.cut t Site.seed m _ o).trans ?_
  simp only [List.append_assoc]
  refine Cut.front _ ?_
  change Cut ((if t.2.2.val = 0 then Signal.mark t 352 (Signal.listen t 358 (3*(phase+1)) q)
    else q) (m+1) w) _
  rw [hs, ← he]
  exact Cut.front _ ((Bar.cut t Site.startWait (m+1) rest s).trans
    (Cut.front _ (Bar.cut t Site.aux (m+2) last u)))

theorem setup_cut (t : S.Thread) (k phase : Nat) (tail : Route) (m : Nat) (o : Replies) :
    ∃ xs o', Start t k phase m xs ∧ Cut (script t k phase tail m o) (xs ++ tail (m+4) o') := by
  let q := publish t phase tail
  let w := fun i => o (i+1)
  let before := if t.2.2.val = 0 then
      Script.put 348 (Action.writes .weak (Radix.Election.pair t 2048) [0,k]) q
    else q
  have hi : before (m+1) w = initial t k ++ q (m+1) w := by
    dsimp only [before, initial]
    split <;> rfl
  obtain ⟨v,a,x,y,b,c,u,ha⟩ := after t phase tail (m+1) w
  refine ⟨_,u,⟨(o 0).1,v,a,x,y,b,c,rfl⟩,(Bar.cut t Site.keys m before o).trans ?_⟩
  rw [show before (m+1) (fun j => o (j+1)) = _ from hi]
  simpa only [List.append_assoc] using Cut.front (Bar.item t Site.keys m (o 0).1)
    (Cut.front (initial t k) ha)

end Setup
end Lachesis.TopkMask
#print axioms Lachesis.TopkMask.Setup.setup_cut
#print axioms Lachesis.TopkMask.Copy.handoff_cut
