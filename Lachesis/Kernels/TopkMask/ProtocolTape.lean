import Kernels.TopkMask.Tape
import Kernels.TopkMask.Signal

/-! # Actions at a meeting of three blocks -/

namespace Lachesis.TopkMask.Signal
open Front

variable {S : Launches}

def actions (t : S.Thread) (f spin threshold : Nat) (a x y : Val) : Actions :=
  if t.2.2.val = 0 then
    [(f, ⟨[[.fence (.thread .acqRel .gpu)]], []⟩),
     (f+2, Action.add (stateWord t 3080) 1 a false),
     (spin, Action.waiting (stateWord t 3080) threshold x y)]
  else []

theorem records (t : S.Thread) (f spin threshold : Nat) (tail : Route) (m : Nat) (o : Replies) :
    ∃ a x y o', (if t.2.2.val = 0 then mark t f (listen t spin threshold tail) else tail) m o =
      actions t f spin threshold a x y ++ tail m o' := by
  refine ⟨(o 0).1.own 0, (o 1).1.own 0, (o 1).1.own 1, ?_⟩
  unfold actions
  split
  · exact ⟨fun i => o (i+1+1), rfl⟩
  · exact ⟨o,rfl⟩

end Lachesis.TopkMask.Signal
#print axioms Lachesis.TopkMask.Signal.records
