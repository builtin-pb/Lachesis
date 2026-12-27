import Kernels.MoeDispatch.Reads.Dispatch
import Kernels.MoeDispatch.Reads.Local
import Kernels.MoeDispatch.Reads.Combine

/-! # Every reader of a global byte -/

namespace Lachesis.Dispatch.History.Sends
open Front Exec
variable {S : Launches} {C : Calls} {H : History S C} {route : Combine.Router}
    {m b : Nat} {e : H.E} (D : H.Sends) (R : H.Ready) (A : Combine.Replay H route)
include R A

theorem load (rd : H.X.Reads e) (ni : ¬H.X.IsInit e) (hit : H.X.In e (byte m b)) :
    D.Load m b e (Area.atByte C.capacity m b) := by
  obtain ⟨t,i,k,g⟩ := H.byte_event ni hit
  have h := Nat.mod_lt (t.1.val/8) (by decide : 0 < 6)
  generalize h' : t.1.val/8%6=s at h
  interval_cases s
  · exact D.prepare_load rd hit R h' (R.prepares h' g)
  · exact D.dispatch_load rd hit h' g
  · exact D.sanitize_load rd hit h' (R.sanitizes h' g)
  · exact D.expert_load rd hit h' g (R.experts h' g)
  · exact D.stage_load rd hit h' g (R.stages h' g)
  · exact D.combine_load (A.plans R) rd hit h' g

theorem load_by_area {z : Area} (tag : Area.atByte C.capacity m b=z)
    (rd : H.X.Reads e) (ni : ¬H.X.IsInit e) (hit : H.X.In e (byte m b)) : D.Load m b e z :=
  tag ▸ D.load R A rd ni hit

end Lachesis.Dispatch.History.Sends
#print axioms Lachesis.Dispatch.History.Sends.load
