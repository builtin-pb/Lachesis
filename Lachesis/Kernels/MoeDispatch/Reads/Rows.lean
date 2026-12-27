import Kernels.MoeDispatch.Reads.All
import Kernels.MoeDispatch.Combine.Regions

/-! # The two global allocations consumed by combine

Output is write-only and private to one call. The contribution
workspace can be read only by combine. -/

namespace Lachesis.Dispatch.History.Sends
open Front Exec
variable {S : Launches} {C : Calls} {H : History S C} {route : Combine.Router}
    (D : H.Sends) (R : H.Ready) (A : Combine.Replay H route)
include D R A

theorem output_only : H.OutputOnly := by
  intro j r b f _ hr ni mem hit
  rcases mem with rd|wr
  · cases D.load_by_area R A (Area.private_at j r b (by decide : 6 < 7)) rd ni hit with
    | input _ _ hp _ => omega
  cases D.by_area R (Area.private_at j r b (by decide : 6 < 7)) wr ni hit with
  | @output t i k code rank act =>
    have eq := Area.private_eq hr (by omega : t.1.val%8 < 8) (by decide : 6 < 7)
      (by decide : 6 < 7) rank
    exact ⟨t,i,k,by unfold Dispatch.launch; omega,act⟩

theorem pull_only : H.PullOnly := by
  intro q b e hq lo _ ni rd hit
  cases D.load_by_area R A (Area.at_returns hq lo) rd ni hit with
  | returns code _ _ _ g _ => exact ⟨_,_,_,code,g⟩

end Lachesis.Dispatch.History.Sends
#print axioms Lachesis.Dispatch.History.Sends.output_only
#print axioms Lachesis.Dispatch.History.Sends.pull_only
