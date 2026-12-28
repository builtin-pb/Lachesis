import Kernels.FA4SplitContext.StreamSafety
import Kernels.FA4SplitContext.Sample
import Kernels.FA4SplitContext.Exist
import Kernels.FA4SplitContext.MapReady

namespace Lachesis.FA4SplitContext
open Front

set_option maxHeartbeats 4000000 in
theorem real_is : ∃ S, S.Admits programs ∧ Contract S programs := by
  apply ordinary_call <;> decide +kernel

#print axioms decoded
#print axioms marked
#print axioms ordinary_schedule
#print axioms quota_endpoints
#print axioms real_is

/-- Every admitted call is safe and has a complete admitted execution. -/
theorem claim : LaunchesClaim texts Contract := by
  refine ⟨programs,decoded,marked,real_is,?_⟩
  intro S admits call
  suffices safe : S.prog.Safe from
    ⟨safe,runs_of_safe call admits (widths_of_safe call admits safe) safe⟩
  exact launch_safe S admits call

end Lachesis.FA4SplitContext

#print axioms Lachesis.FA4SplitContext.claim
