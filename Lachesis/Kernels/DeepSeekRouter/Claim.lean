import Kernels.DeepSeekRouter.Safety
import Kernels.DeepSeekRouter.Exist

namespace Lachesis.Router
open Front

/-- Every call is safe and has a complete admitted run. -/
theorem claim (g : Gate) : LaunchesClaim (texts g) (Contract g) := by
  refine ⟨programs g, decoded g, marked g, real_is g, ?_⟩
  intro S admits contract
  have safe := launch_safe admits contract
  exact ⟨safe,runs_of_safe contract admits safe⟩

end Lachesis.Router

#print axioms Lachesis.Router.claim
