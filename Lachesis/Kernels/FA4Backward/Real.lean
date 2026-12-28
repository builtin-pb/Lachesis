import Kernels.FA4Backward.Sample
import Kernels.FA4Backward.Text

/-! # The recorded call is one that the claim speaks of -/

namespace Lachesis.Backward
open Front

set_option maxHeartbeats 4000000 in
theorem real_call : (real programs).Admits programs ∧ Contract (real programs) programs := by
  apply recorded_call <;> decide +kernel

/-- Each allocation lies where a driver puts it. -/
theorem real_high : ∀ g ∈ (real programs).launches, g.ℓ.allocs ≠ [] ∧
    ∀ A ∈ g.ℓ.allocs, 2 ^ 46 ≤ A.base ∧ A.base + A.size ≤ 2 ^ 47 := by
  decide +kernel

end Lachesis.Backward
#print axioms Lachesis.Backward.real_call
#print axioms Lachesis.Backward.real_high
