import Kernels.Cast.Fit
import Kernels.Cast.Main

namespace Lachesis.Cast
set_option maxRecDepth 16384
open Front Exist text

/-- The B300 entry decodes, its contract admits launches, and each is safe and has a complete run. -/
theorem claim : KernelClaim text Contract := by
  refine ⟨program, decoded, by decide +kernel, ⟨sample, examples _ (.head _)⟩, fun ℓ ha hc => ?_⟩
  have hs := safe (ℓ := ℓ) ⟨hc,ha⟩
  exact ⟨hs, realizable_of_safe (fit ha hc) hs⟩

#print axioms claim
end Lachesis.Cast
