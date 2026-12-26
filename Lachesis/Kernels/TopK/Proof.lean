import Kernels.TopK.N11
import Kernels.TopK.Outcome
import Proofs.Kit.Kit

/-!
# The claim and the results, proved

`plan` (`N11.lean`): the row's length and the count of its margin's bin tell which way its eight blocks go, and each way is followed step by step to its end, where the row's output is as it should be. From the plan it follows that the launch is safe (`safe_of_plan`), that some run of it comes to its end (`realizable_of`), and that each that does leaves the 2,048 best (`outcome`).
-/

namespace Lachesis.TopK
open Front

theorem claim : KernelClaim text fun k _ => Contract k := by
  obtain ⟨d, hd, hs⟩ := sample_admits
  refine ⟨d, hd, (Decoded.of hd).unfused, ⟨sample, hs, sample_contract⟩, fun k ha hc => ?_⟩
  have h : Setup k d := ⟨hc, ha, Decoded.of hd⟩
  exact ⟨safe h, realizable_of h hd (safe h)⟩

theorem results : Results := fun _ _ hd hc ha _ hI _ _ he hG => outcome ⟨hc, ha, Decoded.of hd⟩ hd (plan ⟨hc, ha, Decoded.of hd⟩) hI he hG

theorem claim_outputs : (KernelClaim text fun k _ => Contract k) ∧ Results := ⟨claim, results⟩

end Lachesis.TopK
#print axioms Lachesis.TopK.claim_outputs
