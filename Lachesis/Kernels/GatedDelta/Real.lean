import Kernels.GatedDelta.Sample

/-! A launch that meets the contract. -/
namespace Lachesis.GatedDelta
open Front

def real : KLaunch := sample

theorem real_is : ∃ d, decodeKernelText text = .ok d ∧ real.Admits d ∧ Contract real := by
  obtain ⟨d, hd, ha, _⟩ := sample_admits
  exact ⟨d, hd, ha, sample_contract⟩

end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.real_is
