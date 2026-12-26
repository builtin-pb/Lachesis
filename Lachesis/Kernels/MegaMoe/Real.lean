import Kernels.MegaMoe.Contract

/-! # The recorded launch, where a driver puts it: the sample is that launch, its six tensors from `0x7fe93d200000` on -/

namespace Lachesis.MegaMoe
open Front

def real : KLaunch := sample

/-- **The contract admits the host's call.** -/
theorem real_is : ∃ d, decodeKernelText text = .ok d ∧ (∃ C, Contract real C) ∧ real.Admits d :=
  let ⟨d, e, a⟩ := sample_admits; ⟨d, e, ⟨sampleCall, sample_contract⟩, a⟩

end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.real_is
