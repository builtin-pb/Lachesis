import Kernels.GemmListener.Contract

/-! # The recorded launch (the production set's index, `launch`), where a driver puts it: the sample is that launch, its five arrays from `0x7fe93d200000` on -/

namespace Lachesis.GemmListener
open Front

def real : KLaunch := sample

/-- **The contract admits the host's call.** -/
theorem real_is : ∃ d, decodeKernelText text = .ok d ∧ Contract real ∧ real.Admits d :=
  let ⟨d, e, a⟩ := sample_admits; ⟨d, e, sample_contract, a⟩

end Lachesis.GemmListener
#print axioms Lachesis.GemmListener.real_is
