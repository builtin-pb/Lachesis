import Kernels.SparseAttention.Contract

/-! # A one-token launch at driver addresses, constructed as in host.md -/

namespace Lachesis.SparseAttention
open Front

def real : KLaunch := sample

set_option maxRecDepth 100000 in
theorem real_is : ∃ d, decodeKernelText text = .ok d ∧ real.Admits d ∧ Contract real :=
  ⟨_, text.decoded, KLaunch.admits_of_check (by decide +kernel), sample_contract⟩

end Lachesis.SparseAttention
#print axioms Lachesis.SparseAttention.real_is
