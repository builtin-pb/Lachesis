import Kernels.AllReduceSglOneFence.Contract

/-! # The recorded calls, where a driver puts them: the sample is three whole calls, 72 launches, every process with its own addresses, from `0x7f0000000000` on -/

namespace Lachesis.AllReduceSglOneFence
open Front

/-- From the two texts' decodes. -/
def real : List KDecoded → Launches
  | [c, d] => sample c d
  | _ => ⟨[], start⟩

/-- **The contract admits the host's calls.** -/
theorem real_is : ∃ ds, texts.mapM (decodeKernelText · (dependent := true)) = .ok ds ∧ (real ds).Admits ds ∧ Hosted (real ds) ds :=
  let ⟨_, e, c, d, h, a⟩ := sample_admits; by subst h; exact ⟨_, e, a, sampleCalls, sample_contract c d⟩

end Lachesis.AllReduceSglOneFence
#print axioms Lachesis.AllReduceSglOneFence.real_is
