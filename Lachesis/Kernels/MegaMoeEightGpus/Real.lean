import Kernels.MegaMoeEightGpus.Contract

/-! # The recorded calls, where a driver puts them: the sample is the first two layers of a whole step, eight writers and eight kernels each, every process with its own addresses, from `0x7f0000000000` on -/

namespace Lachesis.MegaMoeEightGpus
open Front

/-- From the two texts' decodes. -/
def real : List KDecoded → Launches
  | [w, d] => sample w d
  | _ => ⟨[], start⟩

/-- **The contract admits the host's calls.** -/
theorem real_is : ∃ ds, texts.mapM (decodeKernelText · (dependent := true)) = .ok ds ∧ (real ds).Admits ds ∧ Hosted (real ds) ds :=
  let ⟨_, e, w, d, h, a⟩ := sample_admits; by subst h; exact ⟨_, e, a, sampleCalls, sample_contract w d⟩

end Lachesis.MegaMoeEightGpus
#print axioms Lachesis.MegaMoeEightGpus.real_is
