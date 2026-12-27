import Kernels.AllReduce.Contract

/-! # A host instance with a full turn of the ring and a reused result -/

namespace Lachesis.AllReduce
open Front

def real : List KDecoded → Launches
  | [p, d] => sample p d
  | _ => ⟨[], start⟩

theorem real_is : ∃ ds, texts.mapM (decodeKernelText · (dependent := true)) = .ok ds ∧ (real ds).Admits ds ∧ Hosted (real ds) ds :=
  ⟨_, texts_read, sample_admits, sampleCalls, sample_contract _ _⟩

end Lachesis.AllReduce
#print axioms Lachesis.AllReduce.real_is
