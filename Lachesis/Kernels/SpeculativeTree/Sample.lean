import Kernels.SpeculativeTree.SampleData
import Kernels.SpeculativeTree.Text

namespace Lachesis.SpeculativeTree
open Front

/-- Concrete witness for the existence clause of claim. -/
theorem sample_call :
    let ds := [walkText.program, chunkText.program, finalText.program]
    let S := sample walkText.program chunkText.program finalText.program
    S.Admits ds ∧ Stream S ds 1 (fun _ => exampleBatch) := by
  apply sample_call_of_check
  decide +kernel

end Lachesis.SpeculativeTree

#print axioms Lachesis.SpeculativeTree.sample_call
