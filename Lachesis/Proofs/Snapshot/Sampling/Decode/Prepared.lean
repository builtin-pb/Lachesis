import Proofs.Snapshot.Sampling.Decode.Parsed
import Proofs.Snapshot.Shared.Decode.Prepare

namespace Lachesis.Samp
open Front TextProof

set_option maxRecDepth 240000 in
set_option maxHeartbeats 160000000 in
theorem prepared : Prepared items program := by
  intro r
  rw [InitRead.Lachesis.TextProof.prepare.correct]
  by_reduction

theorem reading_body :
    decodeKernelText text = resume program (bodyReader (@readBody) program (statements items)) :=
  reading.trans prepared.to_body

end Lachesis.Samp
