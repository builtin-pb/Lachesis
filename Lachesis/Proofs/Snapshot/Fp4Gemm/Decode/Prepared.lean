import Proofs.Snapshot.Fp4Gemm.Decode.Parsed
import Proofs.Snapshot.Shared.Decode.Prepare

namespace Lachesis.Fp4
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

end Lachesis.Fp4
