import Proofs.Snapshot.Fp8Gemm.Body
import Proofs.Snapshot.Fp8Gemm.Prepared
import Proofs.Snapshot.Shared.Decode.Chunks

namespace Lachesis.Gemm
open Front TextProof

set_option maxRecDepth 260000
set_option maxHeartbeats 150000000
set_option Elab.async false in
run_meta Reader.chunks `Lachesis.Gemm.scanBody ``program text 128

set_option maxHeartbeats 100000000 in
theorem lowered_ok :
    selection (bodyReader (@readBody) program (statements items)) = .ok (lowered,program.warned) := by
  have input : statements items = scanBody.items := by by_reduction
  rw [input]
  exact scanBody.verified.reader (by by_reduction)

end Lachesis.Gemm
