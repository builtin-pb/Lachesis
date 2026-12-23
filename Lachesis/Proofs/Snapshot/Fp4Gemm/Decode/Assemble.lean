import Proofs.Snapshot.Shared.Decode.Assemble
import Proofs.Snapshot.Fp4Gemm.Decode.Body

namespace Lachesis.Fp4
open Front

set_option maxRecDepth 180000 in
set_option maxHeartbeats 100000000 in
theorem assembled : codeOf [lowered] = .ok (program.body,[0]) := by
  rw [Assembled.Lachesis.Front.codeOf.correct]
  by_reduction

end Lachesis.Fp4
