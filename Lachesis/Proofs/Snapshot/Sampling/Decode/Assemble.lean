import Proofs.Snapshot.Shared.Decode.Assemble
import Proofs.Snapshot.Sampling.Decode.Body

namespace Lachesis.Samp
open Front

set_option maxRecDepth 180000 in
set_option maxHeartbeats 100000000 in
theorem assembled : codeOf [lowered] = .ok (program.body,[0]) := by
  rw [Assembled.Lachesis.Front.codeOf.correct]
  by_reduction

end Lachesis.Samp
