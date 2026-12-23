import Proofs.Snapshot.Fp8Gemm.Program
import Proofs.Snapshot.Shared.Decode.Body

namespace Lachesis.Gemm
open Front TextProof

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 96000 in
noncomputable def lowered : Body := by_elab TextProof.proposal text

end Lachesis.Gemm
