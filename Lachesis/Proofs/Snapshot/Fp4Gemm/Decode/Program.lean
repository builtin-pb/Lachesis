import Proofs.Snapshot.Fp4Gemm.Contract
import Proofs.Snapshot.Shared.Decode.Quote

namespace Lachesis.Fp4

open Front

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
/-- A candidate for the result of the decoder. -/
noncomputable def program : KDecoded := by_elab TextProof.literal text

end Lachesis.Fp4
