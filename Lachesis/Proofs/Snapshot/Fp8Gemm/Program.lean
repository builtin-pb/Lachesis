import Proofs.Snapshot.Fp8Gemm.Contract
import Proofs.Snapshot.Shared.Decode.Quote

namespace Lachesis.Gemm

open Front

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
/-- A candidate for the result of the decoder. -/
noncomputable def program : KDecoded := by_elab TextProof.literal text

theorem layout : Layout program := by decide +kernel

end Lachesis.Gemm
