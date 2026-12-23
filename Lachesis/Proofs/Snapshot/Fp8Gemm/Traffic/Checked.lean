import Proofs.Snapshot.Fp8Gemm.Traffic.Proposal
import Proofs.Snapshot.Shared.Decode.Parse

/-! # Checking the inferred state invariant on decoded instructions -/

namespace Lachesis.Gemm.Traffic

set_option maxRecDepth 64000
set_option maxHeartbeats 30000000

theorem checked : table.check cap program.body supplied = true := by by_reduction

theorem live : (table.live 0).all (fun k => k < 2) = true := by by_reduction
theorem extra : table.extra 0 = [] := by by_reduction
theorem thread : table.form 0 = .var 1 := by by_reduction
theorem rank : table.form 1 = .var 0 := by by_reduction

end Lachesis.Gemm.Traffic
