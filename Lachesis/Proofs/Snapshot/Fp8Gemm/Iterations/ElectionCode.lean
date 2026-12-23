import Proofs.Snapshot.Shared.Project.Nomination
import Proofs.Snapshot.Fp8Gemm.Prologue.Path

/-! # Both loader elections use a full mask -/
namespace Lachesis.Gemm.Iterations
open Front Project Flow Scheduler Reader

open Prologue
namespace Load

set_option maxRecDepth 64000
set_option maxHeartbeats 5000000

theorem firstVote : Nomination program 456 383 386 387 453 :=
  ⟨by decide,by by_reduction,by by_reduction,by by_reduction⟩
theorem nextVote : Nomination program 512 421 424 425 509 :=
  ⟨by decide,by by_reduction,by by_reduction,by by_reduction⟩
theorem bar : program.body[544]? = some (none,.barWarp (.imm full)) := by by_reduction

end Load

end Lachesis.Gemm.Iterations
