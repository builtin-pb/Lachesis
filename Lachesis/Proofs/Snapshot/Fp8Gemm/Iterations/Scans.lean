import Proofs.Snapshot.Shared.Project.ScoreLoop
import Proofs.Snapshot.Fp8Gemm.Iterations.Counter

/-! # The meeting words of the worker loops -/
namespace Lachesis.Gemm.Iterations
open Front Project Flow Scheduler Reader

variable {ℓ : KLaunch}

set_option maxRecDepth 64000
set_option maxHeartbeats 4000000
open Trace
namespace Load

def calls (ℓ : KLaunch) := blocks [456] (limit ℓ) ++ blocks [512] (extra ℓ)
def meetings (ℓ : KLaunch) := calls ℓ ++ [544]

theorem enter : Score.scan 372 410 [] program.body := by by_reduction
theorem prep : Score.scan 410 439 [] program.body := by by_reduction
theorem warmup : Score.scan 439 489 [456] program.body := by by_reduction
theorem early : meeting program.body 489 = false := by by_reduction
theorem gap : Score.scan 490 495 [] program.body := by by_reduction
theorem remainder : Score.scan 495 542 [512] program.body := by by_reduction
theorem late : meeting program.body 542 = false := by by_reduction
theorem sync : Score.scan 543 643 [544] program.body := by by_reduction
theorem backedge : meeting program.body 643 = false := by by_reduction
theorem done : Score.scan 490 491 [] program.body := by by_reduction
theorem choice : meeting program.body 491 = false := by by_reduction
end Load

end Lachesis.Gemm.Iterations
