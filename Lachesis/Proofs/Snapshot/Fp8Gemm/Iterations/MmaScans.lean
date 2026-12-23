import Proofs.Snapshot.Shared.Project.Unmasked
import Proofs.Snapshot.Shared.Project.Finish
import Proofs.Snapshot.Fp8Gemm.Iterations.Counter

/-! # Meeting words through the last accumulator commit -/
namespace Lachesis.Gemm.Iterations
open Front Project Flow Scheduler Reader

variable {ℓ : KLaunch}
  {n : Nat}

namespace Mma
open Trace

def ballotPCs := [916,932,951,972,991]
def ballotsAt (ℓ : KLaunch) := blocks ballotPCs (count ℓ) ++ [1006]
def opening := [813,814,817]
def meetings (ℓ : KLaunch) (n : Nat) := opening ++ blocks (ballotsAt ℓ) n

set_option maxRecDepth 64000
set_option maxHeartbeats 6000000

theorem selection : unmaskedFor program.body 7 372 := by by_reduction
theorem startUp : Score.scan 810 853 opening program.body := by by_reduction
theorem before : Score.scan 853 895 [] program.body := by by_reduction
theorem multiply : Score.scan 895 1002 ballotPCs program.body := by by_reduction
theorem again : meeting program.body 1002 = false := by by_reduction
theorem after : Score.scan 1003 1024 [1006] program.body := by by_reduction
theorem continueAt : meeting program.body 1024 = false := by by_reduction

end Mma

end Lachesis.Gemm.Iterations
