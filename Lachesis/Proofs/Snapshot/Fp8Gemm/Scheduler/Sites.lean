import Proofs.Snapshot.Shared.Project.Interval
import Proofs.Snapshot.Fp8Gemm.Program
import Proofs.Snapshot.Shared.Decode.Parse

/-!
# The slice selecting the scheduling warp

Retain values across all paths from their definitions to their uses.
The long gap includes the prologue elections and both branches of
the layout calculation.
-/

namespace Lachesis.Gemm.Scheduler

open Project

set_option maxRecDepth 64000
set_option maxHeartbeats 30000000

theorem tid_live : Interval.check ⟨0,3,[0]⟩ program.body := by by_reduction
theorem rank_live : Interval.check ⟨0,12,[1]⟩ program.body := by by_reduction
theorem tid_saved : Interval.check ⟨4,162,[14]⟩ program.body := by by_reduction
theorem warp_source : Interval.check ⟨5,5,[15]⟩ program.body := by by_reduction
theorem warp_saved : Interval.check ⟨6,714,[16]⟩ program.body := by by_reduction
theorem rank_saved : Interval.check ⟨13,715,[23]⟩ program.body := by by_reduction
theorem lane_saved : Interval.check ⟨163,718,[132]⟩ program.body := by by_reduction

theorem save_thread : program.body[3]? = some (none,.alu .mov 14 [.reg 0]) := by by_reduction
theorem compute_warp : program.body[4]? = some (none,.alu (.shr 32 false) 15 [.reg 14,.imm 5]) := by by_reduction
theorem broadcast : program.body[5]? =
    some (none,.shfl .idx 16 17 (.reg 15) (.imm 0) (.imm 31) (.imm 4294967295)) := by by_reduction
theorem save_rank : program.body[12]? = some (none,.alu .mov 23 [.reg 1]) := by by_reduction
theorem compute_lane : program.body[162]? = some (none,.alu (.and 32) 132 [.reg 14,.imm 31]) := by by_reduction
theorem first : program.body[718]? = some (none,.alu (.setp .lt 32 false) 604 [.reg 132,.imm 4]) := by
  by_reduction

end Lachesis.Gemm.Scheduler
