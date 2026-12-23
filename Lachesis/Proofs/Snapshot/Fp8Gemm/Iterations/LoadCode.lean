import Proofs.Snapshot.Shared.Project.Derive
import Proofs.Snapshot.Fp8Gemm.Program

/-! # The observed state of the loader at its three backedges -/
namespace Lachesis.Gemm.Iterations
open Front Project Flow

namespace Load
set_option maxHeartbeats 6000000
set_option maxRecDepth 64000

def common := [314,315,316,331,332,333,340,341]
def both := common ++ [367]
def warmRegs := both ++ [370,371]
def remaining := both ++ [407,409]

trace_registers init from text in program.body at 373 => 410 with [13] => common
trace_registers start from text in program.body at 410 => 434 with common => (359::both)
trace_registers arm from text in program.body at 435 => 439 with both => warmRegs
trace_registers warm from text in program.body at 439 => 489 with warmRegs => (405::warmRegs)
trace_registers choose from text in program.body at 490 => 491 with warmRegs => (406::both)
trace_registers reload from text in program.body at 492 => 495 with both => remaining
trace_registers more from text in program.body at 495 => 542 with remaining => (442::remaining)

theorem bypass : program.body[434]? = some (some (359,true),.bra 490) := by by_reduction
theorem again : program.body[489]? = some (some (405,true),.bra 439) := by by_reduction
theorem skip : program.body[491]? = some (some (406,true),.bra 543) := by by_reduction
theorem back : program.body[542]? = some (some (442,true),.bra 495) := by by_reduction
theorem last : intact 543 643 [314,315,316,331,332,333,340,341] program.body := by by_reduction
end Load

end Lachesis.Gemm.Iterations
