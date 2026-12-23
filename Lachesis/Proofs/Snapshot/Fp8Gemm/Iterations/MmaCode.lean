import Proofs.Snapshot.Shared.Project.Derive
import Proofs.Snapshot.Fp8Gemm.Program

/-! # The accumulator, transfer and word counters of a paired multiply -/
namespace Lachesis.Gemm.Iterations
open Front Project Flow

namespace Mma
set_option maxHeartbeats 6000000
set_option maxRecDepth 64000

def common := [13,24,698,699,704,713,714,715,718,719]
def iterRegs := common ++ [749,751,752,753]

trace_registers init from text in program.body at 810 => 853 with [13,24] => common
trace_registers pair from text in program.body at 853 => 878 with common => (720::common)
trace_registers test from text in program.body at 879 => 889 with common => (740::common)
trace_registers arm from text in program.body at 890 => 895 with common => iterRegs
trace_registers tick from text in program.body at 895 => 1002 with iterRegs => (842::iterRegs)
trace_registers commit from text in program.body at 1003 => 1024 with iterRegs => common

theorem bypass : program.body[878]? = some (some (720,true),.bra 1014) := by by_reduction
theorem skip : program.body[889]? = some (some (740,true),.bra 1003) := by by_reduction
theorem back : program.body[1002]? = some (some (842,true),.bra 895) := by by_reduction
theorem saved : Interval.check ⟨14,1081,[24]⟩ program.body := by by_reduction
theorem low : program.body[13]? = some (none,.alu (.and 32) 24 [.reg 23,.imm 1]) := by by_reduction
theorem final : intact 1024 1024 common program.body := by by_reduction
end Mma

end Lachesis.Gemm.Iterations
