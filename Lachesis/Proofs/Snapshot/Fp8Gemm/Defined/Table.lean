import Proofs.Snapshot.Fp8Gemm.Defined.Registers
import Proofs.Snapshot.Fp8Gemm.Program
import Proofs.Snapshot.Shared.Decode.Parse

/-! # The registers written before each line of the kernel -/
namespace Lachesis.Gemm.Defined
open Project Project.Defined

set_option maxRecDepth 64000
set_option maxHeartbeats 20000000

noncomputable def table : List Known := by_elab quote text

theorem checked : walk table 0 program.body table = true := by by_reduction

theorem first : table[0]? = some ⟨1023,0,0,0⟩ := by by_reduction
theorem given : program.sregs.length = 10 := by by_reduction

end Lachesis.Gemm.Defined
