import Proofs.Snapshot.Fp4Gemm.Read
import Proofs.Snapshot.Fp4Gemm.Numbered.L0
import Proofs.Snapshot.Fp4Gemm.Numbered.L1
import Proofs.Snapshot.Fp4Gemm.Numbered.M0
import Proofs.Snapshot.Fp4Gemm.Numbered.M1
import Proofs.Snapshot.Fp4Gemm.Numbered.E0
import Proofs.Snapshot.Fp4Gemm.Numbered.E1
import Proofs.Snapshot.Fp4Gemm.Numbered.O0
import Proofs.Snapshot.Fp4Gemm.Numbered.O1

/-! # The table is the kernel -/
namespace Lachesis.Fp4

/-- Every call's words compute the table's numbers. -/
theorem reckoned : Reckoned := ⟨numbered00,numbered01,numbered04,numbered05,numbered10,numbered11,numbered14,numbered15⟩

end Lachesis.Fp4
