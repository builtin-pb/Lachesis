import Kernels.MegaMoe.LoadT1

/-! # More of the table `offStage` -/

namespace Lachesis.MegaMoe
set_option maxRecDepth 100000
theorem offE0 : ((List.range 212).all fun j => offStage (4350 + j)) = true := by decide +kernel
theorem offE1 : ((List.range 212).all fun j => offStage (4562 + j)) = true := by decide +kernel
theorem offE2 : ((List.range 212).all fun j => offStage (4774 + j)) = true := by decide +kernel
theorem offE3 : ((List.range 212).all fun j => offStage (4986 + j)) = true := by decide +kernel
end Lachesis.MegaMoe
