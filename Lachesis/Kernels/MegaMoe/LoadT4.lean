import Kernels.MegaMoe.LoadT1

/-! # More of the table `offStage` -/

namespace Lachesis.MegaMoe
set_option maxRecDepth 100000
theorem offD0 : ((List.range 100).all fun j => offStage (3750 + j)) = true := by decide +kernel
theorem offD1 : ((List.range 100).all fun j => offStage (3850 + j)) = true := by decide +kernel
theorem offD2 : ((List.range 100).all fun j => offStage (3950 + j)) = true := by decide +kernel
theorem offD3 : ((List.range 100).all fun j => offStage (4050 + j)) = true := by decide +kernel
theorem offD4 : ((List.range 100).all fun j => offStage (4150 + j)) = true := by decide +kernel
theorem offD5 : ((List.range 100).all fun j => offStage (4250 + j)) = true := by decide +kernel
end Lachesis.MegaMoe
