import Kernels.MegaMoe.LoadT1

/-! # More of the table `offStage` -/

namespace Lachesis.MegaMoe
set_option maxRecDepth 100000
theorem offB0 : ((List.range 300).all fun j => offStage (1500 + j)) = true := by decide +kernel
theorem offB1 : ((List.range 300).all fun j => offStage (1800 + j)) = true := by decide +kernel
theorem offB2 : ((List.range 300).all fun j => offStage (2100 + j)) = true := by decide +kernel
theorem offB3 : ((List.range 300).all fun j => offStage (2400 + j)) = true := by decide +kernel
end Lachesis.MegaMoe
