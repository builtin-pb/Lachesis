import Kernels.MegaMoe.LoadT1

/-! # More of the table `offStage` -/

namespace Lachesis.MegaMoe
set_option maxRecDepth 100000
theorem offF0 : ((List.range 92).all fun j => offStage (5198 + j)) = true := by decide +kernel
theorem offF1 : ((List.range 92).all fun j => offStage (5290 + j)) = true := by decide +kernel
theorem offF2 : ((List.range 92).all fun j => offStage (5382 + j)) = true := by decide +kernel
theorem offF3 : ((List.range 92).all fun j => offStage (5474 + j)) = true := by decide +kernel
theorem offF4 : ((List.range 92).all fun j => offStage (5566 + j)) = true := by decide +kernel
theorem offF5 : ((List.range 92).all fun j => offStage (5658 + j)) = true := by decide +kernel
theorem offF6 : ((List.range 92).all fun j => offStage (5750 + j)) = true := by decide +kernel
theorem offF7 : ((List.range 88).all fun j => offStage (5842 + j)) = true := by decide +kernel
end Lachesis.MegaMoe
