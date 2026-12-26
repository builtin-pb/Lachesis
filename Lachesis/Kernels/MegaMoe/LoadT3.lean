import Kernels.MegaMoe.LoadT1

/-! # More of the table `offStage` -/

namespace Lachesis.MegaMoe
set_option maxRecDepth 100000
theorem offC0 : ((List.range 350).all fun j => offStage (2700 + j)) = true := by decide +kernel
theorem offC1 : ((List.range 350).all fun j => offStage (3050 + j)) = true := by decide +kernel
theorem offC2 : ((List.range 350).all fun j => offStage (3400 + j)) = true := by decide +kernel
end Lachesis.MegaMoe
