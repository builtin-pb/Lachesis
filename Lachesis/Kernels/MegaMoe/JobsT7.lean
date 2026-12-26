import Kernels.MegaMoe.JobsT0

namespace Lachesis.MegaMoe
open Flow
set_option maxRecDepth 100000
theorem clrN60 : ((List.range 25).all fun j => shutL clearN taskUse (5500 + j)) = true := by decide +kernel
theorem clrN61 : ((List.range 25).all fun j => shutL clearN taskUse (5525 + j)) = true := by decide +kernel
theorem clrN62 : ((List.range 25).all fun j => shutL clearN taskUse (5550 + j)) = true := by decide +kernel
theorem clrN63 : ((List.range 25).all fun j => shutL clearN taskUse (5575 + j)) = true := by decide +kernel
theorem clrN64 : ((List.range 25).all fun j => shutL clearN taskUse (5600 + j)) = true := by decide +kernel
theorem clrN65 : ((List.range 25).all fun j => shutL clearN taskUse (5625 + j)) = true := by decide +kernel
theorem clrN66 : ((List.range 25).all fun j => shutL clearN taskUse (5650 + j)) = true := by decide +kernel
theorem clrN67 : ((List.range 25).all fun j => shutL clearN taskUse (5675 + j)) = true := by decide +kernel
end Lachesis.MegaMoe
