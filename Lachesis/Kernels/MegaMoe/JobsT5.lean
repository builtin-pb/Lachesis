import Kernels.MegaMoe.JobsT0

namespace Lachesis.MegaMoe
open Flow
set_option maxRecDepth 100000
theorem clrN47 : ((List.range 25).all fun j => shutL clearN taskUse (4375 + j)) = true := by decide +kernel
theorem clrN48 : ((List.range 25).all fun j => shutL clearN taskUse (4400 + j)) = true := by decide +kernel
theorem clrN49 : ((List.range 25).all fun j => shutL clearN taskUse (4425 + j)) = true := by decide +kernel
theorem clrN50 : ((List.range 25).all fun j => shutL clearN taskUse (4450 + j)) = true := by decide +kernel
theorem clrN51 : ((List.range 25).all fun j => shutL clearN taskUse (4475 + j)) = true := by decide +kernel
end Lachesis.MegaMoe
