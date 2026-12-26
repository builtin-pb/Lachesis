import Kernels.MegaMoe.JobsT0

namespace Lachesis.MegaMoe
open Flow
set_option maxRecDepth 100000
theorem clrN52 : ((List.range 125).all fun j => shutL clearN taskUse (4500 + j)) = true := by decide +kernel
theorem clrN53 : ((List.range 125).all fun j => shutL clearN taskUse (4625 + j)) = true := by decide +kernel
theorem clrN54 : ((List.range 125).all fun j => shutL clearN taskUse (4750 + j)) = true := by decide +kernel
theorem clrN55 : ((List.range 125).all fun j => shutL clearN taskUse (4875 + j)) = true := by decide +kernel
theorem clrN56 : ((List.range 125).all fun j => shutL clearN taskUse (5000 + j)) = true := by decide +kernel
theorem clrN57 : ((List.range 125).all fun j => shutL clearN taskUse (5125 + j)) = true := by decide +kernel
theorem clrN58 : ((List.range 125).all fun j => shutL clearN taskUse (5250 + j)) = true := by decide +kernel
theorem clrN59 : ((List.range 125).all fun j => shutL clearN taskUse (5375 + j)) = true := by decide +kernel
end Lachesis.MegaMoe
