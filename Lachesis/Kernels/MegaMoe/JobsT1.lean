import Kernels.MegaMoe.JobsT0

namespace Lachesis.MegaMoe
open Flow
set_option maxRecDepth 100000
theorem clrN0 : ((List.range 125).all fun j => shutL clearN taskUse (0 + j)) = true := by decide +kernel
theorem clrN1 : ((List.range 125).all fun j => shutL clearN taskUse (125 + j)) = true := by decide +kernel
theorem clrN2 : ((List.range 125).all fun j => shutL clearN taskUse (250 + j)) = true := by decide +kernel
theorem clrN3 : ((List.range 125).all fun j => shutL clearN taskUse (375 + j)) = true := by decide +kernel
theorem clrN4 : ((List.range 125).all fun j => shutL clearN taskUse (500 + j)) = true := by decide +kernel
theorem clrN5 : ((List.range 125).all fun j => shutL clearN taskUse (625 + j)) = true := by decide +kernel
theorem clrN6 : ((List.range 125).all fun j => shutL clearN taskUse (750 + j)) = true := by decide +kernel
theorem clrN7 : ((List.range 125).all fun j => shutL clearN taskUse (875 + j)) = true := by decide +kernel
theorem clrN8 : ((List.range 125).all fun j => shutL clearN taskUse (1000 + j)) = true := by decide +kernel
theorem clrN9 : ((List.range 125).all fun j => shutL clearN taskUse (1125 + j)) = true := by decide +kernel
theorem clrN10 : ((List.range 125).all fun j => shutL clearN taskUse (1250 + j)) = true := by decide +kernel
theorem clrN11 : ((List.range 125).all fun j => shutL clearN taskUse (1375 + j)) = true := by decide +kernel
end Lachesis.MegaMoe
