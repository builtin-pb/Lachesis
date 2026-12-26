import Kernels.MegaMoe.JobsT0

namespace Lachesis.MegaMoe
open Flow
set_option maxRecDepth 100000
theorem clrN12 : ((List.range 125).all fun j => shutL clearN taskUse (1500 + j)) = true := by decide +kernel
theorem clrN13 : ((List.range 125).all fun j => shutL clearN taskUse (1625 + j)) = true := by decide +kernel
theorem clrN14 : ((List.range 125).all fun j => shutL clearN taskUse (1750 + j)) = true := by decide +kernel
theorem clrN15 : ((List.range 125).all fun j => shutL clearN taskUse (1875 + j)) = true := by decide +kernel
theorem clrN16 : ((List.range 125).all fun j => shutL clearN taskUse (2000 + j)) = true := by decide +kernel
theorem clrN17 : ((List.range 125).all fun j => shutL clearN taskUse (2125 + j)) = true := by decide +kernel
theorem clrN18 : ((List.range 125).all fun j => shutL clearN taskUse (2250 + j)) = true := by decide +kernel
theorem clrN19 : ((List.range 25).all fun j => shutL clearN taskUse (2375 + j)) = true := by decide +kernel
theorem clrN20 : ((List.range 25).all fun j => shutL clearN taskUse (2400 + j)) = true := by decide +kernel
theorem clrN21 : ((List.range 25).all fun j => shutL clearN taskUse (2425 + j)) = true := by decide +kernel
theorem clrN22 : ((List.range 25).all fun j => shutL clearN taskUse (2450 + j)) = true := by decide +kernel
theorem clrN23 : ((List.range 25).all fun j => shutL clearN taskUse (2475 + j)) = true := by decide +kernel
theorem clrN24 : ((List.range 25).all fun j => shutL clearN taskUse (2500 + j)) = true := by decide +kernel
theorem clrN25 : ((List.range 25).all fun j => shutL clearN taskUse (2525 + j)) = true := by decide +kernel
end Lachesis.MegaMoe
