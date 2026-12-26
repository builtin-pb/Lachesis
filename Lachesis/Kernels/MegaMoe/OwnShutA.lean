import Kernels.MegaMoe.OwnShutT

/-! # The tables of the lines that use the rows' places and the barriers there -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

theorem clr0 : ((List.range 1500).all fun j => shutL clear3 allUse (0 + j)) = true := by decide +kernel
theorem clr1 : ((List.range 125).all fun j => shutL clear3 allUse (1500 + j)) = true := by decide +kernel
theorem clr2 : ((List.range 125).all fun j => shutL clear3 allUse (1625 + j)) = true := by decide +kernel
theorem clr3 : ((List.range 125).all fun j => shutL clear3 allUse (1750 + j)) = true := by decide +kernel
theorem clr4 : ((List.range 125).all fun j => shutL clear3 allUse (1875 + j)) = true := by decide +kernel
theorem clr5 : ((List.range 125).all fun j => shutL clear3 allUse (2000 + j)) = true := by decide +kernel
end Lachesis.MegaMoe
