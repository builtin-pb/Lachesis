import Kernels.MegaMoe.OwnShutT

/-! # The tables of the lines that use the rows' places and the barriers there -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

theorem clr32 : ((List.range 125).all fun j => shutL clear3 allUse (5375 + j)) = true := by decide +kernel
theorem clr33 : ((List.range 125).all fun j => shutL clear3 allUse (5500 + j)) = true := by decide +kernel
theorem clr34 : ((List.range 125).all fun j => shutL clear3 allUse (5625 + j)) = true := by decide +kernel
theorem clr35 : ((List.range 125).all fun j => shutL clear3 allUse (5750 + j)) = true := by decide +kernel
theorem clr36 : ((List.range 55).all fun j => shutL clear3 allUse (5875 + j)) = true := by decide +kernel
theorem clr6 : ((List.range 125).all fun j => shutL clear3 allUse (2125 + j)) = true := by decide +kernel
end Lachesis.MegaMoe
