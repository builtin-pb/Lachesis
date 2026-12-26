import Kernels.MegaMoe.OwnShutT

/-! # The tables of the lines that use the rows' places and the barriers there -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

theorem clr27 : ((List.range 125).all fun j => shutL clear3 allUse (4750 + j)) = true := by decide +kernel
theorem clr28 : ((List.range 125).all fun j => shutL clear3 allUse (4875 + j)) = true := by decide +kernel
theorem clr29 : ((List.range 125).all fun j => shutL clear3 allUse (5000 + j)) = true := by decide +kernel
theorem clr30 : ((List.range 125).all fun j => shutL clear3 allUse (5125 + j)) = true := by decide +kernel
theorem clr31 : ((List.range 125).all fun j => shutL clear3 allUse (5250 + j)) = true := by decide +kernel
end Lachesis.MegaMoe
