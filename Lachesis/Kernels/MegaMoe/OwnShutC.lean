import Kernels.MegaMoe.OwnShutT

/-! # The tables of the lines that use the rows' places and the barriers there -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

theorem clr14 : ((List.range 125).all fun j => shutL clear3 allUse (3125 + j)) = true := by decide +kernel
theorem clr15 : ((List.range 125).all fun j => shutL clear3 allUse (3250 + j)) = true := by decide +kernel
theorem clr16 : ((List.range 125).all fun j => shutL clear3 allUse (3375 + j)) = true := by decide +kernel
theorem clr17 : ((List.range 125).all fun j => shutL clear3 allUse (3500 + j)) = true := by decide +kernel
theorem clr18 : ((List.range 125).all fun j => shutL clear3 allUse (3625 + j)) = true := by decide +kernel
theorem clr19 : ((List.range 125).all fun j => shutL clear3 allUse (3750 + j)) = true := by decide +kernel
theorem clr20 : ((List.range 125).all fun j => shutL clear3 allUse (3875 + j)) = true := by decide +kernel
end Lachesis.MegaMoe
