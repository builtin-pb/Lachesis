import Kernels.MegaMoe.OwnShutT

/-! # The tables of the lines that use the rows' places and the barriers there -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

theorem clr21 : ((List.range 125).all fun j => shutL clear3 allUse (4000 + j)) = true := by decide +kernel
theorem clr22 : ((List.range 125).all fun j => shutL clear3 allUse (4125 + j)) = true := by decide +kernel
theorem clr23 : ((List.range 125).all fun j => shutL clear3 allUse (4250 + j)) = true := by decide +kernel
theorem clr24 : ((List.range 125).all fun j => shutL clear3 allUse (4375 + j)) = true := by decide +kernel
theorem clr25 : ((List.range 125).all fun j => shutL clear3 allUse (4500 + j)) = true := by decide +kernel
theorem clr26 : ((List.range 125).all fun j => shutL clear3 allUse (4625 + j)) = true := by decide +kernel
end Lachesis.MegaMoe
