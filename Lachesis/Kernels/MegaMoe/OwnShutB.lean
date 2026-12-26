import Kernels.MegaMoe.OwnShutT

/-! # The tables of the lines that use the rows' places and the barriers there -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

theorem clr7 : ((List.range 125).all fun j => shutL clear3 allUse (2250 + j)) = true := by decide +kernel
theorem clr8 : ((List.range 125).all fun j => shutL clear3 allUse (2375 + j)) = true := by decide +kernel
theorem clr9 : ((List.range 125).all fun j => shutL clear3 allUse (2500 + j)) = true := by decide +kernel
theorem clr10 : ((List.range 125).all fun j => shutL clear3 allUse (2625 + j)) = true := by decide +kernel
theorem clr11 : ((List.range 125).all fun j => shutL clear3 allUse (2750 + j)) = true := by decide +kernel
theorem clr12 : ((List.range 125).all fun j => shutL clear3 allUse (2875 + j)) = true := by decide +kernel
theorem clr13 : ((List.range 125).all fun j => shutL clear3 allUse (3000 + j)) = true := by decide +kernel
end Lachesis.MegaMoe
