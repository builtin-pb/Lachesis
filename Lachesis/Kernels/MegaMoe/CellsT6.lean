import Kernels.MegaMoe.OwnShutDefs

/-! # The word that says where the column is: no line of a range but the two uses it -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

theorem col35 : ((List.range 100).all fun j => shutL (clearB 205936 205940) [146, 2735] (5400 + j)) = true := by decide +kernel
theorem col36 : ((List.range 100).all fun j => shutL (clearB 205936 205940) [146, 2735] (5500 + j)) = true := by decide +kernel
theorem col37 : ((List.range 100).all fun j => shutL (clearB 205936 205940) [146, 2735] (5600 + j)) = true := by decide +kernel
theorem col38 : ((List.range 100).all fun j => shutL (clearB 205936 205940) [146, 2735] (5700 + j)) = true := by decide +kernel
theorem col39 : ((List.range 100).all fun j => shutL (clearB 205936 205940) [146, 2735] (5800 + j)) = true := by decide +kernel
theorem col40 : ((List.range 30).all fun j => shutL (clearB 205936 205940) [146, 2735] (5900 + j)) = true := by decide +kernel
end Lachesis.MegaMoe
