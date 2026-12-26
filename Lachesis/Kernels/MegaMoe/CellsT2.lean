import Kernels.MegaMoe.OwnShutDefs

/-! # The word that says where the column is: no line of a range but the two uses it -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

theorem col7 : ((List.range 100).all fun j => shutL (clearB 205936 205940) [146, 2735] (2600 + j)) = true := by decide +kernel
theorem col8 : ((List.range 100).all fun j => shutL (clearB 205936 205940) [146, 2735] (2700 + j)) = true := by decide +kernel
theorem col9 : ((List.range 100).all fun j => shutL (clearB 205936 205940) [146, 2735] (2800 + j)) = true := by decide +kernel
theorem col10 : ((List.range 100).all fun j => shutL (clearB 205936 205940) [146, 2735] (2900 + j)) = true := by decide +kernel
theorem col11 : ((List.range 100).all fun j => shutL (clearB 205936 205940) [146, 2735] (3000 + j)) = true := by decide +kernel
theorem col12 : ((List.range 100).all fun j => shutL (clearB 205936 205940) [146, 2735] (3100 + j)) = true := by decide +kernel
theorem col13 : ((List.range 100).all fun j => shutL (clearB 205936 205940) [146, 2735] (3200 + j)) = true := by decide +kernel
end Lachesis.MegaMoe
