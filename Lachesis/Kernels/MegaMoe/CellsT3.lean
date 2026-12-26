import Kernels.MegaMoe.OwnShutDefs

/-! # The word that says where the column is: no line of a range but the two uses it -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

theorem col14 : ((List.range 100).all fun j => shutL (clearB 205936 205940) [146, 2735] (3300 + j)) = true := by decide +kernel
theorem col15 : ((List.range 100).all fun j => shutL (clearB 205936 205940) [146, 2735] (3400 + j)) = true := by decide +kernel
theorem col16 : ((List.range 100).all fun j => shutL (clearB 205936 205940) [146, 2735] (3500 + j)) = true := by decide +kernel
theorem col17 : ((List.range 100).all fun j => shutL (clearB 205936 205940) [146, 2735] (3600 + j)) = true := by decide +kernel
theorem col18 : ((List.range 100).all fun j => shutL (clearB 205936 205940) [146, 2735] (3700 + j)) = true := by decide +kernel
theorem col19 : ((List.range 100).all fun j => shutL (clearB 205936 205940) [146, 2735] (3800 + j)) = true := by decide +kernel
theorem col20 : ((List.range 100).all fun j => shutL (clearB 205936 205940) [146, 2735] (3900 + j)) = true := by decide +kernel
end Lachesis.MegaMoe
