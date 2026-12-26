import Kernels.MegaMoe.OwnShutDefs

/-! # The word that says where the column is: no line of a range but the two uses it -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

theorem col21 : ((List.range 100).all fun j => shutL (clearB 205936 205940) [146, 2735] (4000 + j)) = true := by decide +kernel
theorem col22 : ((List.range 100).all fun j => shutL (clearB 205936 205940) [146, 2735] (4100 + j)) = true := by decide +kernel
theorem col23 : ((List.range 100).all fun j => shutL (clearB 205936 205940) [146, 2735] (4200 + j)) = true := by decide +kernel
theorem col24 : ((List.range 100).all fun j => shutL (clearB 205936 205940) [146, 2735] (4300 + j)) = true := by decide +kernel
theorem col25 : ((List.range 100).all fun j => shutL (clearB 205936 205940) [146, 2735] (4400 + j)) = true := by decide +kernel
theorem col26 : ((List.range 100).all fun j => shutL (clearB 205936 205940) [146, 2735] (4500 + j)) = true := by decide +kernel
theorem col27 : ((List.range 100).all fun j => shutL (clearB 205936 205940) [146, 2735] (4600 + j)) = true := by decide +kernel
end Lachesis.MegaMoe
