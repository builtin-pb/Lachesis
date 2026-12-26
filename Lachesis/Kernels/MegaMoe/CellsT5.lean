import Kernels.MegaMoe.OwnShutDefs

/-! # The word that says where the column is: no line of a range but the two uses it -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

theorem col28 : ((List.range 100).all fun j => shutL (clearB 205936 205940) [146, 2735] (4700 + j)) = true := by decide +kernel
theorem col29 : ((List.range 100).all fun j => shutL (clearB 205936 205940) [146, 2735] (4800 + j)) = true := by decide +kernel
theorem col30 : ((List.range 100).all fun j => shutL (clearB 205936 205940) [146, 2735] (4900 + j)) = true := by decide +kernel
theorem col31 : ((List.range 100).all fun j => shutL (clearB 205936 205940) [146, 2735] (5000 + j)) = true := by decide +kernel
theorem col32 : ((List.range 100).all fun j => shutL (clearB 205936 205940) [146, 2735] (5100 + j)) = true := by decide +kernel
theorem col33 : ((List.range 100).all fun j => shutL (clearB 205936 205940) [146, 2735] (5200 + j)) = true := by decide +kernel
theorem col34 : ((List.range 100).all fun j => shutL (clearB 205936 205940) [146, 2735] (5300 + j)) = true := by decide +kernel
end Lachesis.MegaMoe
