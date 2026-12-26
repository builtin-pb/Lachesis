import Kernels.MegaMoe.OwnShutDefs

/-! # The word that says where the column is: no line of a range but the two uses it -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

theorem col4a : ((List.range 25).all fun j => shutL (clearB 205936 205940) [146, 2735] (2300 + j)) = true := by decide +kernel
theorem col4b : ((List.range 25).all fun j => shutL (clearB 205936 205940) [146, 2735] (2325 + j)) = true := by decide +kernel
theorem col4c : ((List.range 25).all fun j => shutL (clearB 205936 205940) [146, 2735] (2350 + j)) = true := by decide +kernel
theorem col4d : ((List.range 25).all fun j => shutL (clearB 205936 205940) [146, 2735] (2375 + j)) = true := by decide +kernel
end Lachesis.MegaMoe
