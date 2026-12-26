import Kernels.MegaMoe.OwnShutDefs

/-! # The word that says where the column is: no line of a range but the two uses it -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

theorem col0 : ((List.range 2000).all fun j => shutL (clearB 205936 205940) [146, 2735] (0 + j)) = true := by decide +kernel
theorem col1 : ((List.range 100).all fun j => shutL (clearB 205936 205940) [146, 2735] (2000 + j)) = true := by decide +kernel
theorem col2 : ((List.range 100).all fun j => shutL (clearB 205936 205940) [146, 2735] (2100 + j)) = true := by decide +kernel
theorem col3 : ((List.range 100).all fun j => shutL (clearB 205936 205940) [146, 2735] (2200 + j)) = true := by decide +kernel
theorem col5 : ((List.range 100).all fun j => shutL (clearB 205936 205940) [146, 2735] (2400 + j)) = true := by decide +kernel
theorem col6 : ((List.range 100).all fun j => shutL (clearB 205936 205940) [146, 2735] (2500 + j)) = true := by decide +kernel
end Lachesis.MegaMoe
