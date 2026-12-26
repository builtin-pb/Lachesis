import Kernels.MegaMoeEightGpus.JobsT0

/-! # The table of the lines that are clear of the tasks' words and their barriers -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000
set_option Elab.async false

theorem clrN0 : shutFrom clearN taskUse 0 1192 = true := by decide +kernel
theorem clrN1 : shutFrom clearN taskUse 1192 91 = true := by decide +kernel
theorem clrN2 : shutFrom clearN taskUse 1283 203 = true := by decide +kernel
theorem clrN3 : shutFrom clearN taskUse 1486 117 = true := by decide +kernel
theorem clrN4 : shutFrom clearN taskUse 1603 43 = true := by decide +kernel
theorem clrN5 : shutFrom clearN taskUse 1646 150 = true := by decide +kernel
theorem clrN6 : shutFrom clearN taskUse 1796 63 = true := by decide +kernel
theorem clrN7 : shutFrom clearN taskUse 1859 240 = true := by decide +kernel
theorem clrN8 : shutFrom clearN taskUse 2099 375 = true := by decide +kernel
theorem clrN9 : shutFrom clearN taskUse 2474 192 = true := by decide +kernel
theorem clrN10 : shutFrom clearN taskUse 2666 441 = true := by decide +kernel
theorem clrN11 : shutFrom clearN taskUse 3107 100 = true := by decide +kernel
theorem clrN12 : shutFrom clearN taskUse 3207 240 = true := by decide +kernel
theorem clrN13 : shutFrom clearN taskUse 3447 482 = true := by decide +kernel
end Lachesis.MegaMoeEightGpus
