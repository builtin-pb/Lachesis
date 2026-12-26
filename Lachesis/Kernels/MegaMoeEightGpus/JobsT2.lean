import Kernels.MegaMoeEightGpus.JobsT0

/-! # The table of the lines that are clear of the tasks' words and their barriers -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000
set_option Elab.async false

theorem clrN14 : shutFrom clearN taskUse 3929 94 = true := by decide +kernel
theorem clrN15 : shutFrom clearN taskUse 4023 332 = true := by decide +kernel
theorem clrN16 : shutFrom clearN taskUse 4355 126 = true := by decide +kernel
theorem clrN17 : shutFrom clearN taskUse 4481 59 = true := by decide +kernel
theorem clrN18 : shutFrom clearN taskUse 4540 42 = true := by decide +kernel
theorem clrN19 : shutFrom clearN taskUse 4582 321 = true := by decide +kernel
theorem clrN20 : shutFrom clearN taskUse 4903 130 = true := by decide +kernel
theorem clrN21 : shutFrom clearN taskUse 5033 57 = true := by decide +kernel
theorem clrN22 : shutFrom clearN taskUse 5090 32 = true := by decide +kernel
theorem clrN23 : shutFrom clearN taskUse 5122 163 = true := by decide +kernel
theorem clrN24 : shutFrom clearN taskUse 5285 101 = true := by decide +kernel
theorem clrN25 : shutFrom clearN taskUse 5386 146 = true := by decide +kernel
theorem clrN26 : shutFrom clearN taskUse 5532 168 = true := by decide +kernel
theorem clrN27 : shutFrom clearN taskUse 5700 803 = true := by decide +kernel
end Lachesis.MegaMoeEightGpus
