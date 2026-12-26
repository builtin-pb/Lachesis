import Kernels.MegaMoeEightGpus.LoadT1

/-! # Tables: which lines touch the stages, continued -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

theorem off14 : shutFrom clearL (loadLs ++ lastUse) 3929 94 = true := by decide +kernel
theorem off15 : shutFrom clearL (loadLs ++ lastUse) 4023 332 = true := by decide +kernel
theorem off16 : shutFrom clearL (loadLs ++ lastUse) 4355 126 = true := by decide +kernel
theorem off17 : shutFrom clearL (loadLs ++ lastUse) 4481 59 = true := by decide +kernel
theorem off18 : shutFrom clearL (loadLs ++ lastUse) 4540 42 = true := by decide +kernel
theorem off19 : shutFrom clearL (loadLs ++ lastUse) 4582 321 = true := by decide +kernel
theorem off20 : shutFrom clearL (loadLs ++ lastUse) 4903 130 = true := by decide +kernel
end Lachesis.MegaMoeEightGpus
