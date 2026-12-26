import Kernels.MegaMoeEightGpus.LoadT1

/-! # Tables: which lines touch the stages, continued -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

theorem off7 : shutFrom clearL (loadLs ++ lastUse) 1859 240 = true := by decide +kernel
theorem off8 : shutFrom clearL (loadLs ++ lastUse) 2099 375 = true := by decide +kernel
theorem off9 : shutFrom clearL (loadLs ++ lastUse) 2474 192 = true := by decide +kernel
theorem off10 : shutFrom clearL (loadLs ++ lastUse) 2666 441 = true := by decide +kernel
theorem off11 : shutFrom clearL (loadLs ++ lastUse) 3107 100 = true := by decide +kernel
theorem off12 : shutFrom clearL (loadLs ++ lastUse) 3207 240 = true := by decide +kernel
theorem off13 : shutFrom clearL (loadLs ++ lastUse) 3447 482 = true := by decide +kernel
end Lachesis.MegaMoeEightGpus
