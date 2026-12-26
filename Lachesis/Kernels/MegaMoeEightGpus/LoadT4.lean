import Kernels.MegaMoeEightGpus.LoadT1

/-! # Tables: which lines touch the stages, continued -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

theorem off21 : shutFrom clearL (loadLs ++ lastUse) 5033 57 = true := by decide +kernel
theorem off22 : shutFrom clearL (loadLs ++ lastUse) 5090 32 = true := by decide +kernel
theorem off23 : shutFrom clearL (loadLs ++ lastUse) 5122 163 = true := by decide +kernel
theorem off24 : shutFrom clearL (loadLs ++ lastUse) 5285 101 = true := by decide +kernel
theorem off25 : shutFrom clearL (loadLs ++ lastUse) 5386 146 = true := by decide +kernel
theorem off26 : shutFrom clearL (loadLs ++ lastUse) 5532 168 = true := by decide +kernel
theorem off27 : shutFrom clearL (loadLs ++ lastUse) 5700 803 = true := by decide +kernel
end Lachesis.MegaMoeEightGpus
