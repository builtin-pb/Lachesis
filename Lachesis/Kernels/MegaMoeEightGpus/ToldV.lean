import Kernels.MegaMoeEightGpus.ToldU

/-! # Which lines are clear of the counters, the other half -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000
set_option Elab.async false

theorem cnt14 : shutFrom (clearB 0 1536) (cntUse ++ lastUse) 3929 94 = true := by decide +kernel
theorem cnt15 : shutFrom (clearB 0 1536) (cntUse ++ lastUse) 4023 332 = true := by decide +kernel
theorem cnt16 : shutFrom (clearB 0 1536) (cntUse ++ lastUse) 4355 126 = true := by decide +kernel
theorem cnt17 : shutFrom (clearB 0 1536) (cntUse ++ lastUse) 4481 59 = true := by decide +kernel
theorem cnt18 : shutFrom (clearB 0 1536) (cntUse ++ lastUse) 4540 42 = true := by decide +kernel
theorem cnt19 : shutFrom (clearB 0 1536) (cntUse ++ lastUse) 4582 321 = true := by decide +kernel
theorem cnt20 : shutFrom (clearB 0 1536) (cntUse ++ lastUse) 4903 130 = true := by decide +kernel
theorem cnt21 : shutFrom (clearB 0 1536) (cntUse ++ lastUse) 5033 57 = true := by decide +kernel
theorem cnt22 : shutFrom (clearB 0 1536) (cntUse ++ lastUse) 5090 32 = true := by decide +kernel
theorem cnt23 : shutFrom (clearB 0 1536) (cntUse ++ lastUse) 5122 163 = true := by decide +kernel
theorem cnt24 : shutFrom (clearB 0 1536) (cntUse ++ lastUse) 5285 101 = true := by decide +kernel
theorem cnt25 : shutFrom (clearB 0 1536) (cntUse ++ lastUse) 5386 146 = true := by decide +kernel
theorem cnt26 : shutFrom (clearB 0 1536) (cntUse ++ lastUse) 5532 168 = true := by decide +kernel
theorem cnt27 : shutFrom (clearB 0 1536) (cntUse ++ lastUse) 5700 360 = true := by decide +kernel
theorem cnt28 : shutFrom (clearB 0 1536) (cntUse ++ lastUse) 6060 110 = true := by decide +kernel
theorem cnt29 : shutFrom (clearB 0 1536) (cntUse ++ lastUse) 6170 110 = true := by decide +kernel
theorem cnt30 : shutFrom (clearB 0 1536) (cntUse ++ lastUse) 6280 223 = true := by decide +kernel
end Lachesis.MegaMoeEightGpus
