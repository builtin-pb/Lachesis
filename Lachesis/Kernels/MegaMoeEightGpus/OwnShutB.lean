import Kernels.MegaMoeEightGpus.OwnShutT

/-! # The table of the lines that are clear of the rows' places and of the barriers there, and of the last part's -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000
set_option Elab.async false

theorem clr14 : shutFrom clear3 allUse 3929 94 = true := by decide +kernel
theorem clr15 : shutFrom clear3 allUse 4023 332 = true := by decide +kernel
theorem clr16 : shutFrom clear3 allUse 4355 126 = true := by decide +kernel
theorem clr17 : shutFrom clear3 allUse 4481 59 = true := by decide +kernel
theorem clr18 : shutFrom clear3 allUse 4540 42 = true := by decide +kernel
theorem clr19 : shutFrom clear3 allUse 4582 321 = true := by decide +kernel
theorem clr20 : shutFrom clear3 allUse 4903 130 = true := by decide +kernel
theorem clr21 : shutFrom clear3 allUse 5033 57 = true := by decide +kernel
theorem clr22 : shutFrom clear3 allUse 5090 32 = true := by decide +kernel
theorem clr23 : shutFrom clear3 allUse 5122 163 = true := by decide +kernel
theorem clr24 : shutFrom clear3 allUse 5285 101 = true := by decide +kernel
theorem clr25 : shutFrom clear3 allUse 5386 146 = true := by decide +kernel
theorem clr26 : shutFrom clear3 allUse 5532 168 = true := by decide +kernel
theorem clr27 : shutFrom clear3 allUse 5700 803 = true := by decide +kernel
theorem lowL1 : shutFrom (clearB 0 114688) lastUse 5804 256 = true := by decide +kernel
theorem lowL2 : shutFrom (clearB 0 114688) lastUse 6060 110 = true := by decide +kernel
theorem lowL3 : shutFrom (clearB 0 114688) lastUse 6170 110 = true := by decide +kernel
theorem lowL4 : shutFrom (clearB 0 114688) lastUse 6280 212 = true := by decide +kernel
end Lachesis.MegaMoeEightGpus
