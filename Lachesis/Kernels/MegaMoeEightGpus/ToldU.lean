import Kernels.MegaMoeEightGpus.OwnShutT

/-! # Which lines are clear of the counters, one half -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000
set_option Elab.async false

/-- The lines of the count that use a block's 384 counters: 0 at first; one more, twice; read; and what the rank's word held. -/
def cntUse : List Nat := [153, 156, 159, 162, 165, 168, 171, 174, 177, 180, 183, 186, 312, 327, 333, 365, 369, 402, 406, 460]
theorem cnt0 : shutFrom (clearB 0 1536) (cntUse ++ lastUse) 0 1192 = true := by decide +kernel
theorem cntA1 : shutFrom (clearB 0 1536) (cntUse ++ lastUse) 1192 91 = true := by decide +kernel
theorem cnt2 : shutFrom (clearB 0 1536) (cntUse ++ lastUse) 1283 203 = true := by decide +kernel
theorem cnt3 : shutFrom (clearB 0 1536) (cntUse ++ lastUse) 1486 117 = true := by decide +kernel
theorem cnt4 : shutFrom (clearB 0 1536) (cntUse ++ lastUse) 1603 43 = true := by decide +kernel
theorem cnt5 : shutFrom (clearB 0 1536) (cntUse ++ lastUse) 1646 150 = true := by decide +kernel
theorem cnt6 : shutFrom (clearB 0 1536) (cntUse ++ lastUse) 1796 63 = true := by decide +kernel
theorem cnt7 : shutFrom (clearB 0 1536) (cntUse ++ lastUse) 1859 240 = true := by decide +kernel
theorem cnt8 : shutFrom (clearB 0 1536) (cntUse ++ lastUse) 2099 375 = true := by decide +kernel
theorem cnt9 : shutFrom (clearB 0 1536) (cntUse ++ lastUse) 2474 192 = true := by decide +kernel
theorem cnt10 : shutFrom (clearB 0 1536) (cntUse ++ lastUse) 2666 441 = true := by decide +kernel
theorem cnt11 : shutFrom (clearB 0 1536) (cntUse ++ lastUse) 3107 100 = true := by decide +kernel
theorem cnt12 : shutFrom (clearB 0 1536) (cntUse ++ lastUse) 3207 240 = true := by decide +kernel
theorem cnt13 : shutFrom (clearB 0 1536) (cntUse ++ lastUse) 3447 482 = true := by decide +kernel
end Lachesis.MegaMoeEightGpus
