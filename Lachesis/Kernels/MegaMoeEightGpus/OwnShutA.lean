import Kernels.MegaMoeEightGpus.OwnShutT

/-! # The table of the lines that are clear of the rows' places and of the barriers there -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000
set_option Elab.async false

theorem clr0 : shutFrom clear3 allUse 0 1192 = true := by decide +kernel
theorem clr1 : shutFrom clear3 allUse 1192 91 = true := by decide +kernel
theorem clr2 : shutFrom clear3 allUse 1283 203 = true := by decide +kernel
theorem clr3 : shutFrom clear3 allUse 1486 117 = true := by decide +kernel
theorem clr4 : shutFrom clear3 allUse 1603 43 = true := by decide +kernel
theorem clr5 : shutFrom clear3 allUse 1646 150 = true := by decide +kernel
theorem clr6 : shutFrom clear3 allUse 1796 63 = true := by decide +kernel
theorem clr7 : shutFrom clear3 allUse 1859 240 = true := by decide +kernel
theorem clr8 : shutFrom clear3 allUse 2099 375 = true := by decide +kernel
theorem clr9 : shutFrom clear3 allUse 2474 192 = true := by decide +kernel
theorem clr10 : shutFrom clear3 allUse 2666 441 = true := by decide +kernel
theorem clr11 : shutFrom clear3 allUse 3107 100 = true := by decide +kernel
theorem clr12 : shutFrom clear3 allUse 3207 240 = true := by decide +kernel
theorem clr13 : shutFrom clear3 allUse 3447 482 = true := by decide +kernel
end Lachesis.MegaMoeEightGpus
