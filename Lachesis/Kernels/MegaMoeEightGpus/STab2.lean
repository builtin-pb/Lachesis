import Kernels.MegaMoeEightGpus.SDef

/-! # Shared addresses are in their windows: lines 2300 to 4200 -/

namespace Lachesis.MegaMoeEightGpus
set_option maxRecDepth 100000
theorem s_ok2 : ((List.range' 2300 1900).all sOk) = true := by decide +kernel
end Lachesis.MegaMoeEightGpus
