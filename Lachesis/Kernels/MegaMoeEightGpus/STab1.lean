import Kernels.MegaMoeEightGpus.SDef

/-! # Shared addresses are in their windows: lines 0 to 2300 -/

namespace Lachesis.MegaMoeEightGpus
set_option maxRecDepth 100000
theorem s_ok1 : ((List.range' 0 2300).all sOk) = true := by decide +kernel
end Lachesis.MegaMoeEightGpus
