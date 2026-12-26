import Kernels.MegaMoeEightGpus.SDef

/-! # Shared addresses are in their windows: lines 4200 to 6503 -/

namespace Lachesis.MegaMoeEightGpus
set_option maxRecDepth 100000
theorem s_ok3 : ((List.range' 4200 2303).all sOk) = true := by decide +kernel
end Lachesis.MegaMoeEightGpus
