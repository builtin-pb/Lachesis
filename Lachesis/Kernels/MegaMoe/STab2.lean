import Kernels.MegaMoe.SDef

/-! # Shared addresses are in their windows: lines from 2300 -/

namespace Lachesis.MegaMoe
set_option maxRecDepth 100000
theorem s_ok2 : ((List.range' 2300 1900).all sOk) = true := by decide +kernel
end Lachesis.MegaMoe
