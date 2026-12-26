import Kernels.MegaMoe.SDef

/-! # Shared addresses are in their windows: lines from 4200 -/

namespace Lachesis.MegaMoe
set_option maxRecDepth 100000
theorem s_ok3 : ((List.range' 4200 1730).all sOk) = true := by decide +kernel
end Lachesis.MegaMoe
