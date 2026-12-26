import Kernels.MegaMoeEightGpus.PlainT2

/-! # Tables: where lines update barriers -/

namespace Lachesis.MegaMoeEightGpus
set_option maxRecDepth 100000
theorem mbs0 : ((mbL.drop 0).take 12).all mbOk = true := by decide +kernel
theorem mbs1 : ((mbL.drop 12).take 12).all mbOk = true := by decide +kernel
theorem mbs2 : ((mbL.drop 24).take 12).all mbOk = true := by decide +kernel
theorem mbs3 : ((mbL.drop 36).take 12).all mbOk = true := by decide +kernel
end Lachesis.MegaMoeEightGpus
