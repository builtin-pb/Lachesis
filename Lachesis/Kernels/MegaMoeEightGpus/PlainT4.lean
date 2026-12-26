import Kernels.MegaMoeEightGpus.PlainT2

/-! # Tables: where lines update barriers -/

namespace Lachesis.MegaMoeEightGpus
set_option maxRecDepth 100000
theorem mbs4 : ((mbL.drop 48).take 12).all mbOk = true := by decide +kernel
theorem mbs5 : ((mbL.drop 60).take 12).all mbOk = true := by decide +kernel
theorem mbs6 : ((mbL.drop 72).take 12).all mbOk = true := by decide +kernel
theorem mbs7 : ((mbL.drop 84).take 12).all mbOk = true := by decide +kernel
end Lachesis.MegaMoeEightGpus
