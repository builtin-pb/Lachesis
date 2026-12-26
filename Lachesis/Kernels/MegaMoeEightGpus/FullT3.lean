import Kernels.MegaMoeEightGpus.FullT

namespace Lachesis.MegaMoeEightGpus
set_option maxRecDepth 100000
theorem tc_ok3 : (((tcL.drop 18).take 9).all tcOk) = true := by decide +kernel
end Lachesis.MegaMoeEightGpus
