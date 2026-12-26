import Kernels.MegaMoeEightGpus.FullT

namespace Lachesis.MegaMoeEightGpus
set_option maxRecDepth 100000
theorem tc_ok1 : (((tcL.drop 0).take 9).all tcOk) = true := by decide +kernel
end Lachesis.MegaMoeEightGpus
