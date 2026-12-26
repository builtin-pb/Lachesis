import Kernels.MegaMoe.FullT

namespace Lachesis.MegaMoe
set_option maxRecDepth 100000
theorem tc_ok1 : (((tcL.drop 0).take 15).all tcOk) = true := by decide +kernel
end Lachesis.MegaMoe
