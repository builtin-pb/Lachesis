import Kernels.MegaMoe.FullT

namespace Lachesis.MegaMoe
set_option maxRecDepth 100000
theorem tc_ok3 : (((tcL.drop 30).take 15).all tcOk) = true := by decide +kernel
end Lachesis.MegaMoe
