import Kernels.MegaMoeEightGpus.Unit

/-! # Every line of the matrix unit is in the tables -/

namespace Lachesis.MegaMoeEightGpus
open Front

set_option maxRecDepth 100000

theorem units_ok : ((List.range len).all unitOk) = true := by decide +kernel
end Lachesis.MegaMoeEightGpus
