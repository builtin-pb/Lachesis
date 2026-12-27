import Kernels.GatedDelta.Cross

namespace Lachesis.GatedDelta
set_option maxRecDepth 100000 in
theorem weights_same : sameOk .weights = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem weights_next : nextOk .weights = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem kk_same : sameOk .kk = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem kk_next : nextOk .kk = true := by decide +kernel
end Lachesis.GatedDelta
