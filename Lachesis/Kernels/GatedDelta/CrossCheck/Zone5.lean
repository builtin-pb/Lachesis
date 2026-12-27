import Kernels.GatedDelta.Cross

namespace Lachesis.GatedDelta
set_option maxRecDepth 100000 in
theorem mixed_same : sameOk .mixed = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem mixed_next : nextOk .mixed = true := by decide +kernel
end Lachesis.GatedDelta
