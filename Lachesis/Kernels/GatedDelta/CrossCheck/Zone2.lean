import Kernels.GatedDelta.Cross

namespace Lachesis.GatedDelta
set_option maxRecDepth 100000 in
theorem beta_same : sameOk .beta = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem beta_next : nextOk .beta = true := by decide +kernel
end Lachesis.GatedDelta
