import Kernels.GatedDelta.Cross

namespace Lachesis.GatedDelta
set_option maxRecDepth 100000 in
theorem key_same : sameOk .key = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem key_next : nextOk .key = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem query_same : sameOk .query = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem query_next : nextOk .query = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem value_same : sameOk .value = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem value_next : nextOk .value = true := by decide +kernel
end Lachesis.GatedDelta
