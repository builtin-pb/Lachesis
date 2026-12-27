import Kernels.GatedDelta.Cross

namespace Lachesis.GatedDelta
set_option maxRecDepth 100000 in
theorem solved_same : sameOk .solved = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem solved_next : nextOk .solved = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem rounded_same : sameOk .rounded = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem rounded_next : nextOk .rounded = true := by decide +kernel
end Lachesis.GatedDelta
