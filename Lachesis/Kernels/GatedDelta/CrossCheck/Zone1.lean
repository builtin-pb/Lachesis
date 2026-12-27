import Kernels.GatedDelta.Cross

namespace Lachesis.GatedDelta
set_option maxRecDepth 100000 in
theorem gate_same : sameOk .gate = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem gate_next : nextOk .gate = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem prod_same : sameOk .prod = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem prod_next : nextOk .prod = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem output_same : sameOk .output = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem output_next : nextOk .output = true := by decide +kernel
end Lachesis.GatedDelta
