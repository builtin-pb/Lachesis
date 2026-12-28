import Kernels.TopK.G1

/-! # What the model's rounding gives, run on all scores: quarter 3 of 4 -/

namespace Lachesis.TopK
set_option maxRecDepth 100000 in
theorem hs_12 : allB hsOk 12 49152 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem hs_13 : allB hsOk 12 53248 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem hs_14 : allB hsOk 12 57344 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem hs_15 : allB hsOk 12 61440 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ng_12 : allB ngOk 12 49152 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ng_13 : allB ngOk 12 53248 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ng_14 : allB ngOk 12 57344 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ng_15 : allB ngOk 12 61440 = true := by decide +kernel
end Lachesis.TopK
#print axioms Lachesis.TopK.hs_15
