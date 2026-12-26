import Kernels.TopK.G1

/-! # What the model's rounding gives, run on all scores: quarter 0 of 4 -/

namespace Lachesis.TopK
set_option maxRecDepth 100000 in
theorem hs_0 : allB hsOk 12 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem hs_1 : allB hsOk 12 4096 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem hs_2 : allB hsOk 12 8192 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem hs_3 : allB hsOk 12 12288 = true := by decide +kernel
end Lachesis.TopK
#print axioms Lachesis.TopK.hs_3
