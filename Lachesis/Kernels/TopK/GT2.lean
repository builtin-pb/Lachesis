import Kernels.TopK.G1

/-! # What the model's rounding gives, run on all scores: quarter 2 of 4 -/

namespace Lachesis.TopK
set_option maxRecDepth 100000 in
theorem hs_8 : allB hsOk 12 32768 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem hs_9 : allB hsOk 12 36864 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem hs_10 : allB hsOk 12 40960 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem hs_11 : allB hsOk 12 45056 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ng_8 : allB ngOk 12 32768 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ng_9 : allB ngOk 12 36864 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ng_10 : allB ngOk 12 40960 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ng_11 : allB ngOk 12 45056 = true := by decide +kernel
end Lachesis.TopK
#print axioms Lachesis.TopK.hs_11
