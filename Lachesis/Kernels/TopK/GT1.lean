import Kernels.TopK.G1

/-! # What the model's rounding gives, run on all scores: quarter 1 of 4 -/

namespace Lachesis.TopK
set_option maxRecDepth 100000 in
theorem hs_4 : allB hsOk 12 16384 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem hs_5 : allB hsOk 12 20480 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem hs_6 : allB hsOk 12 24576 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem hs_7 : allB hsOk 12 28672 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ng_4 : allB ngOk 12 16384 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ng_5 : allB ngOk 12 20480 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ng_6 : allB ngOk 12 24576 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ng_7 : allB ngOk 12 28672 = true := by decide +kernel
end Lachesis.TopK
#print axioms Lachesis.TopK.hs_7
