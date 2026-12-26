import Kernels.MegaMoeEightGpus.LateT

/-! # The last loop: a copy is asked for once a round, and its warp meets behind it -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp

set_option maxRecDepth 100000

theorem ask5870 : ∀ q < tlen, potOk (tab [(0, 286, 0), (1088, 1095, 0), (1102, 1107, 0), (3249, 3256, 0), (3257, 5871, 0), (5871, 5895, 1), (5895, 6483, 0), (6492, 6502, 0)]) [(5870, 1), (5894, -1)] q = true := tab_ok (by decide +kernel)
theorem ask6027 : ∀ q < tlen, potOk (tab [(0, 286, 0), (1088, 1095, 0), (1102, 1107, 0), (3249, 3256, 0), (3257, 6028, 0), (6028, 6050, 1), (6050, 6483, 0), (6492, 6502, 0)]) [(6027, 1), (6049, -1)] q = true := tab_ok (by decide +kernel)
theorem come_ok : ∀ p ∈ [5892, 5893], soleOk 5870 p = true ∧ straightOk 5870 p = true ∧ flat p 5894 = true := by decide +kernel
theorem come_ok' : ∀ p ∈ [6047, 6048], soleOk 6027 p = true ∧ straightOk 6027 p = true ∧ flat p 6049 = true := by decide +kernel
theorem come_both : together 5870 = true ∧ sharedVar (ans 5870 0) = true ∧ syncLs [5894] = true ∧ together 6027 = true ∧ sharedVar (ans 6027 0) = true ∧ syncLs [6049] = true ∧ together 6361 = true := by decide +kernel
end Lachesis.MegaMoeEightGpus
