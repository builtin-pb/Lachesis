import Kernels.MegaMoeEightGpus.OwnCross
import Kernels.MegaMoeEightGpus.CountR

/-! # The last loop's ends: tables -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp

set_option maxRecDepth 100000

/-- How often a lane of the last eight warps has been at line 5808, by its line; and how much oftener any lane at the loop's head than at its last line. -/
theorem z5808 : ∀ r ∈ [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], ∀ q < tlen, potR (tab [(0, 28, 0), (117, 123, 0), (138, 144, 0), (188, 189, 0), (277, 287, 0), (1088, 1091, 0), (1102, 1108, 0), (1952, 1953, 0), (3249, 5809, 0), (5809, 6483, 1), (6486, 6487, 1), (6492, 6502, 0)]) [(5808, 1)] r q = true := tabR_ok (by decide +kernel)
theorem z6481 : ∀ q < tlen, potOk (tab [(0, 5836, 0), (5836, 6482, 1), (6482, 6502, 0)]) [(5835, 1), (6481, -1)] q = true := tab_ok (by decide +kernel)
/-- The first half row of a warp. -/
def firstHalfT : Term := .ternary (.madLo 32) (.binary (.add 32) (.var 284) (.lit 4294967288)) (.lit 148) (.unary .mov (.var 3))
theorem last_brs : (line 5808 = (some (5160, true), .bra 6486) ∧ look (bankAt 5808) 5160 = some (.binary (.setp .ge 32 false) firstHalfT (.binary (.shl 32) (.var 46500) (.lit 1)))) ∧
    (line 6481 = (some (5761, true), .bra 5835) ∧ look (bankAt 6481) 5761 = some (.binary (.setp .lt 32 false) (.binary (.add 32) (.var 164000) (.lit 1184)) (.binary (.shl 32) (.var 46500) (.lit 1)))) ∧ flat 5809 5835 = true ∧ headOf 6481 = 6367 := by decide +kernel

end Lachesis.MegaMoeEightGpus
