import Kernels.MegaMoeEightGpus.Held

/-! # Where a lane of the epilogue reads back what was stored -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp

set_option maxRecDepth 100000

/-- Where a lane of the epilogue reads back what was stored. -/
def at2835 (w r l : Nat) : Nat := r * 2 ^ 24 + 1024 + 8192 * ((w - 8) / 4) + ((16 * (((2 * (w % 4) + l / 16) ^^^ l) % 8)) ||| (4096 * (l % 16 / 8))) + 128 * (2 * (w % 4) + l / 16)
theorem held2835 : heldOk 3353 [(3354, 5767), (6492, 6502)] at2835 = true := by decide +kernel
end Lachesis.MegaMoeEightGpus
