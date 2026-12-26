import Kernels.MegaMoeEightGpus.GWho

/-! # Which lines store for all devices -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

/-- That operand `a` of line `p` is the number `n`. -/
def isLit (p : Nat) (a : Src Nat) (n : Nat) : Bool := (rd (bankAt p) a).any fun t => sameT (strip t) (.lit n)
/-- A line that updates or stores global memory for all devices: of the updates of eight bytes three are the announcements, one adds -1 and one adds 1. -/
def farSt (p : Nat) : Bool := match line p with
  | (g, .st (.strong .relaxed .sys) sp _ _ xs) => !glob sp || g.isNone && Nat.beq xs.length 1 && [355, 392, 429, 480].any (Nat.beq p)
  | (g, .red (.strong _ .sys) sp k m _ _ xs) => !glob sp || g.isNone && Nat.beq m 1 && Nat.beq xs.length 1 && (!Nat.beq k 8 || [362, 399, 436].any (Nat.beq p) || Nat.beq p 3273 && xs.all (isLit p · 18446744073709551615) || Nat.beq p 5799 && xs.all (isLit p · 1))
  | (_, .atom (.strong _ .sys) sp ..) => !glob sp
  | _ => true
theorem far_lines : ((List.range len).all farSt) = true := by decide +kernel
end Lachesis.MegaMoeEightGpus
