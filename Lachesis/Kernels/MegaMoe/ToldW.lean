import Kernels.MegaMoe.ToldV

/-! # Matrix stores that lie behind the counts -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

theorem low_matrix : ((List.range len).all fun p => match line p with
  | (_, .stmatrix n tr a xs) => tr && (Nat.beq n 1 || Nat.beq n 2) && Nat.ble xs.length 4 && Nat.ble 24 p && (awayFrom 0 64 p ⟨a, 16, false, true⟩ || within [(2819, 5395)] p && (rd (bankAt p) a).any fun t => only (ans 2818 0) t && [8, 9, 10, 11, 12, 13, 14, 15].all fun w => (List.range 2).all fun r => (List.range 32).all fun l => outside 0 64 16 (t.eval fun _ => at2818 w r l))
  | _ => true) = true := by decide +kernel
end Lachesis.MegaMoe
