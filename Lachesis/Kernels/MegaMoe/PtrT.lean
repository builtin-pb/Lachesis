import Kernels.MegaMoe.Col0
import Kernels.MegaMoe.Reach
import Kernels.MegaMoe.Start

/-! # Where stores into shared memory stand to the allocation's word -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

theorem ctl_ptr : (ctl.all fun p => [2983, 4623, 4950, 5340].any (Nat.beq p) || (taps (line p).2).all fun x => !x.wr || awayFrom 205936 205940 p x) = true := by decide +kernel
theorem spots_ptr : ((List.range len).all fun p => match (line p).2 with | .alloc .. => true | _ => (spots' p).all fun x => awayFrom 205568 205940 p ⟨x.1, x.2, true, true⟩) = true := by decide +kernel
def bulkPtr (p : Nat) : Bool := match line p with
  | (_, .cpBulk dw sw _ src sz _ cm g) => cm.isNone && !g && Nat.ble 24 p && (decide (dw = .sp .global) || decide (dw = .cluster) && decide (sw = .sp .global) && spanOk p src sz)
  | (_, .stmatrix n tr a xs) => tr && (Nat.beq n 1 || Nat.beq n 2) && Nat.ble xs.length 4 && Nat.ble 24 p && (awayFrom 205568 205940 p ⟨a, 16, false, true⟩ || within [(2819, 5395)] p && (rd (bankAt p) a).any fun t => only (ans 2818 0) t && [8, 9, 10, 11, 12, 13, 14, 15].all fun w => (List.range 2).all fun r => (List.range 32).all fun l => outside 205568 205940 16 (t.eval fun _ => at2818 w r l))
  | _ => true
theorem bulks_ptr : ((List.range len).all bulkPtr) = true := by decide +kernel
/-- The copies' and the commits' barriers. -/
theorem sig_ptr : ((List.range len).all fun p => match line p with
  | (_, .cpBulk _ _ _ _ _ (some q) _ _) => awayFrom 205936 205940 p ⟨q, 8, true, true⟩
  | (_, .commit a (some _)) => Nat.ble 24 p && awayFrom 205936 205940 p ⟨a, 8, true, true⟩
  | _ => true) = true := by decide +kernel
end Lachesis.MegaMoe
