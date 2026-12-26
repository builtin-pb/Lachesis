import Kernels.MegaMoe.PoolU
import Kernels.MegaMoe.EpiM2

/-! # Which lines touch the numbers between the products, their scales, and the results -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

/-- The bytes asked about. -/
def Midway (o : Nat) : Prop := 246465792 ≤ o ∧ o < 371311872
/-- The lines whose own operand lies there. -/
def midLs : List Nat := [3605, 4241, 4880] ++ second
def midOk (p : Nat) : Bool := (gtaps (line p).2).isEmpty || byHand.any (Nat.beq p) || Nat.beq p 627 || Nat.beq p 496 || Nat.beq p 4438 || midLs.any (Nat.beq p) || Nat.ble 118 p && (((consAt (allAt facts (ranges ++ owed) p) p).any fun c => Nat.blt c.hi c.lo) ||
  (gtaps (line p).2).all fun x => Nat.ble x.2 16 && (rd (bankAt p) x.1).any fun t => (rngAt (allAt facts (ranges ++ owed) p) p [] t).any fun r => r.le ⟨1, 0, 246465792 - x.2, 1, 0⟩)
theorem mids1 : ((List.range' 0 2800).all midOk) = true := by decide +kernel
theorem mids2 : ((List.range' 2800 1700).all midOk) = true := by decide +kernel
theorem mids3 : ((List.range' 4500 1430).all midOk) = true := by decide +kernel
theorem mid_lines {p : Nat} (hp : p < len) : midOk p = true := by
  unfold len at hp
  rcases Nat.lt_or_ge p 2800 with h | h
  · exact List.all_eq_true.1 mids1 p (List.mem_range'_1.2 (by omega))
  rcases Nat.lt_or_ge p 4500 with h' | h'
  · exact List.all_eq_true.1 mids2 p (List.mem_range'_1.2 (by omega))
  · exact List.all_eq_true.1 mids3 p (List.mem_range'_1.2 (by omega))
end Lachesis.MegaMoe
