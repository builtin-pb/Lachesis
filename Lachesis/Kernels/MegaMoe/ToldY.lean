import Kernels.MegaMoe.ToldW

/-! # Signals that lie behind the counts -/

namespace Lachesis.MegaMoe
open Front Flow Iv

set_option maxRecDepth 100000

/-- That the `n` bytes that operand `a` names lie past the first 64 of a shared array, by the ranges of the thread's numbers. -/
def farR (p : Nat) (a : Src Nat) (n : Nat) : Bool := Nat.ble 118 p && Nat.ble n 1024 && (rd (bankAt p) a).any fun t => (rngAt (allAt facts (plainR ++ plainG) p) p [] t).any (·.le ⟨2, 1088, 206964 - n, 1, 0⟩)
theorem low_sig : ((List.range len).all fun p => match line p with
  | (_, .cpBulk _ _ _ _ _ (some q) _ _) => Nat.ble 24 p && (farR p q 8 || awayFrom 0 64 p ⟨q, 8, true, true⟩)
  | (_, .commit a (some _)) => Nat.ble 24 p && (farR p a 8 || awayFrom 0 64 p ⟨a, 8, true, true⟩)
  | _ => true) = true := by decide +kernel
end Lachesis.MegaMoe
