import Kernels.GemmListener.WalkArith

/-! # Small facts for the loading warp -/

namespace Lachesis.GemmListener
open Front

variable {k : KLaunch} {c v : Nat} {a : Nat → Nat}

theorem first_row : firstRow k c a v % 256 = 0 ∧ firstRow k c a v < 4294967296 := by unfold firstRow; omega
theorem first_col : firstCol k c a v % 128 = 0 ∧ firstCol k c a v < 4294967296 := by unfold firstCol; omega

theorem bits_lt {x p n : Nat} : bits x p n < 2 ^ n := Nat.mod_lt _ (Nat.two_pow_pos n)
open Flow in
theorem a_les {w : Nat} (x y : Nat) : AluOp.apply (.setp .le w true) [x, y] = ind (toInt w x ≤ toInt w y) := by simp [AluOp.apply, Cmp.on, Cmp.test, ind]
theorem a_sar {x j P : Nat} (hx : x < 2 ^ 31) (hP : 2 ^ Nat.min (j % 2 ^ 32) 32 = P) (hv : x / P = c) : AluOp.apply (.shr 32 true) [x, j] = c := by
  subst hP hv
  change ofInt 32 (toInt 32 x / 2 ^ Nat.min (j % 2 ^ 32) 32) = _
  rw [show toInt 32 x = (x : Int) by unfold toInt; omega, show ((x : Int) / 2 ^ Nat.min (j % 2 ^ 32) 32) = ((x / 2 ^ Nat.min (j % 2 ^ 32) 32 : Nat) : Int) by push_cast; rfl]
  exact Flow.ofInt_nat (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))
theorem a_neg {x : Nat} (hx : x < 2 ^ 32) (hv : (2 ^ 32 - x) % 2 ^ 32 = c) : AluOp.apply (.neg 32) [x] = c := by
  change ofInt 32 (-(x : Int)) = _
  unfold ofInt; omega
theorem toInt_small {x : Nat} (h : x < 2 ^ 31) : toInt 32 x = x := by unfold toInt; omega

theorem slice_lt : slice k c a v < 2 ^ 31 := by
  cases v with
  | zero => exact Nat.two_pow_pos 31
  | succ v => exact Nat.lt_of_lt_of_le bits_lt (by decide)

end Lachesis.GemmListener
