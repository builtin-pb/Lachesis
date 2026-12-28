import Kernels.FA4SplitContext.CorrRules

/-! # Signed and packed guards -/

namespace Lachesis.FA4SplitContext.Corr
open Flow

def or32 (x y : Nat) : Nat := (x ||| y) % 2^32

def nonneg (x y : Nat) := 0 ≤ toInt 32 (or32 x y)

instance (x y : Nat) : Decidable (nonneg x y) := inferInstanceAs (Decidable (0 ≤ toInt 32 (or32 x y)))

theorem both {x y : Nat} (h : nonneg x y) : x % 2^32 < 2^31 ∧ y % 2^32 < 2^31 := by
  have low : (x ||| y) % 2^32 < 2^31 := by
    unfold nonneg or32 toInt at h
    split at h <;> omega
  have bit := Nat.testBit_lt_two_pow low
  rw [Nat.or_mod_two_pow,Nat.testBit_or,Bool.or_eq_false_iff] at bit
  simp only [Nat.testBit_eq_decide_div_mod_eq,decide_eq_false_iff_not] at bit
  omega

theorem signed_or (x y : Nat) :
    AluOp.apply (.setp .gt 32 true) [or32 x y,4294967295] = ind (nonneg x y) := by
  rw [a_gts,show toInt 32 4294967295 = -1 from by decide]
  by_cases pos : nonneg x y
  · rw [ind_one pos,ind_one (by unfold nonneg at pos; omega)]
  rw [ind_zero pos,ind_zero (by unfold nonneg at pos; omega)]

theorem packed_low (x y : Nat) :
    or32 (x * 65536 % 2^32) y % 65536 = y % 65536 := by
  unfold or32
  rw [show 65536 = 2^16 from rfl,Nat.mod_mod_of_dvd _ (by decide : 2^16 ∣ 2^32),
    Nat.or_mod_two_pow,show x * 2^16 % 2^32 % 2^16 = 0 by omega,Nat.zero_or]

end Lachesis.FA4SplitContext.Corr
