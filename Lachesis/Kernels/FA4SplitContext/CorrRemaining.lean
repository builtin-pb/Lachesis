import Kernels.FA4SplitContext.CorrSign

/-! # The widened count of available rows

F5246–5250 and F6054–6060 compute the same difference. Even a bogus
prefix, extent and tile leave a signed 64-bit result. For nonnegative
prefix and tile the result cannot exceed the space left in Q. -/

namespace Lachesis.FA4SplitContext.Corr
open Flow

def extend (x : Nat) := ofInt 64 (toInt 32 x)
def wide (x k : Nat) := ofInt 64 (toInt 32 x * (k : Int))
def limit (Q p l : Nat) :=
  (AluOp.min 32 true).apply [l,ofInt 32 ((Q : Int)-p)]
def remaining (Q p l m : Nat) :=
  ofInt 64 ((extend (limit Q p l) : Int) - wide m 256)
def upper (Q p l m : Nat) :=
  (18446744073709551488 + ofInt 64 ((extend (limit Q p l) : Int) - (wide m 2 * 128 % 2^64 : Nat))) % 2^64

-- Put the large immediate on the left in all intermediate expressions.
theorem swapped {x y : Nat} : AluOp.apply (.add 64) [x,y] = (y+x)%2^64 := by
  rw [a_add,Nat.add_comm]

theorem sign_bound (x : Nat) : -(2^31) ≤ toInt 32 x ∧ toInt 32 x < 2^31 := by
  unfold toInt
  split <;> omega

theorem effective (x : Nat) (small : x%2^32 < 2^31) : toInt 32 x = (x%2^32 : Nat) := by
  unfold toInt
  rw [if_pos small]

theorem expand (x : Nat) (small : x%2^32 < 2^31) : extend x = x%2^32 := by
  rw [extend,effective x small,ofInt_nat (by omega)]

theorem product (x k : Nat) (small : x%2^32 < 2^31) (hk : k ≤ 1024) :
    wide x k = x%2^32*k := by
  rw [wide,effective x small,← Int.natCast_mul,ofInt_nat]
  have := Nat.mul_le_mul_left (x%2^32) hk
  omega

theorem awide {x k : Nat} (hk : k < 2^31) :
    AluOp.apply (.mulWide 32 true) [x,k] = wide x k := by
  change ofInt 64 (toInt 32 x * toInt 32 k) = _
  rw [toInt_small hk]
  rfl

theorem limit_le (Q p l : Nat) (small : Q ≤ 1024) (pos : p%2^32 < 2^31) :
    toInt 32 (limit Q p l) ≤ (Q : Int) - (p%2^32 : Nat) := by
  let z := ofInt 32 ((Q : Int)-p)
  have eq : toInt 32 z = (Q : Int) - (p%2^32 : Nat) := by
    unfold toInt z ofInt
    split <;> omega
  change toInt 32 (if decide (toInt 32 z < toInt 32 l) then z % 2^32 else l % 2^32) ≤ _
  have em (x : Nat) : toInt 32 (x % 2^32) = toInt 32 x := by
    unfold toInt
    rw [Nat.mod_mod]
  split
  · rw [em,eq]
  rename_i h
  rw [em]
  exact (le_of_not_gt (by simpa using h)).trans_eq eq

theorem difference (Q p l m : Nat) (pos : m%2^32 < 2^31) :
    toInt 64 (remaining Q p l m) = toInt 32 (limit Q p l) - 256 * (m%2^32 : Nat) := by
  rw [remaining,product m 256 pos (by decide),extend]
  have b := sign_bound (limit Q p l)
  generalize toInt 32 (limit Q p l) = z at *
  unfold toInt ofInt
  split <;> omega

theorem shifted (Q p l m : Nat) (pos : m%2^32 < 2^31) :
    toInt 64 (upper Q p l m) = toInt 64 (remaining Q p l m) - 128 := by
  rw [difference Q p l m pos,upper,product m 2 pos (by decide),extend]
  have b := sign_bound (limit Q p l)
  generalize toInt 32 (limit Q p l) = z at *
  unfold toInt ofInt
  split <;> omega

theorem fits_rows {Q p l m row : Nat} (small : Q ≤ 1024) (ok : nonneg p m)
    (room : (row : Int) < toInt 64 (remaining Q p l m)) :
    p%2^32 + 256*(m%2^32) + row < Q := by
  obtain ⟨pp,pm⟩ := both ok
  rw [difference Q p l m pm] at room
  have := limit_le Q p l small pp
  omega

end Lachesis.FA4SplitContext.Corr
