import Kernels.MegaMoe.Engine

/-! # The arithmetic's results, as numbers -/

namespace Lachesis.MegaMoe
open Flow

theorem op_mov (x : Nat) : AluOp.apply .mov [x] = x := rfl
theorem op_add (w x y : Nat) : AluOp.apply (.add w) [x, y] = (x + y) % 2 ^ w := rfl
theorem op_mul (w x y : Nat) : AluOp.apply (.mulLo w) [x, y] = (x * y) % 2 ^ w := rfl
theorem op_mad (w x y z : Nat) : AluOp.apply (.madLo w) [x, y, z] = (x * y + z) % 2 ^ w := rfl
theorem op_and (w x y : Nat) : AluOp.apply (.and w) [x, y] = (x &&& y) % 2 ^ w := rfl
theorem op_or (w x y : Nat) : AluOp.apply (.or w) [x, y] = (x ||| y) % 2 ^ w := rfl
theorem op_xor (w x y : Nat) : AluOp.apply (.xor w) [x, y] = (x ^^^ y) % 2 ^ w := rfl
theorem op_shl (w x y : Nat) (h : y ≤ w) (h32 : y < 2 ^ 32) : AluOp.apply (.shl w) [x, y] = (x * 2 ^ y) % 2 ^ w := by
  have : AluOp.apply (.shl w) [x, y] = (x <<< Nat.min (y % 2 ^ 32) w) % 2 ^ w := rfl
  rw [this, Nat.mod_eq_of_lt h32, show Nat.min y w = y from Nat.min_eq_left h, Nat.shiftLeft_eq]
theorem op_shr (w x y : Nat) (h : y ≤ w) (h32 : y < 2 ^ 32) : AluOp.apply (.shr w false) [x, y] = (x % 2 ^ w) / 2 ^ y := by
  have : AluOp.apply (.shr w false) [x, y] = (x % 2 ^ w) >>> Nat.min (y % 2 ^ 32) w := rfl
  rw [this, Nat.mod_eq_of_lt h32, show Nat.min y w = y from Nat.min_eq_left h, Nat.shiftRight_eq_div_pow]
theorem op_cvt (a b x : Nat) : AluOp.apply (.cvt a b false) [x] = (x % 2 ^ b) % 2 ^ a := rfl
theorem op_sel (x y z : Nat) : AluOp.apply .selp [x, y, z] = if z = 0 then y else x := rfl
theorem op_ne (w x y : Nat) : AluOp.apply (.setp .ne w false) [x, y] = if x % 2 ^ w ≠ y % 2 ^ w then 1 else 0 := by
  have : AluOp.apply (.setp .ne w false) [x, y] = if Cmp.on .ne w false x y = true then 1 else 0 := rfl
  rw [this]; simp only [Cmp.on, Cmp.test, Bool.false_eq_true, ite_false, bne_iff_ne, ne_eq, Nat.cast_inj]
theorem op_eq (w x y : Nat) : AluOp.apply (.setp .eq w false) [x, y] = if x % 2 ^ w = y % 2 ^ w then 1 else 0 := by
  have : AluOp.apply (.setp .eq w false) [x, y] = if Cmp.on .eq w false x y = true then 1 else 0 := rfl
  rw [this]; simp only [Cmp.on, Cmp.test, Bool.false_eq_true, ite_false, beq_iff_eq, Nat.cast_inj]
theorem op_lt (w x y : Nat) : AluOp.apply (.setp .lt w false) [x, y] = if x % 2 ^ w < y % 2 ^ w then 1 else 0 := by
  have : AluOp.apply (.setp .lt w false) [x, y] = if Cmp.on .lt w false x y = true then 1 else 0 := rfl
  rw [this]; simp only [Cmp.on, Cmp.test, Bool.false_eq_true, ite_false, decide_eq_true_eq, Int.ofNat_lt]
theorem op_gt (w x y : Nat) : AluOp.apply (.setp .gt w false) [x, y] = if y % 2 ^ w < x % 2 ^ w then 1 else 0 := by
  have : AluOp.apply (.setp .gt w false) [x, y] = if Cmp.on .gt w false x y = true then 1 else 0 := rfl
  rw [this]; simp only [Cmp.on, Cmp.test, Bool.false_eq_true, ite_false, decide_eq_true_eq, Int.ofNat_lt]
theorem op_ge (w x y : Nat) : AluOp.apply (.setp .ge w false) [x, y] = if y % 2 ^ w ≤ x % 2 ^ w then 1 else 0 := by
  have : AluOp.apply (.setp .ge w false) [x, y] = if Cmp.on .ge w false x y = true then 1 else 0 := rfl
  rw [this]; simp only [Cmp.on, Cmp.test, Bool.false_eq_true, ite_false, decide_eq_true_eq, Int.ofNat_le]
theorem op_min (w x y : Nat) : AluOp.apply (.min w false) [x, y] = min (x % 2 ^ w) (y % 2 ^ w) := by
  have : AluOp.apply (.min w false) [x, y] = if Cmp.on .lt w false y x = true then y % 2 ^ w else x % 2 ^ w := rfl
  rw [this]; simp only [Cmp.on, Cmp.test, Bool.false_eq_true, ite_false, decide_eq_true_eq, Int.ofNat_lt]
  split <;> omega
theorem op_max (w x y : Nat) : AluOp.apply (.max w false) [x, y] = max (x % 2 ^ w) (y % 2 ^ w) := by
  have : AluOp.apply (.max w false) [x, y] = if Cmp.on .gt w false y x = true then y % 2 ^ w else x % 2 ^ w := rfl
  rw [this]; simp only [Cmp.on, Cmp.test, Bool.false_eq_true, ite_false, decide_eq_true_eq, Int.ofNat_lt]
  split <;> omega
theorem op_sub (w x y : Nat) (h : y ≤ x) : AluOp.apply (.sub w) [x, y] = (x - y) % 2 ^ w := by
  have h1 : AluOp.apply (.sub w) [x, y] = ofInt w ((x : Int) - y) := rfl
  have h2 : (x : Int) - y = ((x - y : Nat) : Int) := by omega
  rw [h1, h2]; simp only [ofInt]; norm_cast
theorem ofInt_add (w x k : Nat) : ofInt w ((x : Int) + (k : Int)) = (x + k) % 2 ^ w := by simp only [ofInt]; norm_cast
theorem disp_eval {ρ : Valuation} (x : Term) (w k : Nat) : Term.eval ρ (.disp x w (k : Int)) = (x.eval ρ + k) % 2 ^ w := ofInt_add ..
/-- The low four bits are all that `and` with their complement clears. -/
theorem low4 {x : Nat} (h : (x &&& 4294967280) % 2 ^ 64 = 0) : x % 2 ^ 32 < 16 := by
  rw [Nat.mod_eq_of_lt (lt_of_le_of_lt Nat.and_le_right (by decide))] at h
  by_contra hx
  obtain ⟨j, hj, -⟩ := Nat.exists_most_significant_bit (show x % 2 ^ 32 / 2 ^ 4 ≠ 0 by omega)
  rw [Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq] at hj
  have h1 : (x &&& 4294967280).testBit (4 + j) = true := by
    rw [Nat.testBit_and, show 4 + j = j + 4 from Nat.add_comm .., hj.2, Bool.true_and]
    have : ∀ j < 28, (4294967280).testBit (j + 4) = true := by decide
    exact this j (by omega)
  rw [h, Nat.zero_testBit] at h1; cases h1
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.op_sub
