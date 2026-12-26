import Kernels.TopK.Places

/-! # The machine's arithmetic, where nothing overflows -/

namespace Lachesis.TopK
open Front

/-- A truth value in a register. -/
def ind (p : Prop) [Decidable p] : Nat := if p then 1 else 0

section
variable {p q : Prop} [Decidable p] [Decidable q]
@[simp] theorem ind_ne : ind p ≠ 0 ↔ p := by unfold ind; split <;> simp_all
@[simp] theorem ind_eq : ind p = 0 ↔ ¬p := by unfold ind; split <;> simp_all
theorem ind_or : AluOp.apply (.or 1) [ind p, ind q] = ind (p ∨ q) := by unfold ind; split <;> split <;> simp_all <;> rfl
end

section
variable (x y z : Nat)
theorem a_add : AluOp.apply (.add 32) [x, y] = (x + y) % 2 ^ 32 := by exact id rfl
theorem a_add64 : AluOp.apply (.add 64) [x, y] = (x + y) % 2 ^ 64 := by exact id rfl
theorem a_mul : AluOp.apply (.mulLo 32) [x, y] = (x * y) % 2 ^ 32 := by exact id rfl
theorem a_mad : AluOp.apply (.madLo 32) [x, y, z] = (x * y + z) % 2 ^ 32 := by exact id rfl
theorem a_sub : AluOp.apply (.sub 32) [x, y] = ofInt 32 ((x : Int) - y) := by exact id rfl
theorem a_shr : AluOp.apply (.shr 32 false) [x, y] = (x % 2 ^ 32) >>> Nat.min (y % 2 ^ 32) 32 := by exact id rfl
theorem a_sel : AluOp.apply .selp [x, y, z] = if z = 0 then y else x := by exact id rfl
theorem a_sel_ind {p : Prop} [Decidable p] : AluOp.apply .selp [x, y, ind p] = if p then x else y := by
  rw [a_sel]; simp only [ind_eq]; split <;> simp_all
theorem a_eq : AluOp.apply (.setp .eq 32 false) [x, y] = ind (x % 2 ^ 32 = y % 2 ^ 32) := by
  simp [AluOp.apply, Cmp.on, Cmp.test, ind]; norm_cast
theorem a_ne : AluOp.apply (.setp .ne 32 false) [x, y] = ind (¬x % 2 ^ 32 = y % 2 ^ 32) := by
  simp [AluOp.apply, Cmp.on, Cmp.test, ind]; norm_cast
theorem a_ltu : AluOp.apply (.setp .lt 32 false) [x, y] = ind (x % 2 ^ 32 < y % 2 ^ 32) := by
  simp [AluOp.apply, Cmp.on, Cmp.test, ind]; norm_cast
theorem a_gtu : AluOp.apply (.setp .gt 32 false) [x, y] = ind (y % 2 ^ 32 < x % 2 ^ 32) := by
  simp [AluOp.apply, Cmp.on, Cmp.test, ind]; norm_cast
theorem a_geu : AluOp.apply (.setp .ge 32 false) [x, y] = ind (y % 2 ^ 32 ≤ x % 2 ^ 32) := by
  simp [AluOp.apply, Cmp.on, Cmp.test, ind]; norm_cast
theorem a_leu : AluOp.apply (.setp .le 32 false) [x, y] = ind (x % 2 ^ 32 ≤ y % 2 ^ 32) := by
  simp [AluOp.apply, Cmp.on, Cmp.test, ind]; norm_cast
theorem a_lts : AluOp.apply (.setp .lt 32 true) [x, y] = ind (toInt 32 x < toInt 32 y) := by simp [AluOp.apply, Cmp.on, Cmp.test, ind]
theorem a_gts : AluOp.apply (.setp .gt 32 true) [x, y] = ind (toInt 32 y < toInt 32 x) := by simp [AluOp.apply, Cmp.on, Cmp.test, ind]
end

section
variable (x y z : Nat)
theorem a_mulWide : AluOp.apply (.mulWide 32 false) [x, y] = (x % 2 ^ 32) * (y % 2 ^ 32) := by
  have h : x % 2 ^ 32 * (y % 2 ^ 32) < 2 ^ 64 := by have := Nat.mul_lt_mul'' (Nat.mod_lt x (show 2 ^ 32 > 0 by decide)) (Nat.mod_lt y (show 2 ^ 32 > 0 by decide)); norm_num at this ⊢; omega
  change ofInt 64 (((x % 2 ^ 32 : Nat) : Int) * ((y % 2 ^ 32 : Nat) : Int)) = _
  unfold ofInt; rw [← Nat.cast_mul]; generalize x % 2 ^ 32 * (y % 2 ^ 32) = z at *; omega
theorem a_shl : AluOp.apply (.shl 32) [x, y] = x * 2 ^ Nat.min (y % 2 ^ 32) 32 % 2 ^ 32 := by simp [AluOp.apply, Nat.shiftLeft_eq]
theorem a_shl64 : AluOp.apply (.shl 64) [x, y] = x * 2 ^ Nat.min (y % 2 ^ 32) 64 % 2 ^ 64 := by simp [AluOp.apply, Nat.shiftLeft_eq]
theorem a_cvt64 : AluOp.apply (.cvt 64 32 false) [x] = x % 2 ^ 32 := by simp [AluOp.apply]; omega
theorem a_and : AluOp.apply (.and 32) [x, y] = (x &&& y) % 2 ^ 32 := by simp [AluOp.apply]
theorem a_or : AluOp.apply (.or 32) [x, y] = (x ||| y) % 2 ^ 32 := by simp [AluOp.apply]
end
theorem br_ind {p : Prop} [Decidable p] (T0 T1 : Tree) : br (ind p) T0 T1 = if p then T1 else T0 := by unfold br ind; by_cases h : p <;> simp [h]
theorem br_yes {p : Prop} [Decidable p] (h : p) (T0 T1 : Tree) : br (ind p) T0 T1 = T1 := by rw [br_ind, ite_eq_left h]
theorem br_not {p : Prop} [Decidable p] (h : ¬p) (T0 T1 : Tree) : br (ind p) T0 T1 = T0 := by rw [br_ind, ite_eq_right h]
theorem toInt_small {x : Nat} (h : x < 2 ^ 31) : toInt 32 x = x := by unfold toInt; rw [ite_eq_left (by omega), Nat.mod_eq_of_lt (by omega)]
theorem toInt_eq {x : Nat} (h : x < 2 ^ 32) : toInt 32 x = if x < 2 ^ 31 then (x : Int) else x - 2 ^ 32 := by unfold toInt; rw [Nat.mod_eq_of_lt h]
theorem ofInt_nat {w x : Nat} (h : x < 2 ^ w) : ofInt w (x : Int) = x := by
  unfold ofInt; rw [Int.emod_eq_of_lt (Int.natCast_nonneg x) (by exact_mod_cast h)]; rfl
theorem dis0 {w x : Nat} (h : x < 2 ^ w) : dis w x 0 = x := by unfold dis; rw [Int.add_zero]; exact ofInt_nat h
theorem disp {w x j : Nat} (h : x + j < 2 ^ w) : dis w x j = x + j := by unfold dis; exact_mod_cast ofInt_nat (x := x + j) h
theorem a_sub64 (x y : Nat) (h : y ≤ x) (hx : x < 2 ^ 64) : AluOp.apply (.sub 64) [x, y] = x - y := by
  change ofInt 64 ((x : Int) - y) = _
  rw [show ((x : Int) - y) = ((x - y : Nat) : Int) by omega]; exact ofInt_nat (by omega)
theorem a_lt64 (x y : Nat) : AluOp.apply (.setp .lt 64 false) [x, y] = ind (x % 2 ^ 64 < y % 2 ^ 64) := by
  simp [AluOp.apply, Cmp.on, Cmp.test, ind]; norm_cast

theorem mul27 : AluOp.apply (.mulLo 64) [8, 16777216] = 134217728 := by decide +kernel
theorem or_add {a b s : Nat} (hb : b < 2 ^ s) : a * 2 ^ s ||| b = a * 2 ^ s + b := by
  rw [Nat.mul_comm, Nat.two_pow_add_eq_or_of_lt hb]
/-- What `cvta.to` divides by, where the address lies in the window. -/
theorem a_div_ind {p : Prop} [Decidable p] {x : Nat} (hp : p) : AluOp.apply (.div 64 false) [x, ind p] = x % 2 ^ 64 := by rw [show ind p = 1 from ite_eq_left hp]; exact Nat.div_one _
end Lachesis.TopK
