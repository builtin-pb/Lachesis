import Proofs.Kit.Lines

/-!
# The machine's arithmetic, as numbers

What `AluOp.apply` gives, for the lines that compilers write: an equation for each, the word size `w` left open, or with conditions under which the result is the plain number. In a walk `(a_add ..).trans (by omega)` says which number a line leaves; `simp only` with the equations finds it. A predicate register holds `ind p`.
-/

namespace Lachesis.Flow

/-- A truth value in a register. -/
def ind (p : Prop) [Decidable p] : Nat := if p then 1 else 0

section
variable {p q : Prop} [Decidable p] [Decidable q]
@[simp] theorem ind_ne : ind p ≠ 0 ↔ p := by unfold ind; split <;> simp_all
@[simp] theorem ind_eq : ind p = 0 ↔ ¬p := by unfold ind; split <;> simp_all
theorem ind_one (h : p) : ind p = 1 := ite_eq_left h
theorem ind_zero (h : ¬p) : ind p = 0 := ite_eq_right h
theorem ind_or : AluOp.apply (.or 1) [ind p, ind q] = ind (p ∨ q) := by unfold ind; split <;> split <;> simp_all <;> rfl
theorem ind_and : AluOp.apply (.and 1) [ind p, ind q] = ind (p ∧ q) := by unfold ind; split <;> split <;> simp_all <;> rfl
theorem ind_not : AluOp.apply (.not 1) [ind p] = ind (¬p) := by by_cases h : p <;> simp [ind, h] <;> rfl
end

section
variable {w : Nat} (x y z : Nat)
theorem a_mov : AluOp.apply .mov [x] = x := by exact id rfl
theorem a_add : AluOp.apply (.add w) [x, y] = (x + y) % 2 ^ w := by exact id rfl
theorem a_mul : AluOp.apply (.mulLo w) [x, y] = (x * y) % 2 ^ w := by exact id rfl
theorem a_mad : AluOp.apply (.madLo w) [x, y, z] = (x * y + z) % 2 ^ w := by exact id rfl
theorem a_sub : AluOp.apply (.sub w) [x, y] = ofInt w ((x : Int) - y) := by exact id rfl
theorem a_not : AluOp.apply (.not w) [x] = 2 ^ w - 1 - x % 2 ^ w := by exact id rfl
theorem a_shr : AluOp.apply (.shr w false) [x, y] = (x % 2 ^ w) >>> Nat.min (y % 2 ^ 32) w := by exact id rfl
theorem a_div : AluOp.apply (.div w false) [x, y] = x % 2 ^ w / (y % 2 ^ w) := by exact id rfl
theorem a_cvt {v : Nat} : AluOp.apply (.cvt v w false) [x] = x % 2 ^ w % 2 ^ v := by exact id rfl
theorem a_sel : AluOp.apply .selp [x, y, z] = if z = 0 then y else x := by exact id rfl
theorem a_sel_ind {p : Prop} [Decidable p] : AluOp.apply .selp [x, y, ind p] = if p then x else y := by
  rw [a_sel]; simp only [ind_eq]; split <;> simp_all
theorem a_eq : AluOp.apply (.setp .eq w false) [x, y] = ind (x % 2 ^ w = y % 2 ^ w) := by
  simp [AluOp.apply, Cmp.on, Cmp.test, ind]; norm_cast
theorem a_ne : AluOp.apply (.setp .ne w false) [x, y] = ind (¬x % 2 ^ w = y % 2 ^ w) := by
  simp [AluOp.apply, Cmp.on, Cmp.test, ind]; norm_cast
theorem a_ltu : AluOp.apply (.setp .lt w false) [x, y] = ind (x % 2 ^ w < y % 2 ^ w) := by
  simp [AluOp.apply, Cmp.on, Cmp.test, ind]; norm_cast
theorem a_gtu : AluOp.apply (.setp .gt w false) [x, y] = ind (y % 2 ^ w < x % 2 ^ w) := by
  simp [AluOp.apply, Cmp.on, Cmp.test, ind]; norm_cast
theorem a_geu : AluOp.apply (.setp .ge w false) [x, y] = ind (y % 2 ^ w ≤ x % 2 ^ w) := by
  simp [AluOp.apply, Cmp.on, Cmp.test, ind]; norm_cast
theorem a_lts : AluOp.apply (.setp .lt w true) [x, y] = ind (toInt w x < toInt w y) := by simp [AluOp.apply, Cmp.on, Cmp.test, ind]
theorem a_gts : AluOp.apply (.setp .gt w true) [x, y] = ind (toInt w y < toInt w x) := by simp [AluOp.apply, Cmp.on, Cmp.test, ind]
theorem a_ges : AluOp.apply (.setp .ge w true) [x, y] = ind (toInt w y ≤ toInt w x) := by simp [AluOp.apply, Cmp.on, Cmp.test, ind]
end

/-! ## Where nothing is lost -/

section
variable {w x y k P : Nat}

theorem ofInt_nat (h : x < 2 ^ w) : ofInt w (x : Int) = x := by
  unfold ofInt; rw [show (x : Int) % 2 ^ w = ((x % 2 ^ w : Nat) : Int) by push_cast; rfl, Int.toNat_natCast]
  exact Nat.mod_eq_of_lt h

/-- An operand `[a + j]`. -/
theorem ofInt_add {a b : Nat} {j : Int} (h : (a : Int) + j = b) (hb : b < 2 ^ w) : ofInt w ((a : Int) + j) = b := by rw [h]; exact ofInt_nat hb

theorem div_ok {sg : Bool} (h : y % 2 ^ w ≠ 0) : AluOp.unspec (.div w sg) [x, y] = none := by simp only [AluOp.unspec]; exact ite_eq_right h

theorem a_sub_nat (hy : y ≤ x) (hx : x < 2 ^ w) : AluOp.apply (.sub w) [x, y] = x - y := by
  rw [a_sub, show (x : Int) - y = ((x - y : Nat) : Int) from (Int.ofNat_sub hy).symm]
  exact ofInt_nat (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hx)

theorem a_div_nat (hx : x < 2 ^ w) (hy : y < 2 ^ w) : AluOp.apply (.div w false) [x, y] = x / y := by
  rw [a_div, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

theorem a_min (hx : x < 2 ^ w) (hy : y < 2 ^ w) : AluOp.apply (.min w false) [x, y] = min y x := by
  change (if decide (((y % 2 ^ w : Nat) : Int) < ((x % 2 ^ w : Nat) : Int)) = true then y % 2 ^ w else x % 2 ^ w) = _
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
  simp only [decide_eq_true_eq, Int.ofNat_lt]
  split <;> omega

theorem a_wide (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) : AluOp.apply (.mulWide 32 false) [x, y] = x * y := by
  change ofInt 64 ((x % 2 ^ 32 * (y % 2 ^ 32) : Nat) : Int) = _
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
  exact ofInt_nat (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt hx hy) (by decide))

/-- A shift by `k` is a product with `P`, which is `2 ^ k` and is told as a number: `(by decide)`. -/
theorem a_shl (hP : 2 ^ Nat.min (k % 2 ^ 32) w = P) : AluOp.apply (.shl w) [x, k] = x * P % 2 ^ w := by
  subst hP; change x <<< _ % _ = _; rw [Nat.shiftLeft_eq]
theorem a_shr_div (hP : 2 ^ Nat.min (k % 2 ^ 32) w = P) : AluOp.apply (.shr w false) [x, k] = x % 2 ^ w / P := by
  subst hP; rw [a_shr, Nat.shiftRight_eq_div_pow]

theorem a_and (h : x &&& y < 2 ^ w) : AluOp.apply (.and w) [x, y] = x &&& y := Nat.mod_eq_of_lt h
/-- The low `k` bits. -/
theorem a_low (hy : y = 2 ^ k - 1) (hk : k ≤ w) : AluOp.apply (.and w) [x, y] = x % 2 ^ k := by
  subst hy
  rw [a_and, Nat.and_two_pow_sub_one_eq_mod]
  rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos k)) (Nat.pow_le_pow_right (by decide) hk)
/-- One bit. -/
theorem a_bit (hy : y = 2 ^ k) (hk : k < w) : AluOp.apply (.and w) [x, y] = x / 2 ^ k % 2 * 2 ^ k := by
  have e : x &&& 2 ^ k = x / 2 ^ k % 2 * 2 ^ k := by
    rw [Nat.and_two_pow, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ k) with h | h <;> rw [h] <;> simp
  subst hy
  rw [a_and, e]
  rw [e]; calc
    _ ≤ 1 * 2 ^ k := Nat.mul_le_mul_right _ (by omega)
    _ < 2 ^ w := by rw [Nat.one_mul]; exact Nat.pow_lt_pow_right (by decide) hk
theorem a_xor (hx : x < 2 ^ w) (hy : y < 2 ^ w) : AluOp.apply (.xor w) [x, y] = x ^^^ y := Nat.mod_eq_of_lt (Nat.xor_lt_two_pow hx hy)
/-- A bit turned over, and one left as it is. -/
theorem a_flip (hx : x < 2) (hw : 0 < w) : AluOp.apply (.xor w) [x, 1] = 1 - x := by
  have : 1 < 2 ^ w := Nat.one_lt_two_pow hw.ne'
  rw [a_xor (by omega) this]
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rfl
theorem a_xor_zero (hx : x < 2 ^ w) : AluOp.apply (.xor w) [x, 0] = x := by rw [a_xor hx (Nat.two_pow_pos w), Nat.xor_zero]
end

end Lachesis.Flow
