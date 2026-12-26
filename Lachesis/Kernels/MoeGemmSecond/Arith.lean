import Kernels.MoeGemmSecond.Scales
import Proofs.Kit.Flow.Arith

/-! # The arithmetic of the text's lines -/

namespace Lachesis.MoeGemmSecond
open Front Flow

section
variable {x y z v w p q : Nat}

/-- Three bits, seven places up. -/
theorem aMid (h : x = 128 * z) (hv : 128 * (z % 8) = v) : AluOp.apply (.and 32) [x, 896] = v := by
  subst h; subst hv
  rw [a_and (Nat.lt_of_le_of_lt Nat.and_le_right (by decide))]
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, show 128 = 2 ^ 7 from rfl, show 896 = 2 ^ 7 * (2 ^ 3 - 1) from rfl, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul, show 8 = 2 ^ 3 from rfl, ← Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_and]
  by_cases hi : 7 ≤ i <;> simp [hi]
/-- A bit set above a number's low bits and below the rest. -/
theorem aOr20 (h : x = 2 ^ 21 * z + w) (hw : w < 2 ^ 20) (hx : x + 1048576 < 4294967296) : AluOp.apply (.or 32) [x, 1048576] = x + 1048576 := by
  have e : x ||| 1048576 = x + 1048576 := by
    subst h
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_or, show 2 ^ 21 * z + w + 1048576 = 2 ^ 21 * z + (2 ^ 20 * 1 + w) by omega, Nat.testBit_two_pow_mul_add _ (show w < 2 ^ 21 by omega), Nat.testBit_two_pow_mul_add _ (show 2 ^ 20 * 1 + w < 2 ^ 21 by omega),
      Nat.testBit_two_pow_mul_add _ hw, show (1048576 : Nat) = 2 ^ 20 from rfl, Nat.testBit_two_pow]
    by_cases h1 : i < 21
    · by_cases h2 : i < 20
      · simp [h1, h2, show ¬20 = i by omega]
      · obtain rfl : i = 20 := by omega
        simp
    · simp [h1, show ¬20 = i by omega]
  change (x ||| 1048576) % 4294967296 = _
  rw [e]; exact Nat.mod_eq_of_lt hx
theorem ltIf (hx : x < 4294967296) (hy : y < 4294967296) : AluOp.apply (.setp .lt 32 false) [x, y] = if x < y then 1 else 0 := by
  rw [a_ltu, Nat.mod_eq_of_lt (show x < 2 ^ 32 from hx), Nat.mod_eq_of_lt (show y < 2 ^ 32 from hy)]; rfl
theorem selIf {c : Prop} [Decidable c] (h : x = v) : AluOp.apply .selp [x, y, if c then 1 else 0] = if c then v else y := by
  subst h; by_cases hc : c <;> simp [AluOp.apply, hc]
theorem ltS (hx : x < 2 ^ 31) : AluOp.apply (.setp .lt 32 true) [x, 0] = 0 := by
  refine (a_lts ..).trans (ind_zero ?_)
  rw [toInt_small hx, toInt_small (by decide)]; omega

/-! Addresses -/

variable {c o o' : Nat}
theorem adr_lt (ho : o < 213820) : adr c o < 2 ^ 25 := by rw [adr_eq]; omega
theorem sMov : AluOp.apply .mov [c % 2 * 2 ^ 24 + 1024] = adr c 0 := by rw [adr_eq]; rfl
theorem sAdd (h : o + x = o') (ho : o' < 213820) : AluOp.apply (.add 32) [adr c o, x] = adr c o' := by
  subst h; have := adr_lt (c := c) ho; rw [← adr_add] at this ⊢; exact ((a_add ..).trans (by omega))
theorem sMad (h : o + x * y = o') (ho : o' < 213820) : AluOp.apply (.madLo 32) [x, y, adr c o] = adr c o' := by
  subst h; have := adr_lt (c := c) ho; rw [← adr_add] at this ⊢; exact ((a_mad ..).trans (by omega))
theorem sCvt (ho : o < 213820) : AluOp.apply (.cvt 64 32 false) [adr c o] = adr c o := (a_cvt ..).trans (by have := adr_lt (c := c) ho; omega)
theorem and_split {a b u w k : Nat} (hu : u < 2 ^ k) (hw : w < 2 ^ k) : (2 ^ k * a + u) &&& (2 ^ k * b + w) = 2 ^ k * (a &&& b) + (u &&& w) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ hu, Nat.testBit_two_pow_mul_add _ hw, Nat.testBit_two_pow_mul_add _ (Nat.lt_of_le_of_lt Nat.and_le_left hu)]
  split <;> rw [Nat.testBit_and]
theorem sLead (ho : o < 213820) (h8 : o % 8 = 0) : AluOp.apply (.and 32) [adr c o, 4278190072] = adr (ld c) o := by
  have key : (c % 2 * 2 ^ 24 + (1024 + o)) &&& 4278190072 = 1024 + o := by
    obtain ⟨z, hz⟩ : ∃ z, 1024 + o = 8 * z := ⟨(1024 + o) / 8, by omega⟩
    rw [hz, show c % 2 * 2 ^ 24 + 8 * z = 2 ^ 3 * (2 ^ 21 * (c % 2) + z) + 0 by omega, show 4278190072 = 2 ^ 3 * (2 ^ 21 * 254 + (2 ^ 21 - 1)) + 0 from rfl,
      and_split (by decide) (by decide), and_split (by omega) (by decide), Nat.and_two_pow_sub_one_of_lt_two_pow (by omega)]
    rcases Nat.mod_two_eq_zero_or_one c with h | h <;> rw [h] <;> simp
  rw [adr_lead, adr_own]
  rw [a_and (by rw [key]; omega), key]; omega
theorem sShr (hc : c % 2 = 0) (h : (1024 + o) / 16 = v) (ho : o < 213820) : AluOp.apply (.shr 32 false) [adr c o, 4] = v := by
  refine ((a_shr_div (P := 16) (by decide)).trans ?_)
  rw [adr_eq, hc]; omega
end

theorem odd_not {v m : Nat} (h : v % 2 ≠ m % 2) : Phase.odd .parity v = odd m := by
  unfold odd Phase.odd; rcases Nat.mod_two_eq_zero_or_one v with a | a <;> rcases Nat.mod_two_eq_zero_or_one m with b | b <;> simp [a, b] at h ⊢

/-! ## Rules as the walks use them -/

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {n pc m cl : Nat} {b b' : Regs} {F F' : List Entry}

/-- An address, its offset written another way. -/
theorem sEq {a : Src Reg} {c o o' : Nat} (h : opd (win t) b a = some (adr c o)) (e : o = o') : opd (win t) b a = some (adr c o') := e ▸ h
theorem vEq {a : Src Reg} {o o' : Nat} (h : opd (win t) b a = some o) (e : o = o') : opd (win t) b a = some o' := e ▸ h

theorem dA {r c o o' w : Nat} (h : b.lookup r = some (adr c o)) (ho : o < 213820) (hw : 32 ≤ w) (e : o = o') : opd (win t) b (.disp r w 0) = some (adr c o') := by
  subst e
  have h1 := adr_lt (c := c) ho
  have h2 : 2 ^ 32 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  simp only [opd, h, Option.map_some, Int.add_zero]
  exact congrArg some (ofInt_nat (by omega))

theorem dV {r x x' : Nat} (h : b.lookup r = some x) (hx : x < 2 ^ 64) (e : x = x') : opd (win t) b (.disp r 64 0) = some x' := by
  subst e
  simp only [opd, h, Option.map_some, Int.add_zero]
  exact congrArg some (ofInt_nat hx)
end

end Lachesis.MoeGemmSecond
