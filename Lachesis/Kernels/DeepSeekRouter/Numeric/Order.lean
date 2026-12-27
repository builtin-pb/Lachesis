import Kernels.DeepSeekRouter.Spec
import Kernels.Adam.Output.Flush

/-! # Key comparisons for finite values

The radix keys distinguish signed zeros. The consequence needed for the
reference cuts is a weak real inequality. -/

namespace Lachesis.Router.Numeric
open Lachesis.Float

private noncomputable def unsignedVal (b : Nat) : ℝ :=
  (↑((if b/2^23 = 0 then 0 else 2^23) + b%2^23 : Nat) : ℝ) *
    2^((max (b/2^23) 1 : Nat) - (150:ℤ))

private theorem unsigned_mono : Monotone unsignedVal := by
  intro a b hab
  have h : a/2^23 ≤ b/2^23 := by omega
  unfold unsignedVal
  rcases h.eq_or_lt with he|hlt
  · rw [he]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.add_le_add_left
      (show a%2^23 ≤ b%2^23 by omega) _)) (by positivity)
  rw [ite_eq_right (show b/2^23 ≠ 0 by omega)]
  by_cases ha : a/2^23 = 0
  · rw [ite_eq_left ha]
    apply mul_le_mul _ (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by positivity) (by positivity)
    exact_mod_cast (show 0 + a%2^23 ≤ 2^23+b%2^23 by omega)
  rw [ite_eq_right ha]
  calc
    _ ≤ (2:ℝ)^24 * 2^((max (a/2^23) 1 : Nat) - (150:ℤ)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (show 2^23 + a%2^23 ≤ 2^24 by omega)) (by positivity)
    _ = (2:ℝ)^23 * 2^((max (a/2^23) 1 : Nat) - (150:ℤ) + 1) := by
      rw [zpow_add₀ two_ne_zero,zpow_one,pow_succ]
      ring
    _ ≤ _ := mul_le_mul (by exact_mod_cast (show 2^23 ≤ 2^23 + b%2^23 by omega))
      (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by positivity) (by positivity)

theorem of_key {x y : Nat} (hx : x < 2^32 ∧ (f32.ex false x).fin = true)
    (hy : y < 2^32 ∧ (f32.ex false y).fin = true) (h : key x ≤ key y) : value x ≤ value y := by
  obtain ⟨s,hx',-,hex⟩ := f32_raw rfl (f32_magnitude hx.2)
  obtain ⟨t,hy',-,hey⟩ := f32_raw rfl (f32_magnitude hy.2)
  simp only [value,hex,hey,num_value,Nat.cast_one,div_one]
  change (if s then -1 else 1) * unsignedVal (x%2^31) ≤ (if t then -1 else 1) * unsignedVal (y%2^31)
  change x%2^32 = (if s then 2^31 else 0) + _ at hx'
  change y%2^32 = (if t then 2^31 else 0) + _ at hy'
  unfold key at h
  cases s <;> cases t <;> simp only [Bool.false_eq_true,↓reduceIte,one_mul,neg_one_mul] at hx' hy' ⊢
  · apply unsigned_mono
    split_ifs at h <;> omega
  · split_ifs at h <;> omega
  · unfold unsignedVal
    exact le_trans (neg_nonpos.mpr (by positivity)) (by positivity)
  · apply neg_le_neg
    apply unsigned_mono
    split_ifs at h <;> omega

end Lachesis.Router.Numeric
