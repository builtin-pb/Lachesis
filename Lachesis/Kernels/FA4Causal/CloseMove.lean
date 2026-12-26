import Kernels.FA4Causal.Reckon
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # The error of a weight as the maximum moves on

Each move is by 7.9 at least. Its two roundings and the power of two cost together at most three units of roundoff per unit of distance, in the natural logarithm; so the bounds of several moves multiply to one, by the whole distance. A move at least halves the errors made before.
-/

namespace Lachesis.FA4Causal.Near
open _root_.Real (exp log)

variable {D ρ d a x p s κ : ℝ}

/-- One choice of reference and its rescale factor. -/
def Move (d a : ℝ) : Prop :=
  d = 0 ∧ a = 1 ∨ 7.9 ≤ d ∧ ∃ x : ℝ, |x + d| ≤ 3/2^24 * d ∧
    0 ≤ a ∧ |a - (2:ℝ)^x| ≤ 6/2^24 * (2:ℝ)^x + 1/2^125

/-- Product of the rescale factors in the remaining blocks, measured
against the total change in the scaled reference. -/
structure Transport (D ρ : ℝ) : Prop where
  dist : 0 ≤ D
  nonneg : 0 ≤ ρ
  le : ρ ≤ 1
  lower : exp ((-log 2 - 3/2^24) * D) - 1/2^124 ≤ ρ
  upper : ρ ≤ exp ((-log 2 + 3/2^24) * D) + 1/2^124

private theorem log_bounds : 0.693 ≤ log 2 ∧ log 2 ≤ 0.694 := by
  have h := abs_le.mp Real.log_two_near_10
  constructor <;> linarith

/-- An exponent perturbation paid for by a linear loss in the coefficient. -/
private theorem exp_compare {a b x y z : ℝ} (ha : 0 ≤ a)
    (hb : b ≤ a * (1-z)) (h : y-z ≤ x) : b * exp y ≤ a * exp x := by
  calc
    _ ≤ a * (1-z) * exp y := mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le
    _ = a * ((1-z) * exp y) := mul_assoc ..
    _ ≤ a * (exp (-z) * exp y) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-z)]) (Real.exp_pos _).le) ha
    _ ≤ _ := by
      rw [← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) ha

private theorem decay {n : ℕ} (hd : (n:ℝ) ≤ 0.999 * d) :
    exp ((-log 2 + 3/2^24) * d) ≤ 1 / 2^n := by
  have hz : 0 ≤ d := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have h : (-log 2 + 3/2^24) * d ≤ log 2 * (-(n:ℝ)) := by
    linarith [mul_le_mul_of_nonneg_right log_bounds.1 hz,
      mul_le_mul_of_nonneg_left hd (by linarith [log_bounds.1] : 0 ≤ log 2)]
  refine (Real.exp_le_exp.mpr h).trans_eq ?_
  rw [← Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2),Real.rpow_neg (by norm_num),
    Real.rpow_natCast,one_div]

private theorem rescale (hd : 7.9 ≤ d) (hx : |x + d| ≤ 3/2^24 * d)
    (ha : |a - (2:ℝ)^x| ≤ 6/2^24 * (2:ℝ)^x + 1/2^125) :
    exp ((-log 2 - 3/2^24) * d) - 1/2^125 ≤ a ∧
    a ≤ exp ((-log 2 + 3/2^24) * d) + 1/2^125 ∧ a ≤ 1/2 := by
  rw [Real.rpow_def_of_pos (by norm_num),abs_le] at ha
  have hx' := mul_le_mul_of_nonneg_left (abs_le.mp hx).1
    (by linarith [log_bounds.1] : 0 ≤ log 2)
  have hx'' := mul_le_mul_of_nonneg_left (abs_le.mp hx).2
    (by linarith [log_bounds.1] : 0 ≤ log 2)
  have ht := mul_le_mul_of_nonneg_right log_bounds.2 (by linarith : 0 ≤ d)
  have hl : 1 * exp ((-log 2 - 3/2^24) * d) ≤ (1 - 6/2^24) * exp (log 2 * x) :=
    exp_compare (z := -7/2^24) (by norm_num) (by norm_num) (by linarith)
  have hu : (1 + 6/2^24) * exp (log 2 * x) ≤ 1 * exp ((-log 2 + 3/2^24) * d) :=
    exp_compare (z := -7/2^24) (by norm_num) (by norm_num) (by linarith)
  have hm := decay (n := 2) (d := d) (by push_cast; linarith)
  exact ⟨by linarith,by linarith,by linarith⟩

theorem Move.nonneg (g : Move d a) : 0 ≤ a := by
  rcases g with ⟨_,rfl⟩ | ⟨_,_,_,h,_⟩
  · exact zero_le_one
  · exact h

theorem Move.le (g : Move d a) : a ≤ 1 := by
  rcases g with ⟨_,rfl⟩ | ⟨hd,_,hx,_,ha⟩
  · exact le_rfl
  · linarith [(rescale hd hx ha).2.2]

theorem Transport.one : Transport 0 1 := by
  constructor <;> norm_num

theorem Transport.prepend (h : Transport D ρ) (g : Move d a) : Transport (d+D) (ρ*a) := by
  have hle := mul_le_of_le_one_right h.nonneg g.le
  have hn := g.nonneg
  rcases g with ⟨rfl,rfl⟩ | ⟨hd,x,hx,_,ha⟩
  · simpa using h
  obtain ⟨hl,hu,hh⟩ := rescale hd hx ha
  refine ⟨by linarith [h.dist],mul_nonneg h.nonneg hn,hle.trans h.le,?_,?_⟩
  · have hm : exp ((-log 2 - 3/2^24) * D) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith [log_bounds.1]) h.dist)
    rw [mul_add,Real.exp_add]
    linarith only [mul_le_mul_of_nonneg_right h.lower hn,
      mul_le_mul_of_nonneg_right hl (Real.exp_pos ((-log 2 - 3/2^24) * D)).le,hm,hh]
  · have hm : exp ((-log 2 + 3/2^24) * D) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith [log_bounds.1]) h.dist)
    rw [mul_add,Real.exp_add]
    linarith only [mul_le_mul_of_nonneg_right h.upper hn,
      mul_le_mul_of_nonneg_right hu (Real.exp_pos ((-log 2 + 3/2^24) * D)).le,hm,hh]

private theorem exp_le (hx : x ≤ 8.001) : (2:ℝ)^x ≤ 256.5 := by
  have h : 1 * exp (log 2 * x) ≤ (256.5/256) * exp (log 2 * 8) := by
    apply exp_compare (z := 0.001) (by norm_num) (by norm_num)
    linarith [mul_le_mul_of_nonneg_left hx (by linarith [log_bounds.1] : 0 ≤ log 2),log_bounds.2]
  rw [← Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2),
    ← Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)] at h
  norm_num at h ⊢
  exact h

theorem p_le (hx : x ≤ 8.001)
    (hp : |p - (2:ℝ)^x| ≤ 6/2^24 * (2:ℝ)^x + 1/2^125) : p ≤ 257 := by
  linarith [(abs_le.mp hp).2,exp_le hx]

/-- At distance 64 both exact and computed contributions fit in
the absolute error allowance, even at the largest local exponent. -/
private theorem distant (h : Transport D ρ) (hd : 64 ≤ D) (hu : κ ≤ 2^10)
    (hx : x ≤ 8.001) (hs : |x - s| ≤ (83*κ+1)/2^24)
    (hp : |p - (2:ℝ)^x| ≤ 6/2^24 * (2:ℝ)^x + 1/2^125) :
    |ρ*p - (2:ℝ)^(s-D)| ≤ 1/2^50 := by
  have hρ := decay (n := 63) (d := D) (by push_cast; linarith)
  have ht : (2:ℝ)^(s-D) ≤ 1/2^54 := by
    apply (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (show s-D ≤ -54 by linarith [(abs_le.mp hs).1])).trans
    norm_num
  have hu' := mul_le_mul_of_nonneg_left (p_le hx hp) h.nonneg
  have hl : -1/2^125 ≤ p := by
    linarith [(abs_le.mp hp).1,show (0:ℝ) ≤ 2^x by positivity]
  rw [abs_le]
  exact ⟨by linarith [mul_le_mul_of_nonneg_left hl h.nonneg,h.le],
    by linarith [h.upper,show (0:ℝ) ≤ 2^(s-D) by positivity]⟩

/-- Relative comparison in the range where the distance matters.
The exponent budget is (58 κ + 193) units of roundoff. It charges the
score and exponent formation as well as every subsequent rescaling. -/
private theorem nearby (hd : D ≤ 64)
    (hk : 0 ≤ κ) (hu : κ ≤ 2^10) (hs : |x - s| ≤ (83*κ+1)/2^24) :
    let ε := 0.000106 + 0.0000035 * κ
    (1-ε) * (2:ℝ)^(s-D) ≤
      (1-6/2^24) * (exp ((-log 2 - 3/2^24) * D) * (2:ℝ)^x) ∧
    (1+6/2^24) * (exp ((-log 2 + 3/2^24) * D) * (2:ℝ)^x) ≤
      (1+ε) * (2:ℝ)^(s-D) := by
  intro ε
  let z := (58*κ+193)/2^24
  have he : 0 ≤ ε := by unfold ε; positivity
  have hz : z ≤ 0.004 := by unfold z; linarith
  have hz' := mul_le_mul_of_nonneg_left hz he
  have h₀ : 0 ≤ log 2 := by linarith [log_bounds.1]
  have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp hs).1 h₀
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp hs).2 h₀
  have h₃ := mul_le_mul_of_nonneg_right log_bounds.2 (show 0 ≤ (83*κ+1)/2^24 by positivity)
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2),
    Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2),← Real.exp_add,← Real.exp_add]
  constructor
  · apply exp_compare (z := z) (by norm_num)
    · unfold ε z; linarith
    · unfold z; linarith only [hd,h₁,h₃,hk]
  · apply exp_compare (z := z) (by linarith)
    · unfold ε z at hz' ⊢; linarith
    · unfold z; linarith only [hd,h₂,h₃,hk]

theorem Transport.weight (h : Transport D ρ) (hk : 0 ≤ κ) (hu : κ ≤ 2^10)
    (hx : x ≤ 8.001) (hs : |x - s| ≤ (83*κ+1)/2^24)
    (hp : |p - (2:ℝ)^x| ≤ 6/2^24 * (2:ℝ)^x + 1/2^125) :
    |ρ*p - (2:ℝ)^(s-D)| ≤ (0.000106 + 0.0000035 * κ) * (2:ℝ)^(s-D) + 1/2^50 := by
  rcases le_total 64 D with hd | hd
  · exact (distant h hd hu hx hs hp).trans (le_add_of_nonneg_left (by positivity))
  obtain ⟨hl,hh⟩ := nearby hd hk hu hs
  have ht : (0:ℝ) ≤ 2^x := by positivity
  rw [abs_le]
  constructor
  · linarith only [hl,mul_le_mul_of_nonneg_right h.lower ht,
      mul_le_mul_of_nonneg_left (abs_le.mp hp).1 h.nonneg,h.le,exp_le hx]
  · linarith only [hh,mul_le_mul_of_nonneg_right h.upper ht,
      mul_le_mul_of_nonneg_left (abs_le.mp hp).2 h.nonneg,h.le,exp_le hx]
end Lachesis.FA4Causal.Near
