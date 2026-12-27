import Kernels.SparseAttention.Spec
import Proofs.Kit.Value.Round.Compare
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # The polynomial in the sparse prefill logarithm

Compare the Horner steps directly to those of the degree ten Taylor polynomial.
Moving one step towards the constant term attenuates the previous error by at
least a factor of 1 / 0.334. This lets the leading coefficients differ noticeably
from the Taylor coefficients. -/

namespace Lachesis.SparseAttention.LogWord
open Lachesis.Float (f32)

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

local notation "v[" x "]" => value f32 x

private structure Near (w : Nat) (t δ : ℝ) : Prop where
  fin : (f32.ex false w).fin = true
  small : |v[w]| ≤ 1
  err : |v[w] - t| ≤ δ

private theorem literal {w : Nat} (r d : ℚ)
    (h : (f32.ex false w).fin = true ∧ |(f32.ex false w).toRat| ≤ 1/2 ∧
      |(f32.ex false w).toRat - r| ≤ d) :
    Near w r d ∧ |v[w]| ≤ 1/2 := by
  have h₁ : |v[w]| ≤ 1/2 := by
    unfold value
    rw [← show ((1/2 : ℚ) : ℝ) = 1/2 by norm_num, ← Rat.cast_abs]
    exact Rat.cast_le.mpr h.2.1
  refine ⟨⟨h.1, h₁.trans (by norm_num), ?_⟩, h₁⟩
  unfold value
  exact_mod_cast h.2.2

variable {p y c w : Nat} {t z r δ ε η : ℝ}

private theorem argument (hy : Near y z 0.0000001) (hz : |z| ≤ 0.334) : |v[y]| ≤ 0.335 := by
  linarith only [hy.err, hz, abs_sub_abs_le_abs_sub v[y] z]

private theorem propagate (hp : Near p t δ) (hy : Near y z 0.0000001) (hz : |z| ≤ 0.334)
    (hc : Near c r ε) (hc' : |v[c]| ≤ 1/2) (fw : (f32.ex false w).fin = true)
    (err : |v[w] - (v[p] * v[y] + v[c])| ≤ max (|v[p] * v[y] + v[c]| / 2^24) (1/2^150))
    (budget : 0.334 * δ + ε + 0.0000002 ≤ η) :
    Near w (t * z + r) η := by
  have hm : |v[p] * v[y] + v[c]| ≤ 0.835 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    linarith only [hc', mul_le_mul hp.small (argument hy hz) (abs_nonneg _) (by norm_num)]
  have he : |v[w] - (v[p] * v[y] + v[c])| ≤ 0.0000001 :=
    err.trans (max_le (by linarith only [hm]) (by norm_num))
  refine ⟨fw, by linarith only [hm, he, abs_sub_abs_le_abs_sub v[w] (v[p] * v[y] + v[c])], ?_⟩
  refine (abs_sub_le _ (v[p] * v[y] + v[c]) _).trans ?_
  rw [show v[p] * v[y] + v[c] - (t*z+r) =
      v[p] * (v[y] - z) + (v[p] - t) * z + (v[c] - r) by ring]
  refine (add_le_add he ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) hc.err))).trans ?_
  rw [abs_mul, abs_mul]
  have h₁ := mul_le_mul hp.small hy.err (abs_nonneg _) (by norm_num)
  have h₂ := mul_le_mul hz hp.err (abs_nonneg _) (by norm_num)
  linarith only [h₁, h₂, budget, mul_comm |v[p] - t| |z|]

private theorem fused (hp : Near p t δ) (hy : Near y z 0.0000001) (hz : |z| ≤ 0.334)
    (hc : Near c r ε ∧ |v[c]| ≤ 1/2) (h : G .fma [p,y,c] w)
    (budget : 0.334 * δ + ε + 0.0000002 ≤ η) :
    Near w (t * z + r) η := by
  have h₁ : |v[p] * v[y] + v[c]| ≤ 2^120 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    linarith only [hc.2, mul_le_mul hp.small hy.small (abs_nonneg _) (by norm_num)]
  obtain ⟨hf, he⟩ := Float.f32_fma h hp.fin hy.fin hc.1.fin h₁
  exact propagate hp hy hz hc.1 hc.2 hf he budget

private theorem coefficient (hp : Near p t δ) (hy : Near y z 0.0000001) (hz : |z| ≤ 0.334)
    (h : G .fma [p,y,c] w) (a d : ℚ)
    (hc : (f32.ex false c).fin = true ∧ |(f32.ex false c).toRat| ≤ 1/2 ∧
      |(f32.ex false c).toRat - a| ≤ d)
    (e : ℝ) (budget : 0.334 * δ + d + 0.0000002 ≤ e) :
    Near w (t * z + a) e :=
  fused hp hy hz (literal a d hc) h budget

private theorem taylor (hz : |z| ≤ 0.334) :
    |-(∑ i ∈ Finset.range 10, (-z)^(i+1)/((i:ℝ)+1)) - Real.log (1+z)| ≤ 0.000009 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -z) (by rw [abs_neg]; linarith only [hz]) 10
  rw [abs_neg, sub_neg_eq_add] at h
  rw [show ∀ x y : ℝ, -x - y = -(x + y) by intros; ring, abs_neg]
  refine h.trans ((div_le_iff₀ (by linarith only [hz])).mpr ?_)
  have hp := pow_le_pow_left₀ (abs_nonneg _) hz 11
  linarith only [hp, hz]

/-- The input is the normalized mantissa. This includes the rounding of its
subtraction by one and the separate multiplication before the final FMA. -/
theorem polynomial {m y a b : Nat} {p : Nat → Nat}
    (hm : (f32.ex false m).fin = true) (h₀ : |v[m] - 1| ≤ 0.334)
    (ha : G .add [m,0xbf800000] y) (hp : p 0 = 0xbe055027)
    (hs : ∀ i < 8, G .fma [p i,y,[0x3e1039f6,0xbdf8cdcc,0x3e0f2955,0xbe2ad8b9,
      0x3e4ced0b,0xbe7fff22,0x3eaaaa78,0xbf000000].getD i 0] (p (i+1)))
    (hmul : G .mul [y,p 8] a) (hfma : G .fma [a,y,y] b) :
    (f32.ex false b).fin = true ∧ |v[b]| ≤ 1 ∧ |v[b] - Real.log v[m]| ≤ 0.00002 := by
  let z := v[m] - 1
  have neg : v[0xbf800000] = -1 := by
    norm_num [value, Float.Ex.toRat, show f32.ex false 0xbf800000 = .num true (2^23) 1 (-23) from rfl]
  have hy : Near y z 0.0000001 := by
    have sm : |v[m] + v[0xbf800000]| ≤ 2^120 := by
      rw [neg, ← sub_eq_add_neg]; linarith only [h₀]
    obtain ⟨fy, ey, _⟩ := Float.f32_add ha hm rfl sm
    change |v[y] - (v[m] + v[0xbf800000])| ≤ max (|v[m] + v[0xbf800000]| / 2^24) (1 / 2^150) at ey
    rw [neg, ← sub_eq_add_neg] at ey
    have yerr : |v[y] - z| ≤ 0.0000001 := ey.trans (max_le (by linarith only [h₀]) (by norm_num))
    exact ⟨fy, by unfold z at yerr; linarith only [abs_sub_abs_le_abs_sub v[y] (v[m] - 1), yerr, h₀], yerr⟩
  have hinit := (literal (w := 0xbe055027) (-1 / 10) 0.031 (by decide +kernel)).1
  rw [← hp] at hinit
  have h₁ := coefficient hinit hy h₀ (hs 0 (by decide)) (1/9) 0.03 (by decide +kernel) 0.041 (by norm_num)
  have h₂ := coefficient h₁ hy h₀ (hs 1 (by decide)) (-1/8) 0.004 (by decide +kernel) 0.018 (by norm_num)
  have h₃ := coefficient h₂ hy h₀ (hs 2 (by decide)) (1/7) 0.004 (by decide +kernel) 0.011 (by norm_num)
  have h₄ := coefficient h₃ hy h₀ (hs 3 (by decide)) (-1/6) 0.0002 (by decide +kernel) 0.004 (by norm_num)
  have h₅ := coefficient h₄ hy h₀ (hs 4 (by decide)) (1/5) 0.0002 (by decide +kernel) 0.0016 (by norm_num)
  have h₆ := coefficient h₅ hy h₀ (hs 5 (by decide)) (-1/4) 0.000004 (by decide +kernel) 0.0006 (by norm_num)
  have h₇ := coefficient h₆ hy h₀ (hs 6 (by decide)) (1/3) 0.000002 (by decide +kernel) 0.00022 (by norm_num)
  have h₈ := coefficient h₇ hy h₀ (hs 7 (by decide)) (-1/2) 0 (by decide +kernel) 0.00008 (by norm_num)
  have hprod : |v[y] * v[p 8]| ≤ 2^120 := by
    rw [abs_mul]
    exact (mul_le_mul hy.small h₈.small (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨fa, ea, _⟩ := Float.f32_mul hmul hy.fin h₈.fin hprod
  change |v[a] - (v[y] * v[p 8])| ≤ max (|v[y] * v[p 8]| / 2^24) (1 / 2^150) at ea
  rw [mul_comm v[y] v[p 8]] at ea
  have hzero := literal (w := 0) 0 0 (by decide +kernel)
  have h₉ := propagate (η := 0.000028) h₈ hy h₀ hzero.1 hzero.2 fa
    (by simpa only [show v[0] = 0 from Float.f32_zero, add_zero] using ea) (by norm_num)
  have h₁₀ := fused (η := 0.00001) h₉ hy h₀ ⟨hy, (argument hy h₀).trans (by norm_num)⟩ hfma (by norm_num)
  have ht : |v[b] - -(∑ i ∈ Finset.range 10, (-z)^(i+1)/((i:ℝ)+1))| ≤ 0.00001 := by
    convert h₁₀.err using 3
    norm_num [Finset.sum_range_succ]
    ring
  have he := taylor h₀
  rw [show 1 + (v[m] - 1) = v[m] by ring] at he
  refine ⟨h₁₀.fin, h₁₀.small, (abs_sub_le _ _ _).trans ((add_le_add ht he).trans ?_)⟩
  norm_num

end Lachesis.SparseAttention.LogWord
