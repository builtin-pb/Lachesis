import Kernels.FA4Backward.Stable
import Kernels.FA4Causal.CloseKit

/-! # The rounded factors in the three gradients

V uses P converted to bf16. Q and K multiply the original float32 P by
the rounded difference of the two dot products and convert that product.
In both paths a masked zero remains exactly zero. -/

namespace Lachesis.Backward.Factor
open FA4Causal (value Half G)
open Lachesis.Float (f32 bf16)
open Numerics (Operand)

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

local notation "v[" x "]" => value f32 x
local notation "b[" x "]" => value bf16 x

private theorem narrow {x h : Nat} (hx : (f32.ex false x).fin) (hs : |v[x]| ≤ 43000)
    (hh : Half x h) :
    Operand bf16 h ∧ (v[x] = 0 → b[h] = 0) ∧
    |b[h] - v[x]| ≤ |v[x]| / 2^8 + 1 / 2^134 := by
  obtain ⟨hf, he⟩ := Stable.half_error hh hx (hs.trans (by norm_num))
  refine ⟨⟨hf, ?_⟩, ?_, he⟩
  · change |b[h]| ≤ 2^16
    linarith only [abs_sub_abs_le_abs_sub b[h] v[x], he, hs]
  · intro hz
    rw [hz, sub_zero, abs_zero] at he
    refine (Float.Fmt.gap hf).resolve_right (not_le.mpr (he.trans_lt ?_))
    change (0 : ℝ) / 2^8 + 1 / 2^134 < 2^(-133 : ℤ)
    norm_num

/-- The V path requires no saved output or value vector. -/
theorem prob {pw h : Nat} (fp : (f32.ex false pw).fin) (bp : |v[pw]| ≤ 21/10)
    (hh : Half pw h) :
    Operand bf16 h ∧ (v[pw] = 0 → b[h] = 0) ∧
    ∀ p ε : ℝ, 0 ≤ p → |v[pw] - p| ≤ ε → |b[h] - p| ≤ (1+v)*ε + v*p + f := by
  obtain ⟨hf, hz, he⟩ := narrow fp (bp.trans (by norm_num)) hh
  refine ⟨hf, hz, ?_⟩
  intro p ε hp hε
  have h₁ := abs_sub_abs_le_abs_sub v[pw] p
  rw [abs_of_nonneg hp] at h₁
  unfold v f
  linarith only [h₁, he, hε, abs_sub_le b[h] v[pw] p]

/-- First replace the probability and the difference in the exact product.
Then propagate the subtraction error through multiplication by the actual
probability word. The remaining two roundings are scalar. -/
private theorem propagate {x a s d z p ε r B : ℝ}
    (hx : |x| ≤ 21/10) (hs : |s - a| ≤ |a| / 2^24 + 1 / 2^150)
    (hd : |d - x*s| ≤ |x*s| / 2^24 + 1 / 2^150)
    (hz : |z - d| ≤ |d| / 2^8 + 1 / 2^134)
    (hp : 0 ≤ p) (hε : |x - p| ≤ ε) (hB : |a - r| ≤ B) :
    let F := (1+v)*(1+u)^2
    |z - p*r| ≤ F*(ε*|r| + (p+ε)*B) + (F-1)*p*|r| + 8*f := by
  have bx : |x| ≤ p + ε := by
    have h := abs_sub_abs_le_abs_sub x p
    rw [abs_of_nonneg hp] at h
    linarith only [h, hε]
  have e : |x*a - p*r| ≤ ε*|r| + (p+ε)*B := by
    rw [show x*a - p*r = (x-p)*r + x*(a-r) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right hε (abs_nonneg _))
      (mul_le_mul bx hB (abs_nonneg _) ((abs_nonneg x).trans bx))
  have b := abs_sub_abs_le_abs_sub (x*a) (p*r)
  rw [abs_mul p r, abs_of_nonneg hp] at b
  have e' : |x*s - x*a| ≤ |x*a| / 2^24 + (21/10) / 2^150 := by
    rw [← mul_sub, abs_mul, abs_mul]
    linarith only [mul_le_mul_of_nonneg_left hs (abs_nonneg x), hx]
  dsimp only
  unfold v u f
  linarith only [e, e', b, hd, hz, abs_sub_abs_le_abs_sub (x*s) (x*a),
    abs_sub_abs_le_abs_sub d (x*s), abs_sub_le z d (p*r), abs_sub_le d (x*s) (p*r),
    abs_sub_le (x*s) (x*a) (p*r)]

/-- The Q and K paths share this H word. The product uses the float32
probability. The saved forward output error enters only through B. -/
theorem ds {pw gv dot s d h : Nat}
    (fp : (f32.ex false pw).fin) (bp : |v[pw]| ≤ 21/10)
    (fg : (f32.ex false gv).fin) (bg : |v[gv]| ≤ 8192)
    (ft : (f32.ex false dot).fin) (bt : |v[dot]| ≤ 8193)
    (hs : G .sub [gv,dot] s) (hd : G .mul [pw,s] d) (hh : Half d h) :
    Operand bf16 h ∧ (v[pw] = 0 → b[h] = 0) ∧
    ∀ p ε r B : ℝ, 0 ≤ p → |v[pw] - p| ≤ ε → |v[gv] - v[dot] - r| ≤ B →
      let F := (1+v)*(1+u)^2
      |b[h] - p*r| ≤ F*(ε*|r| + (p+ε)*B) + (F-1)*p*|r| + 8*f := by
  have ba : |v[gv] - v[dot]| ≤ 16385 :=
    (abs_sub _ _).trans ((add_le_add bg bt).trans (by norm_num))
  obtain ⟨fs, es⟩ := Float.f32_sub hs fg ft (ba.trans (by norm_num))
  have es' : |v[s] - (v[gv] - v[dot])| ≤ |v[gv] - v[dot]| / 2^24 + 1 / 2^150 :=
    es.trans (max_le_add_of_nonneg (by positivity) (by positivity))
  have bs : |v[s]| ≤ 20000 := by
    linarith only [abs_sub_abs_le_abs_sub v[s] (v[gv] - v[dot]), es', ba]
  have bm : |v[pw] * v[s]| ≤ 42000 := by
    rw [abs_mul]
    exact (mul_le_mul bp bs (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨fd, ed⟩ := Stable.mul_error hd fp fs (bm.trans (by norm_num))
  have bd : |v[d]| ≤ 43000 := by
    linarith only [abs_sub_abs_le_abs_sub v[d] (v[pw] * v[s]), ed, bm]
  obtain ⟨fh, zh, eh⟩ := narrow fd bd hh
  refine ⟨fh, ?_, fun _ _ _ _ hp hε hB => propagate bp es' ed eh hp hε hB⟩
  intro hz
  apply zh
  rw [hz, zero_mul, sub_zero, abs_zero] at ed
  refine (Float.Fmt.gap fd).resolve_right (not_le.mpr (ed.trans_lt ?_))
  change (0 : ℝ) / 2^24 + 1 / 2^150 < 2^(-149 : ℤ)
  norm_num

end Lachesis.Backward.Factor

#print axioms Lachesis.Backward.Factor.prob
#print axioms Lachesis.Backward.Factor.ds
