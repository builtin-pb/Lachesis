import Kernels.SparseAttention.LogPoly
import Kernels.SparseAttention.LogReduction

/-! # The logarithm of a nonempty row's denominator -/

namespace Lachesis.SparseAttention.LogWord
open Lachesis.Float (f32)

set_option maxRecDepth 4096

local notation "v[" x "]" => value f32 x

/-- The same rounded logarithm of two occurs in the last two FMAs. -/
theorem ln2_error : |v[ln2]| ≤ 1 ∧ |v[ln2] - Real.log 2| ≤ 0.000000003 := by
  have he : v[ln2] = 11629080 / 2^24 := by
    norm_num [value, Float.Ex.toRat, show f32.ex false ln2 = .num false 11629080 1 (-24) from rfl]
  have h := abs_le.mp Real.log_two_near_10
  rw [he]
  exact ⟨by norm_num, abs_le.mpr (by constructor <;> linarith only [h.1, h.2])⟩

/-- Adding back either the split exponent or the row's center. -/
theorem rescale {f b w : Nat} {x A B δ : ℝ}
    (ff : (f32.ex false f).fin = true) (sf : |v[f]| ≤ A)
    (fb : (f32.ex false b).fin = true) (sb : |v[b]| ≤ B) (size : A + B ≤ 2^120)
    (be : |v[b] - x| ≤ δ) (h : G .fma [f,ln2,b] w) :
    (f32.ex false w).fin = true ∧ |v[w] - (v[f] * Real.log 2 + x)| ≤
      max ((A+B) / 2^24) (1/2^150) + (A * 0.000000003 + δ) := by
  have hA := (abs_nonneg _).trans sf
  have hm : |v[f] * v[ln2] + v[b]| ≤ A+B := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    linarith only [mul_le_mul sf ln2_error.1 (abs_nonneg _) hA, sb]
  obtain ⟨fw, he⟩ := Float.f32_fma h ff rfl fb (hm.trans size)
  refine ⟨fw, (abs_sub_le _ (v[f] * v[ln2] + v[b]) _).trans ?_⟩
  rw [show v[f] * v[ln2] + v[b] - (v[f] * Real.log 2 + x) =
    v[f] * (v[ln2] - Real.log 2) + (v[b] - x) by ring]
  refine add_le_add (he.trans (max_le_max (div_le_div_of_nonneg_right hm (by norm_num)) le_rfl))
    ((abs_add_le _ _).trans (add_le_add ?_ be))
  rw [abs_mul]
  exact mul_le_mul sf ln2_error.2 (abs_nonneg _) hA

/-- The branch for a normal denominator. The raw width is used by the
unsigned comparison with the largest finite word. -/
theorem approx {u w : Nat} (h : LogWord u w) (hw : u < 2^32)
    (hf : (f32.ex false u).fin = true) (hl : 1/2 ≤ v[u]) (hu : v[u] ≤ 2^20) :
    (f32.ex false w).fin = true ∧ |v[w] - Real.log v[u]| ≤ 1/2^14 := by
  have nt : cmp ⟨true,false,false,false⟩ u 0x00800000 = false := by
    have ht : v[0x00800000] = 1/2^126 := by
      norm_num [value, Float.Ex.toRat, show f32.ex false 0x00800000 = .num false (2^23) 1 (-149) from rfl]
    have hgt : v[0x00800000] < v[u] := by linarith only [ht, hl]
    unfold value at hgt
    unfold cmp
    rw [Float.f32_cmp hf (y := 0x00800000) rfl, compare_gt_iff_gt.mpr hgt]
    rfl
  have nz : cmp ⟨false,true,false,false⟩ u 0 = false := by
    have hgt : v[0] < v[u] := by rw [show v[0] = 0 from Float.f32_zero]; linarith only [hl]
    unfold value at hgt
    unfold cmp
    rw [Float.f32_cmp hf (y := 0) rfl, compare_gt_iff_gt.mpr hgt]
    rfl
  obtain ⟨hu', fm, sm, reduce⟩ := reduction hw hf hl hu
  simp only [LogWord, nt, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨x, hx, h⟩ := h
  subst x
  simp only [nz, Bool.false_eq_true, ↓reduceIte, not_lt.mpr hu'] at h
  obtain ⟨y,p,a,b,c,f,hy,hp,hs,hm,ha,hc,hf',h⟩ := h
  obtain ⟨fb, sb, be⟩ := polynomial fm sm hy hp hs hm ha
  obtain ⟨ff, sf, he⟩ := reduce c f hc hf'
  rw [he]
  obtain ⟨fw, ew⟩ := rescale ff sf fb sb (by norm_num) be h
  exact ⟨fw, ew.trans (by norm_num)⟩

end Lachesis.SparseAttention.LogWord

#print axioms Lachesis.SparseAttention.LogWord.approx
