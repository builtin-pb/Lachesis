import Kernels.SparseAttention.Log

/-! # Log-sum-exp on a nonempty sparse row

Compare the denominator to the exact mass translated by the final center.
The translation cancels when the last FMA adds the center back. -/

namespace Lachesis.SparseAttention.LogWord
open Lachesis.Float (f32)

local notation "v[" x "]" => value f32 x

private theorem log_gap {u Z δ : ℝ} (hu : 0 < u) (hz : 0 < Z) (hd : 0 ≤ δ) (hh : δ ≤ 0.026)
    (h : |u-Z| ≤ δ*Z) : |Real.log u - Real.log Z| ≤ 1.03*δ := by
  have step (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (hs : x-y ≤ δ*Z) (hr : Z ≤ 1.03*y) :
      Real.log x - Real.log y ≤ 1.03*δ := by
    rw [← Real.log_div hx.ne' hy.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hx hy)).trans ?_
    rw [sub_le_iff_le_add, div_le_iff₀ hy]
    linarith only [hs, mul_le_mul_of_nonneg_left hr hd]
  obtain ⟨h₁, h₂⟩ := abs_sub_le_iff.mp h
  have hr : Z ≤ 1.03*u := by
    linarith only [hz, h₂, mul_le_mul_of_nonneg_right hh hz.le]
  exact abs_sub_le_iff.mpr ⟨step u Z hu hz h₁ (by linarith only [hz]), step Z u hz hu h₂ hr⟩

private theorem log_size {u : ℝ} (hl : 1/2 ≤ u) (hh : u ≤ 2^20) : |Real.log u| ≤ 20 := by
  have h₂ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have hlo := Real.log_le_log (by norm_num : (0:ℝ) < 1/2) hl
  have hhi := Real.log_le_log (by linarith only [hl] : 0 < u) hh
  rw [one_div, Real.log_inv] at hlo
  rw [Real.log_pow] at hhi
  norm_num at hhi
  exact abs_le.mpr (by constructor <;> linarith only [hlo, hhi, h₂])

/-- A relative error in the translated mass gives an absolute error in
log-sum-exp. In this range the result cannot take the sentinel branch. -/
theorem finish {u c l z y : Nat} {M T : ℝ} (h : LogWord u l) (hfma : G .fma [c,ln2,l] z)
    (hy : y = if z = negInf then posInf else z) (hw : u < 2^32)
    (hf : (f32.ex false u).fin = true) (hl : 1/2 ≤ v[u]) (hu : v[u] ≤ 2^20)
    (fc : (f32.ex false c).fin = true) (hc : |v[c]| ≤ 1026)
    (hM : 0 < M) (ht : 0 ≤ T) (hT : T ≤ 1024)
    (he : let Z := M * Real.exp (-(v[c] * Real.log 2))
          |v[u] - Z| ≤ (T/40000 + 1/8192)*Z) :
    (f32.ex false y).fin = true ∧ |v[y] - Real.log M| ≤ 1/2^11 + T/2^15 := by
  let Z := M * Real.exp (-(v[c] * Real.log 2))
  have hZ : 0 < Z := mul_pos hM (Real.exp_pos _)
  have eq : Real.log M = v[c] * Real.log 2 + Real.log Z := by
    unfold Z
    rw [Real.log_mul hM.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  have gap := log_gap (u := v[u]) (δ := T/40000 + 1/8192)
    (by linarith only [hl]) hZ (by positivity) (by linarith only [hT]) he
  obtain ⟨fl, el⟩ := h.approx hw hf hl hu
  have sl : |v[l]| ≤ 21 := by
    linarith only [el, log_size hl hu, abs_sub_abs_le_abs_sub v[l] (Real.log v[u])]
  have err := (abs_sub_le v[l] (Real.log v[u]) (Real.log Z)).trans (add_le_add el gap)
  obtain ⟨fz, ez⟩ := rescale fc hc fl sl (by norm_num) err hfma
  have hn : z ≠ negInf := by intro hz; subst z; contradiction
  rw [hy, ite_eq_right hn, eq]
  refine ⟨fz, ez.trans ?_⟩
  rw [max_eq_left (by norm_num : (1:ℝ)/2^150 ≤ (1026+21)/2^24)]
  linarith only [ht]

end Lachesis.SparseAttention.LogWord

#print axioms Lachesis.SparseAttention.LogWord.finish
