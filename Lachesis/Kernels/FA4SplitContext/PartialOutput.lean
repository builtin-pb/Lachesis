import Kernels.FA4SplitContext.PartialTotals
import Kernels.FA4Causal.CloseKit

/-! # The approximate reciprocal and one FP32 output word

Keep the product of this word with the denominator, avoiding a
separate charge for dividing by the approximate denominator. -/

namespace Lachesis.FA4SplitContext.Partial.Totals
set_option maxRecDepth 4096
open FA4Causal (value G)
open Lachesis.Float (f32)
local notation "v[" x "]" => value f32 x
variable {B κ M R D A O : ℝ} {d n r x : Nat} (h : Totals B κ M R D A O d n)
include h

theorem reciprocal (op : Float.Holds .rcp true [d] r) :
    (f32.ex false r).fin ∧ 0 < v[r] ∧ v[r] ≤ 3 ∧
    |v[r]*v[d]-1| ≤ 3.1/2^24 := by
  obtain ⟨fin,pos,err⟩ := op.rcp_error h.denominator h.range.1 h.range.2
  change |v[r]-v[d]⁻¹| ≤ 3.1/2^24*v[d]⁻¹ at err
  have high := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1/2) h.range.1
  rw [one_div v[d]] at high
  refine ⟨fin,pos,by linarith only [high,(abs_le.mp err).2],?_⟩
  have move := mul_le_mul_of_nonneg_right err (abs_nonneg v[d])
  rw [←abs_mul,sub_mul,abs_of_pos h.positive,mul_assoc,inv_mul_cancel₀ h.positive.ne',mul_one] at move
  exact move

theorem quotient (op : Float.Holds .rcp true [d] r) (mul : G .mul [n,r] x) :
    (f32.ex false x).fin ∧ |v[x]*v[d]-v[n]| ≤ 5/2^24*|v[n]| + 0.001/2^24*M*D := by
  obtain ⟨fin,pos,hi,err⟩ := h.reciprocal op
  have bd : |v[n]*v[r]| ≤ 2^120 := by
    rw [abs_mul,abs_of_pos pos]
    exact (mul_le_mul h.bound hi pos.le (by positivity)).trans (by norm_num)
  obtain ⟨fx,rounded,_⟩ := Float.f32_mul mul h.numerator fin bd
  change |v[x]-v[n]*v[r]| ≤ max (|v[n]*v[r]|/2^24) (1/2^150) at rounded
  have step := mul_le_mul_of_nonneg_right
    (rounded.trans (max_le_add_of_nonneg (by positivity) (by positivity))) (abs_nonneg v[d])
  rw [←abs_mul,sub_mul,abs_of_pos h.positive,abs_mul v[n],abs_of_pos pos] at step
  have tail := mul_le_mul_of_nonneg_left err (abs_nonneg v[n])
  rw [←abs_mul,mul_sub,mul_one,←mul_assoc] at tail
  have hi' := mul_le_mul_of_nonneg_left (abs_le.mp err).2 (abs_nonneg v[n])
  have floor := mul_le_mul_of_nonneg_right h.floor h.pos.le
  refine ⟨fx,(abs_sub_le _ (v[n]*v[r]*v[d]) _).trans ?_⟩
  linarith only [step,tail,hi',floor,h.denominator_ratio.2,h.pos,abs_nonneg v[n]]

theorem out_bound (dev : |v[x]*v[d]-v[n]| ≤ 5/2^24*|v[n]| + 0.001/2^24*M*D) :
    |v[x]| ≤ 2*M := by
  have size := abs_sub_abs_le_abs_sub (v[x]*v[d]) v[n]
  rw [abs_mul,abs_of_pos h.positive] at size
  apply le_of_mul_le_mul_right _ h.pos
  have lo := mul_le_mul_of_nonneg_left h.denominator_ratio.1 (abs_nonneg v[x])
  linarith only [size,dev,h.output_ratio,h.scale,lo]

end Lachesis.FA4SplitContext.Partial.Totals
