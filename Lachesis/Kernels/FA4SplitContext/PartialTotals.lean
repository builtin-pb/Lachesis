import Kernels.FA4SplitContext.CombinePiece

/-! # The forward totals on the scale of the last reference

R is the actual scaled reference, in base two. D is the exact
denominator against R, A and O the corresponding absolute and signed
numerators. The last two fields are the running errors before the
reciprocal, log and FP32 output multiplication. -/

namespace Lachesis.FA4SplitContext.Partial
set_option maxRecDepth 4096
open FA4Causal (value)
open Lachesis.Float (f32)
local notation "v[" x "]" => value f32 x

structure Size (B κ M : ℝ) : Prop where
  blocks : 1 ≤ B
  limit : B ≤ 1024
  nonneg : 0 ≤ κ
  small : κ ≤ 1024
  floor : 1/2^104 ≤ M
  height : M ≤ 2^15

structure Totals (B κ M R D A O : ℝ) (d n : Nat) : Prop extends Size B κ M where
  denominator : (f32.ex false d).fin
  numerator : (f32.ex false n).fin
  ref : |R| ≤ κ
  mass_min : 0.99 ≤ D
  mass_max : D ≤ 2^28
  signed : |O| ≤ A
  absolute : A ≤ M*D
  mass : |v[d]-D| ≤ (25+14.5*B+100*κ)/2^24*D
  deviation : |v[n]-O| ≤ (65536+3300+45*B+102*κ)/2^24*A + 2.5*B/2^24*M*D

namespace Totals
variable {B κ M R D A O : ℝ} {d n : Nat} (h : Totals B κ M R D A O d n)
include h

theorem pos : 0 < D := by linarith only [h.mass_min]

theorem scale : 0 ≤ M*D := mul_nonneg (by linarith only [h.floor]) h.pos.le

theorem denominator_ratio : 0.99*D ≤ v[d] ∧ v[d] ≤ 1.01*D := by
  have block := mul_le_mul_of_nonneg_right h.limit h.pos.le
  have size := mul_le_mul_of_nonneg_right h.small h.pos.le
  constructor <;> linarith only [block,size,h.pos,(abs_le.mp h.mass).1,(abs_le.mp h.mass).2]

theorem range : 1/2 ≤ v[d] ∧ v[d] ≤ 2^29 := by
  obtain ⟨low,high⟩ := h.denominator_ratio
  constructor <;> linarith only [low,high,h.mass_min,h.mass_max]

theorem positive : 0 < v[d] := by linarith only [h.range.1]

theorem magnitude : |v[n]| ≤ 1.014*A + 2.5*B/2^24*M*D := by
  have a0 := (abs_nonneg _).trans h.signed
  have block := mul_le_mul_of_nonneg_right h.limit a0
  have size := mul_le_mul_of_nonneg_right h.small a0
  linarith only [abs_sub_abs_le_abs_sub v[n] O,h.deviation,h.signed,a0,block,size]

theorem output_ratio : |v[n]| ≤ 1.02*M*D := by
  linarith only [h.magnitude,h.absolute,mul_le_mul_of_nonneg_right h.limit h.scale,h.scale]

theorem bound : |v[n]| ≤ 2^45 := by
  have lim := mul_le_mul h.height h.mass_max h.pos.le (by positivity)
  linarith only [h.output_ratio,lim]

end Totals
end Lachesis.FA4SplitContext.Partial
