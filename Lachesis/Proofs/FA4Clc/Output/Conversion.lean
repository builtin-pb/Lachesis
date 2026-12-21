import Proofs.FA4.Output.Conversion
import Proofs.SealKV.Bfloat

/-!
# The two bf16 conversions

Project the actual packed instruction. A bf16 has seven fraction
bits, so nearest rounding costs 2⁻⁸ relatively or 2⁻¹³⁴ absolutely.
The latter is smaller than the distance to any nonzero bf16 value.
-/

namespace Lachesis.FA4Clc

open Lachesis.Float (bf16 f32)
open FA4.Out (Converted Precision val)

set_option maxRecDepth 2048

theorem bfloat_converted : Converted bf16 .bfloat := by
  intro hi lo z i hc hi' x w hf hb
  obtain ⟨u,hu,hfin,he⟩ := SealKV.bfloat_round hf (hb.trans (by norm_num))
  have hu' : w = u := by
    rcases (by omega : i = 0 ∨ i = 1) with rfl|rfl
    · exact (SealKV.packed_round 0 hc hu).2
    · exact (SealKV.packed_round 1 hc hu).2
  rw [hu']
  change |val bf16 u-val f32 x| ≤ max (|val f32 x|/2^8) (1/2^134) at he
  have gap : val bf16 u = 0 ∨ (2:ℝ)^(-133:ℤ) ≤ |val bf16 u| := Float.Fmt.gap hfin
  refine ⟨hfin,?_,?_,?_⟩
  · rw [show Precision.bfloat.unit = 1/2^8 from rfl,one_div,inv_mul_eq_div]
    exact he
  · intro hn
    by_contra! h
    have hg := gap.resolve_left h.ne
    rw [abs_of_neg h] at hg
    norm_num at hg
    rw [abs_of_nonneg hn] at he
    rcases le_max_iff.mp he with he|he <;> linarith only [hg,hn,(abs_le.mp he).1]
  · intro hz
    rw [hz,sub_zero,abs_zero] at he
    exact gap.resolve_right (not_le.mpr (he.trans_lt (by norm_num)))

#print axioms bfloat_converted

end Lachesis.FA4Clc
