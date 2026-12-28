import Kernels.FA4SplitContext.PartialLog
import Kernels.FA4SplitContext.PartialOutput

/-! # Replacing the denominator by the exponential of the published log

The reciprocal in the output and the logarithm use the same d. Thus
the error in d is charged to the mass but does not reappear in the
scaled numerator. -/

namespace Lachesis.FA4SplitContext.Partial
set_option maxRecDepth 4096
open FA4Causal (value)
open Lachesis.Float (f32)
local notation "v[" x "]" => value f32 x
variable {B κ M R D A O U : ℝ} {d n x l : Nat}

theorem exp_relative {u δ c : ℝ} (bound : |u| ≤ δ)
    (unit : 1 ≤ c) (small : c*δ ≤ c-1) : |Real.exp u - 1| ≤ c*δ := by
  have hδ := (abs_nonneg _).trans bound
  have c0 := zero_le_one.trans unit
  have inv := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-u)) (Real.exp_pos u).le
  rw [←Real.exp_add,add_neg_cancel,Real.exp_zero] at inv
  obtain ⟨lo,hi⟩ := abs_le.mp bound
  have h := mul_le_mul_of_nonneg_left hi (Real.exp_pos u).le
  have top : Real.exp u ≤ c := by
    by_contra! bad
    have one : δ < 1 := by
      by_contra! ge
      linarith only [small,mul_le_mul_of_nonneg_left ge c0]
    linarith only [inv,h,small,mul_pos (sub_pos.mpr bad) (sub_pos.mpr one)]
  apply abs_le.mpr
  constructor
  · linarith only [lo,Real.add_one_le_exp u,mul_le_mul_of_nonneg_right unit hδ]
  linarith only [h,inv,mul_le_mul_of_nonneg_right top hδ]

namespace Totals
variable (h : Totals B κ M R D A O d n)
include h

theorem restored (dev : |v[l]-(Real.log v[d]+Real.log 2*R)| ≤ (149+1.45*κ)/2^24) :
    |Real.exp (v[l]-Real.log 2*R)-v[d]| ≤ (151+1.5*κ)/2^24*v[d] := by
  have near := exp_relative dev (by norm_num : (1:ℝ) ≤ 1.0002)
    (by linarith only [h.small])
  have cost : |Real.exp (v[l]-(Real.log v[d]+Real.log 2*R))-1| ≤ (151+1.5*κ)/2^24 :=
    by linarith only [near,h.nonneg]
  have scale := mul_le_mul_of_nonneg_right cost (abs_nonneg v[d])
  rw [←abs_mul,sub_mul,one_mul,abs_of_pos h.positive,show
    v[l]-(Real.log v[d]+Real.log 2*R) = v[l]-Real.log 2*R-Real.log v[d] by ring,
    Real.exp_sub,Real.exp_log h.positive,div_mul_cancel₀ _ h.positive.ne'] at scale
  exact scale

theorem mass_charge (dev : |U-v[d]| ≤ (151+1.5*κ)/2^24*v[d]) :
    |U-D| ≤ (188+15*B+102*κ)/2^24*D := by
  have upper := mul_le_mul_of_nonneg_left h.denominator_ratio.2
    (show 0 ≤ 151+1.5*κ by linarith only [h.nonneg])
  exact (abs_sub_le _ v[d] _).trans (by
    linarith only [h.mass,upper,dev,mul_nonneg h.nonneg h.pos.le,
      mul_le_mul_of_nonneg_right h.blocks h.pos.le,h.pos])

theorem weighted (q : |v[x]*v[d]-v[n]| ≤ 5/2^24*|v[n]| + 0.001/2^24*M*D)
    (dev : |U-v[d]| ≤ (151+1.5*κ)/2^24*v[d]) :
    |v[x]*U-v[n]| ≤ (158+1.52*κ)/2^24*|v[n]| + 0.002/2^24*M*D := by
  have bd := abs_sub_abs_le_abs_sub (v[x]*v[d]) v[n]
  rw [abs_mul,abs_of_pos h.positive] at bd
  have non : 0 ≤ 151+1.5*κ := by linarith only [h.nonneg]
  have mag : |v[x]| *v[d] ≤ 1.0001*|v[n]|+0.001/2^24*M*D :=
    by linarith only [bd,q,abs_nonneg v[n]]
  have shift := mul_le_mul_of_nonneg_left dev (abs_nonneg v[x])
  refine (abs_sub_le _ (v[x]*v[d]) _).trans ?_
  rw [←mul_sub,abs_mul]
  linarith only [q,shift,mul_le_mul_of_nonneg_left mag non,mul_le_mul_of_nonneg_right h.small h.scale,
    h.scale,abs_nonneg v[n],mul_nonneg h.nonneg (abs_nonneg v[n])]

set_option maxHeartbeats 600000 in
theorem numerator_charge (q : |v[x]*v[d]-v[n]| ≤ 5/2^24*|v[n]| + 0.001/2^24*M*D)
    (dev : |U-v[d]| ≤ (151+1.5*κ)/2^24*v[d]) :
    |v[x]*U-O| ≤ (65536+3600+46*B+104*κ)/2^24*A + 2.6*B/2^24*M*D := by
  have a0 := (abs_nonneg _).trans h.signed
  have non : 0 ≤ 158+1.52*κ := by linarith only [h.nonneg]
  have m := mul_le_mul_of_nonneg_right h.blocks h.scale
  have bm : 0 ≤ B*M*D := by linarith only [m,h.scale]
  refine (abs_sub_le _ v[n] _).trans ?_
  linarith only [h.weighted q dev,h.deviation,mul_le_mul_of_nonneg_left h.magnitude non,
    mul_nonneg h.nonneg a0,mul_le_mul_of_nonneg_right h.blocks a0,a0,
    mul_le_mul_of_nonneg_right h.small bm,bm,m,h.scale]

end Totals
end Lachesis.FA4SplitContext.Partial
