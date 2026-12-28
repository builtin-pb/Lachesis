import Kernels.FA4Causal.CloseSum

/-! # Error in the two rounded products and their difference

The common constant contributes in proportion to the difference of
the two logs. The separate product roundings still cost two charges
at the scale of the logs themselves. -/

namespace Lachesis.FA4SplitContext.Combine
set_option maxRecDepth 4096
open FA4Causal (value)
open Lachesis.Float (f32)
local notation "v[" x "]" => value f32 x
variable {x y z a b c M : ℝ}

theorem conversion :
    |v[0x3fb8aa3b]| ≤ 1.4427 ∧ |v[0x3fb8aa3b] * Real.log 2 - 1| ≤ 0.23 / 2^24 := by
  have he : v[0x3fb8aa3b] = 12102203 / 2^23 := by
    norm_num [value,Float.Ex.toRat,show f32.ex false 0x3fb8aa3b = .num false 12102203 1 (-23)
      from rfl]
  have h := abs_le.mp Real.log_two_near_10
  rw [he]
  exact ⟨by norm_num,abs_le.mpr (by constructor <;> linarith only [h.1,h.2])⟩

theorem log_two_bounds : 0.69 ≤ Real.log 2 ∧ Real.log 2 ≤ 0.69315 := by
  have h := abs_le.mp Real.log_two_near_10
  constructor <;> linarith only [h.1,h.2]

theorem mul_charge (hM : 1 ≤ M) (hx : |x| ≤ M) (hc : |c| ≤ 1.4427)
    (ha : |a-x*c| ≤ max (|x*c|/2^24) (1/2^150)) : |a-x*c| ≤ 1.44271*M/2^24 := by
  have h := mul_le_mul hx hc (abs_nonneg _) (by linarith only [hM])
  rw [←abs_mul] at h
  exact ha.trans (max_le (by linarith only [h,hM]) (by linarith only [hM]))

set_option maxHeartbeats 700000 in
theorem centered (hM : 1 ≤ M) (hxy : x ≤ y)
    (hc : |c| ≤ 1.4427) (hc' : |c * Real.log 2 - 1| ≤ 0.23/2^24)
    (ha : |a-x*c| ≤ 1.44271*M/2^24) (hb : |b-y*c| ≤ 1.44271*M/2^24)
    (hz : |z-(a-b)| ≤ max (|a-b|/2^24) (1/2^150)) :
    |Real.log 2*z - (x-y)| ≤ (2.0001*M + 1.231*(y-x))/2^24 := by
  have gap := sub_nonneg.mpr hxy
  have diff : |(a-b)-(x-y)*c| ≤ 2.88542*M/2^24 := by
    rw [show (a-b)-(x-y)*c = (a-x*c)-(b-y*c) by ring]
    exact (abs_sub _ _).trans (by linarith only [ha,hb])
  have mag : |a-b| ≤ 1.4427*(y-x) + 2.88542*M/2^24 := by
    have g := abs_sub_abs_le_abs_sub (a-b) ((x-y)*c)
    rw [abs_mul,abs_sub_comm x,abs_of_nonneg gap] at g
    linarith only [g,diff,mul_le_mul_of_nonneg_left hc gap]
  have dev : |z - (x-y)*c| ≤ (2.88543*M+1.4427*(y-x))/2^24 := by
    refine (abs_sub_le _ (a-b) _).trans ?_
    rcases le_max_iff.mp hz with h|h <;> linarith only [h,diff,mag,hM,gap]
  have E : Real.log 2*z - (x-y) =
      Real.log 2 * (z - (x-y)*c) + (x-y)*(c*Real.log 2 - 1) := by ring
  rw [E]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_sub_comm x,abs_of_nonneg gap]
  have log : |Real.log 2| ≤ 0.69315 := by
    rw [abs_of_nonneg (by linarith [log_two_bounds.1] : 0 ≤ Real.log 2)]
    exact log_two_bounds.2
  have bound := mul_le_mul log dev (abs_nonneg _) (by norm_num)
  linarith only [bound,mul_le_mul_of_nonneg_left hc' gap,hM,gap]

end Lachesis.FA4SplitContext.Combine
