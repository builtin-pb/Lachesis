import Kernels.FA4SplitContext.CombineNatural

/-! # Two bounds on one approximate exponential

For the denominator each term pays at most one unit of weighted
distance from the peak, since g exp(-g) ≤ 1. This saves a second
charge in the row's maximum score. For the numerator we use a
relative estimate, allowing cancellation among signed values. -/

namespace Lachesis.FA4SplitContext.Combine
variable {κ gap u w δ : ℝ}

private theorem exp_near (bound : |u| ≤ δ) (small : δ ≤ 0.00028) :
    |Real.exp u - 1| ≤ 1.0003 * δ := by
  have lo := Real.add_one_le_exp u
  have inv := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-u)) (Real.exp_pos u).le
  rw [←Real.exp_add,add_neg_cancel,Real.exp_zero] at inv
  have e := Real.exp_pos u
  obtain ⟨l,h⟩ := abs_le.mp bound
  have prod := mul_le_mul_of_nonneg_left h e.le
  have top : Real.exp u ≤ 1.0003 := by
    linarith only [inv,prod,mul_le_mul_of_nonneg_left small e.le]
  have hd := (abs_nonneg _).trans bound
  apply abs_le.mpr
  constructor
  · linarith only [l,lo,hd]
  linarith only [inv,prod,mul_le_mul_of_nonneg_right top hd]

set_option maxHeartbeats 800000 in
theorem exp_charge (hk : 0 ≤ κ) (hu : κ ≤ 1024) (hg : 0 ≤ gap)
    (hl : gap ≤ 2*(κ+13))
    (dev : |Real.log 2*u - -gap| ≤ (2.0001*(κ+13)+1.231*gap)/2^24)
    (approx : |w-(2:ℝ)^u| ≤ 6/2^24 * (2:ℝ)^u + 1/2^125) :
    let T := Real.exp (-gap)
    |w-T| ≤ (2.001*κ+33)/2^24*T + 1.24/2^24 ∧
    |w-T| ≤ (4.47*κ+66)/2^24*T + 1/2^125 := by
  intro T
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)] at approx
  have pos : 0 < T := Real.exp_pos _
  have near := exp_near dev (by linarith only [hu,hl])
  have shift := mul_le_mul_of_nonneg_right near pos.le
  rw [←abs_of_pos pos,←abs_mul] at shift
  rw [abs_of_pos pos] at shift
  have eq : (Real.exp (Real.log 2*u - -gap)-1)*T = Real.exp (Real.log 2*u)-T := by
    unfold T
    rw [sub_mul,← Real.exp_add,sub_add_cancel,one_mul]
  rw [eq] at shift
  have bound : Real.exp (Real.log 2*u) ≤ 1.0003*T := by
    have up : (2.0001*(κ+13)+1.231*gap)/2^24 ≤ 0.00028 := by linarith only [hu,hl]
    linarith only [(abs_le.mp shift).2,mul_le_mul_of_nonneg_right up pos.le,pos]
  have joint : |w-T| ≤ ((2.001*κ+33)/2^24 + 1.232*gap/2^24)*T + 1/2^125 := by
    refine (abs_sub_le _ (Real.exp (Real.log 2*u)) _).trans ?_
    linarith only [shift,approx,bound,mul_nonneg hk pos.le,mul_nonneg hg pos.le,pos]
  have scale : gap*T ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp gap) pos.le
    have e : Real.exp gap * T = 1 := by unfold T; rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]
    linarith only [h,e,pos]
  constructor
  · linarith only [joint,scale]
  linarith only [joint,mul_le_mul_of_nonneg_right hl pos.le,pos,mul_nonneg hk pos.le]

end Lachesis.FA4SplitContext.Combine
