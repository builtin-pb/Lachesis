import Kernels.FA4SplitContext.PartialRestored
import Kernels.FA4Causal.CloseMove

/-! # A key's weight after all later rescalings

Use the same Transport as the causal proof. Its logarithmic allowance
is proportional to the change in reference, at most twice κ. The
192-column score contributes 120 roundoffs in base two. -/

namespace Lachesis.FA4SplitContext.Partial
set_option maxRecDepth 4096
open _root_.Real (exp log)
open FA4Causal.Near (Transport p_le)
open Combine (log_two_bounds)
variable {x p s κ D ρ u : ℝ}

theorem tilted (hk : 0 ≤ κ) (hu : κ ≤ 1024) (hd : 0 ≤ D) (dist : D ≤ 2*κ)
    (slack : |u| ≤ 3/2^24) (localErr : |x-s| ≤ (123*κ+1)/2^24) :
    let T := (2:ℝ)^(s-D)
    |exp ((-log 2+u)*D)*(2:ℝ)^x - T| ≤ (92.1*κ+1)/2^24*T := by
  intro T
  have pos : 0 < T := by unfold T; positivity
  have logpos : 0 < log 2 := Real.log_pos (by norm_num)
  have diff : |log 2*(x-s)+u*D| ≤ (91.3*κ+0.7)/2^24 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hd,abs_of_pos logpos]
    have a := mul_le_mul log_two_bounds.2 localErr (abs_nonneg _) (by norm_num)
    linarith only [a,mul_le_mul_of_nonneg_right slack hd,dist,hk]
  have e := exp_relative diff (by norm_num : (1:ℝ) ≤ 1.006) (by linarith only [hu])
  have eq : exp ((-log 2+u)*D)*(2:ℝ)^x = exp (log 2*(x-s)+u*D)*T := by
    unfold T
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),
      Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),←Real.exp_add,←Real.exp_add]
    congr 1; ring
  rw [eq,←sub_one_mul,abs_mul,abs_of_pos pos]
  exact mul_le_mul_of_nonneg_right (by linarith only [e,hk]) pos.le

set_option maxHeartbeats 600000 in
theorem transport (ht : Transport D ρ) (hk : 0 ≤ κ) (hu : κ ≤ 1024)
    (dist : D ≤ 2*κ) (upper : x ≤ 8.001) (localErr : |x-s| ≤ (123*κ+1)/2^24)
    (approx : |p-(2:ℝ)^x| ≤ 6/2^24*(2:ℝ)^x+1/2^125) :
    let T := (2:ℝ)^(s-D)
    |ρ*p-T| ≤ (8+93*κ)/2^24*T+1/2^105 := by
  intro T
  have pos : 0 < T := by unfold T; positivity
  have low := tilted hk hu ht.dist dist (u:=-(3/2^24)) (by norm_num) localErr
  have high := tilted hk hu ht.dist dist (u:=3/2^24) (by norm_num) localErr
  rw [←sub_eq_add_neg] at low
  have base : 0 ≤ (2:ℝ)^x := by positivity
  have mx : (2:ℝ)^x ≤ 257 := p_le upper (by rw [sub_self,abs_zero]; positivity)
  have exactTerm : |ρ*(2:ℝ)^x-T| ≤ (92.1*κ+1)/2^24*T+1/2^115 := by
    apply abs_le.mpr
    constructor
    · linarith only [(abs_le.mp low).1,mul_le_mul_of_nonneg_right ht.lower base,mx]
    linarith only [(abs_le.mp high).2,mul_le_mul_of_nonneg_right ht.upper base,mx]
  have step := mul_le_mul_of_nonneg_left approx ht.nonneg
  rw [←abs_of_nonneg ht.nonneg,←abs_mul,abs_of_nonneg ht.nonneg,mul_sub] at step
  refine (abs_sub_le _ (ρ*(2:ℝ)^x) _).trans ?_
  linarith only [step,exactTerm,(abs_le.mp exactTerm).2,mul_nonneg hk pos.le,ht.le,pos]

theorem transported_half {q t : ℝ} (ht : Transport D ρ) (hk : 0 ≤ κ)
    (non : 0 ≤ t) (prob : 0 ≤ p)
    (err : |ρ*p-t| ≤ (8+93*κ)/2^24*t+1/2^105)
    (half : |q-p| ≤ max (|p|/2^8) (1/2^134)) :
    |ρ*q-t| ≤ (65536+10+94*κ)/2^24*t+1/2^104 := by
  rw [abs_of_nonneg prob] at half
  have step := mul_le_mul_of_nonneg_left
    (half.trans (max_le_add_of_nonneg (by positivity) (by positivity))) ht.nonneg
  rw [←abs_of_nonneg ht.nonneg,←abs_mul,abs_of_nonneg ht.nonneg,mul_sub] at step
  refine (abs_sub_le _ (ρ*p) _).trans ?_
  linarith only [step,err,(abs_le.mp err).2,ht.le,non,mul_nonneg hk non]

end Lachesis.FA4SplitContext.Partial
