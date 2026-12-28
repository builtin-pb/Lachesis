import Kernels.FA4SplitContext.PartialInterval
import Kernels.FA4SplitContext.CombineNatural

/-! # The denominator and exact unshifted log at a prefix boundary -/

namespace Lachesis.FA4SplitContext.Partial
set_option maxRecDepth 4096
open Finset
open FA4Causal (value)
open FA4Causal.Near (Transport)
open Combine (log_two_bounds)
open Lachesis.Float (bf16 f32)
local notation "v[" x "]" => value f32 x
local notation "b[" x "]" => value bf16 x
variable {B z κ M R : ℝ} {s n b i r d a : Nat} {t : Nat → ℝ} {V : Nat → Nat}

theorem attained_mass (hk : κ ≤ 1024)
    (got : ∃ i ∈ Ico b n, |R-t i| ≤ 120/2^24*κ) :
    0.99 ≤ ∑ j ∈ Ico b n, term t R j := by
  obtain ⟨j,live,bound⟩ := got
  have at_j : 0.99 ≤ term t R j := by
    rw [term,←Real.rpow_sub (by norm_num : (0:ℝ)<2),
      Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    have diff : t j-R ≥ -0.008 := by linarith only [(abs_le.mp bound).2,hk]
    have pos : 0 ≤ Real.log 2 := le_trans (by norm_num) log_two_bounds.1
    linarith only [Real.add_one_le_exp (Real.log 2*(t j-R)),
      mul_le_mul_of_nonneg_left diff pos,log_two_bounds.2]
  exact at_j.trans (single_le_sum (f:=term t R) (fun i _ => by unfold term; positivity) live)

theorem After.current (h : After t V s n b z κ M r d a) (sz : Size B κ M)
    (count : z ≤ B) :
    let u := v[s]*v[r]
    Totals B κ M u (∑ i ∈ Ico b n, term t u i)
      (∑ i ∈ Ico b n, term t u i * |b[V i]|)
      (∑ i ∈ Ico b n, term t u i * b[V i]) d a := by
  have exactNow := h.later _ 1 h.reference.scaled (by rw [sub_self]; exact Transport.one)
  rw [one_mul,one_mul] at exactNow
  unfold Against at exactNow
  exact exactNow.totals sz count h.reference.scaled (attained_mass sz.small h.attained) h.sum h.out

theorem log_exact (hk : 0 ≤ κ) (hn : n ≤ 65536)
    (upper : ∀ j ∈ Ico b n, t j ≤ κ) (ref : |R| ≤ κ)
    (low : 0.99 ≤ ∑ i ∈ Ico b n, term t R i) :
    |Real.log (∑ i ∈ Ico b n, term t R i) + Real.log 2*R| ≤ κ+12 := by
  let D := ∑ i ∈ Ico b n, term t R i
  have pos : 0 < D := by unfold D; linarith only [low]
  have lp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply abs_le.mpr
  constructor
  · have dev := Real.log_le_sub_one_of_pos (inv_pos.mpr pos)
    rw [Real.log_inv,inv_eq_one_div] at dev
    have inv : 1/D ≤ 2 := (div_le_iff₀ pos).mpr (by unfold D; linarith only [low])
    change -(κ+12) ≤ Real.log D + Real.log 2*R
    linarith only [dev,inv,mul_le_mul_of_nonneg_left (abs_le.mp ref).1 lp.le,
      mul_le_mul_of_nonneg_right log_two_bounds.2 hk,hk]
  have lim : D*(2:ℝ)^R ≤ 2^16*(2:ℝ)^κ := by
    unfold D
    rw [sum_mul]
    calc
      _ ≤ ∑ _ ∈ Ico b n, (2:ℝ)^κ := by
        refine sum_le_sum fun i hi => ?_
        rw [term,div_mul_cancel₀ _ (by positivity)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (upper i hi)
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,Nat.card_Ico]
        exact mul_le_mul_of_nonneg_right (by norm_num; omega) (by positivity)
  have up := Real.log_le_log (mul_pos pos (by positivity)) lim
  rw [Real.log_mul pos.ne' (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_rpow (by norm_num),Real.log_rpow (by norm_num),Real.log_pow] at up
  push_cast at up
  change Real.log D + Real.log 2*R ≤ κ+12
  linarith only [up,log_two_bounds.2,mul_le_mul_of_nonneg_right log_two_bounds.2 hk,hk]

end Lachesis.FA4SplitContext.Partial
