import Kernels.FA4SplitContext.PartialAccounting
import Kernels.FA4SplitContext.PartialTransport

/-! # Aggregating the 64 probability estimates in a tile -/

namespace Lachesis.FA4SplitContext.Partial
set_option maxRecDepth 4096
open Finset
open FA4Causal.Near (Transport)
variable {κ ρ D M : ℝ} {t P H v : Nat → ℝ}

theorem block (hk : 0 ≤ κ) (hu : κ ≤ 1024) (hm : 0 ≤ M)
    (hx : Transport D ρ)
    (pos : ∀ i < 64, 0 ≤ t i) (hp : ∀ i < 64, P i ≤ 257)
    (bound : ∀ i < 64, |v i| ≤ M)
    (p : ∀ i < 64, |ρ*P i-t i| ≤ (8+93*κ)/2^24*t i+1/2^105)
    (h : ∀ i < 64, |ρ*H i-t i| ≤ (65536+10+94*κ)/2^24*t i+1/2^104) :
    Block κ M (∑ i ∈ range 64, t i) (∑ i ∈ range 64, t i * |v i|)
      (∑ i ∈ range 64, t i * v i) (ρ * ∑ i ∈ range 64, P i)
      (ρ * ∑ i ∈ range 64, H i * |v i|) (ρ * ∑ i ∈ range 64, H i * v i) := by
  let c := (65536+10+94*κ)/2^24
  have total (u : Nat → ℝ) (hv : ∀ i < 64, |u i| = |v i|) :
      |ρ*(∑ i ∈ range 64, H i*u i) - ∑ i ∈ range 64, t i*u i| ≤
        c*(∑ i ∈ range 64, t i * |v i|) + M/2^90 := by
    rw [mul_sum,←sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ i ∈ range 64, (c*(t i * |v i|) + M/2^104) := by
        apply sum_le_sum
        intro i hi
        have lim := mem_range.mp hi
        rw [←mul_assoc,←sub_mul,abs_mul,hv i lim]
        have he := mul_le_mul_of_nonneg_right (h i lim) (abs_nonneg (v i))
        unfold c
        linarith only [he,bound i lim]
      _ ≤ _ := by
        rw [sum_add_distrib,←mul_sum,sum_const,card_range,nsmul_eq_mul]
        push_cast
        linarith only [hm]
  constructor
  · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
    rw [abs_mul,abs_of_nonneg (pos i (mem_range.mp hi))]
  · rw [mul_sum]
    apply sum_le_sum
    intro i hi
    rw [mul_comm M]
    exact mul_le_mul_of_nonneg_left (bound i (mem_range.mp hi)) (pos i (mem_range.mp hi))
  · exact sum_nonneg fun i hi => pos i (mem_range.mp hi)
  · refine (sum_le_card_nsmul _ _ 300 fun i hi => ?_).trans ?_
    · have lim := mem_range.mp hi
      have top : ρ*P i ≤ 257 :=
        (mul_le_mul_of_nonneg_left (hp i lim) hx.nonneg).trans (by linarith only [hx.le])
      linarith only [(abs_le.mp (p i lim)).1,top,mul_le_mul_of_nonneg_right hu (pos i lim)]
    rw [card_range,nsmul_eq_mul]
    norm_num
  · rw [mul_sum,←sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i hi => p i (mem_range.mp hi)).trans ?_)
    rw [sum_add_distrib,←mul_sum,sum_const,card_range,nsmul_eq_mul]
    norm_num
  · exact sub_le_iff_le_add'.mp (abs_le.mp (total (fun i => |v i|) (fun i _ => abs_abs _))).2
  exact total v (fun i _ => rfl)

end Lachesis.FA4SplitContext.Partial
