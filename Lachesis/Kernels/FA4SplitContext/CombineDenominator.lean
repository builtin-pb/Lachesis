import Kernels.FA4SplitContext.CombineTree

/-! # The FP32 denominator against the exact sum of the partials' exponentials -/

namespace Lachesis.FA4SplitContext.Combine
set_option maxRecDepth 4096
open Finset
open FA4Causal (value)
open Lachesis.Float (f32)
local notation "v[" x "]" => value f32 x
variable {s d i : Nat} {R : Replies} {κ A T : ℝ}

theorem sum_fee (h : Logs R d κ) (A : ℝ) :
    (∑ j ∈ range 32, fee R d A κ j) =
      (2.001*κ+33)/2^24 * totalMass R d A + d * (1.24/2^24) := by
  have hd := h.small
  have eq : (∑ j ∈ range d, fee R d A κ j) = ∑ j ∈ range 32, fee R d A κ j := by
    apply sum_subset (range_mono (by omega : d ≤ 32))
    intro j _ out
    have no := mt mem_range.mpr out
    simp [fee,term,no]
  rw [←eq]
  have cut : (∑ j ∈ range d, fee R d A κ j) =
      ∑ j ∈ range d, ((2.001*κ+33)/2^24 * term R d A j + 1.24/2^24) := by
    exact sum_congr rfl (fun j hj => by rw [fee,if_pos (mem_range.mp hj)])
  rw [cut,sum_add_distrib,←mul_sum,sum_const,card_range,nsmul_eq_mul]
  rfl

structure Denominator (κ T : ℝ) (s : Nat) : Prop where
  finite : (f32.ex false s).fin
  exact_range : 1 ≤ T ∧ T ≤ 9
  error : |value f32 s-T| ≤ (2.002*κ+51)/2^24 * T

theorem Tree.denominator (h : Logs R d κ) (g : Center R d A) (hκ : 0 ≤ κ)
    (tree : Tree R d A κ (bucket 1 i) 6 127 s) : Denominator κ (totalMass R d A) s := by
  obtain ⟨X,a,b⟩ := tree
  rw [bucket1,full_mass h,sum_fee h] at b
  obtain ⟨lo,hi⟩ := g.range h
  have small : (d : ℝ) ≤ 9 := by exact_mod_cast h.small
  refine ⟨a.finite,⟨lo,hi⟩,(abs_sub_le _ X _).trans ?_⟩
  have hX := (abs_le.mp b).2
  have add := a.error
  push_cast at add
  linarith only [b,add,hX,lo,small,mul_nonneg hκ (show 0 ≤ totalMass R d A by linarith only [lo])]

theorem Denominator.ratio (q : Denominator κ T s) (hu : κ ≤ 1024) :
    0.9998*T ≤ v[s] ∧ v[s] ≤ 1.0002*T := by
  have pos : 0 ≤ T := le_trans zero_le_one q.exact_range.1
  have b := mul_le_mul_of_nonneg_right hu pos
  obtain ⟨lo,hi⟩ := abs_le.mp q.error
  constructor <;> linarith only [lo,hi,b,pos]

theorem Denominator.range (q : Denominator κ T s) (hu : κ ≤ 1024) :
    1/2 ≤ v[s] ∧ v[s] ≤ 10 := by
  obtain ⟨lo,hi⟩ := q.ratio hu
  constructor <;> linarith only [q.exact_range.1,q.exact_range.2,lo,hi]

theorem Denominator.logs (q : Denominator κ T s) (hu : κ ≤ 1024) :
    |Real.log v[s] - Real.log T| ≤ (2.003*κ+52)/2^24 := by
  have ht : 0 < T := zero_lt_one.trans_le q.exact_range.1
  have hs : 0 < v[s] := by linarith only [(q.range hu).1]
  have lo := (q.ratio hu).1
  obtain ⟨left,right⟩ := abs_le.mp q.error
  have hk : 0 ≤ 2.002*κ+51 := by
    have pos := (abs_nonneg _).trans q.error
    exact nonneg_of_mul_nonneg_left (by linarith only [pos] : 0 ≤ (2.002*κ+51)*T) ht
  have small : 0 ≤ 2.003*κ+52 := by linarith only [hk]
  have plus := Real.log_le_sub_one_of_pos (div_pos hs ht)
  have minus := Real.log_le_sub_one_of_pos (div_pos ht hs)
  rw [Real.log_div hs.ne' ht.ne'] at plus
  rw [Real.log_div ht.ne' hs.ne'] at minus
  have upper : v[s]/T ≤ 1+(2.003*κ+52)/2^24 := by
    rw [div_le_iff₀ ht]
    linarith only [right,mul_nonneg hk ht.le,ht]
  have lower : T/v[s] ≤ 1+(2.003*κ+52)/2^24 := by
    rw [div_le_iff₀ hs]
    linarith only [left,mul_nonneg hk ht.le,ht,mul_le_mul_of_nonneg_left lo small]
  exact abs_le.mpr ⟨by linarith only [minus,lower],by linarith only [plus,upper]⟩

end Lachesis.FA4SplitContext.Combine
