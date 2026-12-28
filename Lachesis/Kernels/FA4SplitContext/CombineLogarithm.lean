import Kernels.FA4SplitContext.CombineNormal
import Kernels.FA4Causal.Close
import Kernels.FA4Causal.Lanes

/-! # Accuracy of the log-sum and the normalized FP32 factors -/

namespace Lachesis.FA4SplitContext.Combine
set_option maxRecDepth 4096
open FA4Causal (value G log_constant)
open FA4Causal.V (G_lt)
open Lachesis.Float (f32)
local notation "v[" x "]" => value f32 x
variable {s d i a w b z l y : Nat} {R : Replies} {κ A T : ℝ}

theorem Denominator.logarithm (q : Denominator κ T s) (hu : κ ≤ 1024)
    (lg : Float.Holds .lg2 true [s] z) :
    (f32.ex false z).fin ∧ |v[z]*v[0x3f317218] - Real.log T| ≤ (2.003*κ+155)/2^24 := by
  obtain ⟨lo,hi⟩ := q.range hu
  have bound : v[s] ≤ 2^29 := by linarith
  obtain ⟨fin,err⟩ := lg.lg2_error q.finite lo bound
  change |v[z]-Real.logb 2 v[s]| ≤ 29 * (5/2^24 + 4/2^48) + 1/2^125 at err
  have hx := Float.logb_two_abs lo bound
  have pos : 0 < Real.log 2 := by linarith only [log_two_bounds.1]
  have hc : |v[0x3f317218]| ≤ 0.694 := by
    have diff := abs_sub_abs_le_abs_sub v[0x3f317218] (Real.log 2)
    rw [abs_of_pos pos] at diff
    linarith only [diff,log_constant.2,log_two_bounds.2]
  have left := mul_le_mul err hc (abs_nonneg _) (by positivity)
  have right := mul_le_mul hx log_constant.2 (abs_nonneg _) (by norm_num)
  rw [←abs_mul,sub_mul] at left
  rw [←abs_mul,mul_sub,show Real.logb 2 v[s] * Real.log 2 = Real.log v[s] by
    rw [Real.logb, div_mul_cancel₀ _ pos.ne']] at right
  refine ⟨fin,(abs_sub_le _ (Real.log v[s]) _).trans ?_⟩
  have both := abs_sub_le (v[z]*v[0x3f317218]) (Real.logb 2 v[s]*v[0x3f317218]) (Real.log v[s])
  linarith only [left,right,log_two_bounds.2,both,q.logs hu]

theorem Denominator.lse (q : Denominator κ T s) (hu : κ ≤ 1024)
    (fy : (f32.ex false y).fin) (lg : Float.Holds .lg2 true [s] z)
    (mul : G .fma [z,0x3f317218,y] l) {L W : ℝ}
    (eq : Real.log T + v[y] = L + W) (small : |W| ≤ 1) (lim : |L| ≤ 2048) :
    (f32.ex false l).fin ∧ |v[l]-(L+W)| ≤ (180+2*κ+3*|L|)/2^24 := by
  obtain ⟨fin,err⟩ := q.logarithm hu lg
  have dev : |v[z]*v[0x3f317218]+v[y]-(L+W)| ≤ (2.003*κ+155)/2^24 := by
    rw [←eq,add_sub_add_right_eq_sub]
    exact err
  have bd : |v[z]*v[0x3f317218]+v[y]| ≤ |L|+2 := by
    linarith only [dev,abs_sub_abs_le_abs_sub (v[z]*v[0x3f317218]+v[y]) (L+W),
      abs_add_le L W,small,hu]
  obtain ⟨fl,he⟩ := Float.f32_fma mul fin rfl fy
    (show |v[z]*v[0x3f317218]+v[y]| ≤ 2^120 by linarith only [bd,lim])
  have rnd : |v[l]-(v[z]*v[0x3f317218]+v[y])| ≤ (|L|+2)/2^24 :=
    he.trans (max_le (div_le_div_of_nonneg_right bd (by positivity)) (by linarith only [abs_nonneg L]))
  exact ⟨fl,(abs_sub_le _ (v[z]*v[0x3f317218]+v[y]) _).trans
    (by linarith only [dev,rnd,hu,abs_nonneg L])⟩

theorem weight_accuracy (hκ : 0 ≤ κ) (hu : κ ≤ 1024) (h : Logs R d κ) (g : Center R d A)
    (all : ∀ i < 32, Contributions R d i) (hi : i < d) :
    Normal κ (term R d A i / totalMass R d A) (R.weight i) := by
  have lim : i < 32 := by have := h.small; omega
  obtain ⟨_,_,⟨_,_,s,_,_,_,_,top,scale,sub,_,_,test,div,sel,mul⟩,eq⟩ := (all i lim).weight
  have fx := (factor hκ hu h g all lim top scale).2.2
  have tree := forest hκ hu h g all i lim s ⟨_,_,top,scale,sub⟩
  have q := tree.denominator h g hκ
  rw [eq,Nat.mod_eq_of_lt (G_lt mul)]
  rw [select_inverse q.finite (by linarith only [(q.range hu).1]) test sel] at mul
  exact normal hκ hu g fx q div mul

theorem log_accuracy (hκ : 0 ≤ κ) (hu : κ ≤ 1024) (h : Logs R d κ) (g : Center R d A)
    (all : ∀ i < 32, Contributions R d i)
    (res : Result (R.padded d) R.max R.sums 0 l w)
    {L W : ℝ} (eq : Real.log (totalMass R d A) + A = L + W) (small : |W| ≤ 1)
    (lim : |L| ≤ 2048) :
    (f32.ex false (l%2^32)).fin ∧ |v[l%2^32]-(L+W)| ≤ (180+2*κ+3*|L|)/2^24 := by
  obtain ⟨_,_,s,_,_,_,_,top,scale,sub,lg,mul,_⟩ := res
  obtain ⟨fy,center,_⟩ := factor hκ hu h g all (by decide : 0 < 32) top scale
  have tree := forest hκ hu h g all 0 (by decide) s ⟨_,_,top,scale,sub⟩
  rw [Nat.mod_eq_of_lt (G_lt mul)]
  exact (tree.denominator h g hκ).lse hu fy lg mul (by rw [center]; exact eq) small lim

end Lachesis.FA4SplitContext.Combine
