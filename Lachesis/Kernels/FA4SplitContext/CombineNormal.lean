import Kernels.FA4SplitContext.CombineDenominator
import Kernels.FA4SplitContext.CombineDivision

/-! # Effect of C348–350 on the per-lane scale factors -/

namespace Lachesis.FA4SplitContext.Combine
set_option maxRecDepth 4096
open FA4Causal (value G)
open Lachesis.Float (f32)
local notation "v[" x "]" => value f32 x
variable {s d i a w b : Nat} {R : Replies} {κ A T : ℝ}

theorem Denominator.reciprocal (q : Denominator κ T s) (hκ : 0 ≤ κ) (hu : κ ≤ 1024)
    (op : G .div [FA4Causal.oneW,s] a) :
    (f32.ex false a).fin ∧ 0 ≤ v[a] ∧ v[a]*T ≤ 1.0003 ∧
      |v[a]*T-1| ≤ (2.004*κ+53)/2^24 := by
  obtain ⟨fin,non,err⟩ := inverse q.finite (q.range hu).1 (q.range hu).2 op
  have upper : v[a] * T ≤ 1.0003 := by
    linarith only [(abs_le.mp err).2,mul_le_mul_of_nonneg_left (q.ratio hu).1 non]
  refine ⟨fin,non,upper,(abs_sub_le _ (v[a]*v[s]) _).trans ?_⟩
  rw [←mul_sub,abs_mul,abs_of_nonneg non,abs_sub_comm]
  have dev := mul_le_mul_of_nonneg_left q.error non
  linarith only [dev,err,upper,hκ,mul_le_mul_of_nonneg_left upper hκ]

theorem scaled_close {x y p : ℝ} (hκ : 0 ≤ κ) (pos : 1 ≤ T) (hp : 0 ≤ p)
    (non : 0 ≤ y) (small : y*T ≤ 1.0003)
    (rx : |x-p| ≤ (4.47*κ+66)/2^24*p + 1/2^125)
    (ry : |y*T-1| ≤ (2.004*κ+53)/2^24) :
    |x*y - p/T| ≤ (6.5*κ+120)/2^24*(p/T) + 1/2^124 := by
  have ht := zero_lt_one.trans_le pos
  have hq : 0 ≤ p/T := by positivity
  have yp : y*p = (y*T)*(p/T) := by field_simp
  have ey : |p*y-p/T| ≤ (2.004*κ+53)/2^24*(p/T) := by
    rw [mul_comm p y,yp,←sub_one_mul,abs_mul,abs_of_nonneg hq]
    exact mul_le_mul_of_nonneg_right ry hq
  have ex := mul_le_mul_of_nonneg_left rx non
  have le : y ≤ 2 := by linarith only [mul_le_mul_of_nonneg_left pos non,small]
  have reduced : y*(4.47*κ+66)/2^24*p ≤
      1.0003*(4.47*κ+66)/2^24*(p/T) := by
    have r := mul_le_mul_of_nonneg_right small
      (show 0 ≤ (4.47*κ+66)/2^24*(p/T) by positivity)
    rw [show y*(4.47*κ+66)/2^24*p = y*p*((4.47*κ+66)/2^24) by ring, yp]
    linarith only [r]
  refine (abs_sub_le _ (p*y) _).trans ?_
  rw [←sub_mul,abs_mul,abs_of_nonneg non]
  linarith only [ex,ey,le,reduced,mul_nonneg hκ hq,hq]

structure Normal (κ q : ℝ) (b : Nat) : Prop where
  finite : (f32.ex false b).fin
  nonneg : 0 ≤ v[b]
  range : 0 ≤ q ∧ q ≤ 1
  error : |v[b]-q| ≤ (6.6*κ+130)/2^24*q + 1/2^122

theorem Normal.bound {q : ℝ} (h : Normal κ q b) (hu : κ ≤ 1024) : v[b] ≤ 2 := by
  linarith only [(abs_le.mp h.error).2,h.range.2,mul_le_mul_of_nonneg_right hu h.range.1]

theorem normal (hκ : 0 ≤ κ) (hu : κ ≤ 1024)
    (g : Center R d A) (x : Factor R d A κ i w) (q : Denominator κ T s)
    (div : G .div [FA4Causal.oneW,s] a) (mul : G .mul [w,a] b) :
    Normal κ (term R d A i / T) b := by
  obtain ⟨fin,non,le,err⟩ := q.reciprocal hκ hu div
  obtain ⟨hp,hi⟩ := g.term_range i
  have dev := scaled_close hκ q.exact_range.1 hp non le x.relative err
  have ht := zero_lt_one.trans_le q.exact_range.1
  have hq := div_nonneg hp ht.le
  have h1 := (div_le_one ht).mpr (hi.trans q.exact_range.1)
  have xy := mul_nonneg x.nonneg non
  have mx := mul_le_mul_of_nonneg_right hu hq
  have large : |v[w]*v[a]| ≤ 2^120 := by
    rw [abs_of_nonneg xy]
    linarith only [mx,h1,(abs_le.mp dev).2]
  obtain ⟨hf,he,hn⟩ := Float.f32_mul mul x.finite fin large
  refine ⟨hf,hn xy,⟨hq,h1⟩,(abs_sub_le _ (v[w]*v[a]) _).trans ?_⟩
  have step : |v[b]-v[w]*v[a]| ≤ max (|v[w]*v[a]|/2^24) (1/2^150) := he
  rw [abs_of_nonneg xy] at step
  rcases le_total (|v[w]*v[a]|/2^24) (1/2^150) with lo|hi
  · rw [abs_of_nonneg xy] at lo
    rw [max_eq_right lo] at step
    linarith only [step,dev,mul_nonneg hκ hq,hq]
  rw [abs_of_nonneg xy] at hi
  rw [max_eq_left hi] at step
  linarith only [step,dev,(abs_le.mp dev).2,mx,hq,mul_nonneg hκ hq]

end Lachesis.FA4SplitContext.Combine
