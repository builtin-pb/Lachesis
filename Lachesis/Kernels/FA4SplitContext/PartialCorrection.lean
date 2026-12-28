import Kernels.FA4SplitContext.PartialTotals
import Kernels.FA4Causal.CloseSum

/-! # Rescaling an old row before the next block

A permitted unflushed ex2 result at underflow can lie just below
zero. Charge its product with the bounded old accumulator as an
absolute error, retaining zero as the mathematical rescale factor.
-/

namespace Lachesis.FA4SplitContext.Partial
set_option maxRecDepth 4096
open FA4Causal (value G Rescaled SumEstimate below1_iff)
open Lachesis.Float (f32)
local notation "v[" x "]" => value f32 x
variable {B κ M R D A O : ℝ} {a d n y w : Nat}

structure Factor (a : Nat) : Prop where
  finite : (f32.ex false a).fin
  lower : -(1/2^125) ≤ v[a]
  upper : max v[a] 0 ≤ 1

theorem Factor.bound (h : Factor a) : |v[a]| ≤ 1 :=
  abs_le.mpr ⟨le_trans (by norm_num) h.lower,(le_max_left _ _).trans h.upper⟩

namespace Totals
variable (h : Totals B κ M R D A O d n)
include h

theorem seed (f : Factor a) (step : G .mul [d,a] y) :
    SumEstimate False 1 1 (max v[a] 0*v[d]) y := by
  have pos := h.positive.le
  have hi := h.range.2
  have bd : |v[d]*v[a]| ≤ 2^29 := by
    rw [abs_mul,abs_of_nonneg pos]
    exact (mul_le_of_le_one_right pos f.bound).trans hi
  obtain ⟨fin,err,_⟩ := Float.f32_mul step h.denominator f.finite (bd.trans (by norm_num))
  change |v[y]-v[d]*v[a]| ≤ max (|v[d]*v[a]|/2^24) (1/2^150) at err
  have dev := err.trans (max_le_add_of_nonneg (by positivity) (by positivity))
  refine ⟨mul_nonneg (le_max_right _ _) pos,?_,fin,nofun,?_⟩
  · push_cast
    linarith only [mul_le_mul_of_nonneg_right f.upper pos,hi]
  push_cast
  rcases le_or_gt 0 v[a] with good|bad
  · have hp := mul_nonneg pos good
    rw [max_eq_left good,mul_comm v[a]]
    rw [abs_of_nonneg hp] at dev
    linarith only [dev,hp]
  rw [max_eq_right bad.le,zero_mul,sub_zero]
  have tiny : |v[d]*v[a]| ≤ 2^29*(1/2^125) := by
    rw [abs_mul,abs_of_nonneg pos,abs_of_neg bad]
    exact mul_le_mul hi (by linarith only [f.lower]) (by linarith only [bad]) (by positivity)
  linarith only [tiny,dev,abs_sub_abs_le_abs_sub v[y] (v[d]*v[a])]

theorem corrected (f : Factor a) (step : Rescaled a n w) :
    (f32.ex false w).fin ∧ |v[w]| ≤ 2^125 ∧
    |v[w]-max v[a] 0*v[n]| ≤ |max v[a] 0*v[n]|/2^24 + 0.001/2^24*M := by
  have lo := h.floor
  rcases step with mul|⟨rfl,skip⟩
  · have bd : |v[n]*v[a]| ≤ 2^45 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) f.bound).trans h.bound
    obtain ⟨fin,err,_⟩ := Float.f32_mul mul h.numerator f.finite (bd.trans (by norm_num))
    change |v[w]-v[n]*v[a]| ≤ max (|v[n]*v[a]|/2^24) (1/2^150) at err
    have dev := err.trans (max_le_add_of_nonneg (by positivity) (by positivity))
    have mag := abs_sub_abs_le_abs_sub v[w] (v[n]*v[a])
    refine ⟨fin,by linarith only [mag,bd,dev],?_⟩
    rcases le_or_gt 0 v[a] with good|bad
    · rw [max_eq_left good,mul_comm v[a]]
      linarith only [dev,lo]
    have m0 : 0 ≤ M := by linarith only [lo]
    have lim : |v[n]| ≤ 2^30*M := by
      linarith only [h.output_ratio,mul_le_mul_of_nonneg_left h.mass_max m0,m0]
    have tiny : |v[n]*v[a]| ≤ 2^30*M*(1/2^125) := by
      rw [abs_mul,abs_of_neg bad]
      exact mul_le_mul lim (by linarith only [f.lower]) (by linarith only [bad]) (by positivity)
    rw [max_eq_right bad.le,zero_mul,sub_zero,abs_zero]
    linarith only [dev,tiny,mag,lo]
  have eq : max v[a] 0 = 1 := le_antisymm f.upper (le_trans
    (not_lt.mp (fun bad => by rw [(below1_iff f.finite).2 bad] at skip; cases skip))
    (le_max_left _ _))
  refine ⟨h.numerator,h.bound.trans (by norm_num),?_⟩
  rw [eq,one_mul,sub_self,abs_zero]
  linarith only [abs_nonneg v[w],lo]

end Totals
end Lachesis.FA4SplitContext.Partial
