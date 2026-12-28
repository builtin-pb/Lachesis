import Kernels.FA4SplitContext.CombineNormal

/-! # The FP32 multiplication and the branch around a zero scale -/

namespace Lachesis.FA4SplitContext.Combine
set_option maxRecDepth 4096
open Flow
open FA4Causal (G value value_zero)
open Lachesis.Float (f32)
local notation "v[" x "]" => value f32 x
variable {x y w a b : Nat} {κ M q : ℝ}

theorem Normal.skipped (h : Normal κ q w) (skip : skipPair w ≠ 0) : v[w] = 0 := by
  by_contra ne
  have gt : v[0] < v[w] := value_zero.trans_lt (lt_of_le_of_ne h.nonneg (Ne.symm ne))
  apply skip
  simp only [skipPair,AluOp.apply,cast_cmp h.finite (by rfl : (f32.ex false 0).fin = true),
    compare_gt_iff_gt.mpr gt]
  rfl

theorem Normal.product (h : Normal κ q w) (hu : κ ≤ 1024)
    (hm : 1/2^104 ≤ M) (hx : |v[x]| ≤ 2*M)
    (step : |v[y]-v[w]*v[x]| ≤ max (|v[w]*v[x]|/2^24) (1/2^150)) :
    |v[y]-q*v[x]| ≤ (6.6*κ+132)/2^24*(q*|v[x]|) + M/2^43 := by
  have h0 := mul_nonneg h.range.1 (abs_nonneg v[x])
  have dev := mul_le_mul_of_nonneg_right h.error (abs_nonneg v[x])
  rw [←abs_mul,sub_mul] at dev
  have scaled : |v[w]*v[x]| ≤ 1.001*(q*|v[x]|) + M/2^120 := by
    have le := abs_sub_abs_le_abs_sub (v[w]*v[x]) (q*v[x])
    rw [abs_mul q,abs_of_nonneg h.range.1] at le
    linarith only [dev,le,mul_le_mul_of_nonneg_right hu h0,h0,hx,hm]
  have rnd : |v[y]-v[w]*v[x]| ≤ 1.001/2^24*(q*|v[x]|) + M/2^45 :=
    step.trans (max_le (by linarith only [scaled,hm]) (by linarith only [h0,hm]))
  exact (abs_sub_le _ (v[w]*v[x]) _).trans (by linarith only [dev,rnd,h0,hm,hx])

/-- An untaken branch has an exact zero product and no rounding error
at the addition. This avoids imposing a fictitious instruction on the run. -/
theorem Normal.update (h : Normal κ q w) (hu : κ ≤ 1024)
    (hm : 1/2^104 ≤ M) (hM : M ≤ 2^15) (hx : |v[x]| ≤ 2*M)
    (fx : (f32.ex false x).fin) (fa : (f32.ex false a).fin) (ha : |v[a]| ≤ 2^40)
    (inst : (∃ p, G .mul [w,x] p ∧ G .add [a,p] b) ∨ skipPair w ≠ 0 ∧ b = a) :
    (f32.ex false b).fin ∧ ∃ y : ℝ,
      |y-q*v[x]| ≤ (6.6*κ+132)/2^24*(q*|v[x]|) + M/2^43 ∧
      |v[b]-(v[a]+y)| ≤ max (|v[a]+y|/2^24) (1/2^150) := by
  rcases inst with ⟨p,mul,add⟩|⟨skip,rfl⟩
  · have part : |v[w]*v[x]| ≤ 2^30 := by
      rw [abs_mul,abs_of_nonneg h.nonneg]
      linarith only [mul_le_mul_of_nonneg_right (h.bound hu) (abs_nonneg v[x]),hx,hM]
    obtain ⟨fp,ep,_⟩ := Float.f32_mul mul h.finite fx (part.trans (by norm_num))
    have prod : |v[p]-q*v[x]| ≤ (6.6*κ+132)/2^24*(q*|v[x]|) + M/2^43 :=
      h.product hu hm hx ep
    have actual : |v[p]-v[w]*v[x]| ≤ 2^30 :=
      ep.trans (max_le (show |v[w]*v[x]|/2^24 ≤ 2^30 by linarith only [part]) (by norm_num))
    have sum : |v[a]+v[p]| ≤ 2^120 :=
      (abs_add_le _ _).trans (by linarith only [ha,actual,part,abs_sub_abs_le_abs_sub v[p] (v[w]*v[x])])
    obtain ⟨fin,err,_⟩ := Float.f32_add add fa fp sum
    exact ⟨fin,v[p],prod,err⟩
  refine ⟨fa,0,?_,by simp⟩
  have zero := h.product (y:=0) hu hm hx (by simp [value_zero,h.skipped skip])
  rwa [value_zero] at zero

end Lachesis.FA4SplitContext.Combine
