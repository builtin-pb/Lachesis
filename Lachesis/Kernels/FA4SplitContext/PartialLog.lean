import Kernels.FA4SplitContext.PartialTotals
import Kernels.FA4SplitContext.CombineNatural
import Kernels.FA4Causal.Close

/-! # F6048–6050 and F6075–6077

The scaled maximum and the approximate base-two logarithm are
combined by an FMA, then rounded again on conversion to natural logs.
-/

namespace Lachesis.FA4SplitContext.Partial
set_option maxRecDepth 4096
open FA4Causal (value G log_constant)
open Lachesis.Float (f32)
open Combine (log_two_bounds)
local notation "v[" x "]" => value f32 x
variable {B κ M R D A O : ℝ}
section
variable {d g y l k : ℝ}

set_option maxHeartbeats 600000 in
theorem log_charge (hk : 0 ≤ κ) (hr : |R| ≤ κ) (hg : |g| ≤ 30)
    (lg : |g-Real.logb 2 d| ≤ 29*(5/2^24+4/2^48)+1/2^125)
    (c : |k-Real.log 2| ≤ 0.05/2^24*Real.log 2)
    (fma : |y-(R+g)| ≤ max (|R+g|/2^24) (1/2^150))
    (mul : |l-y*k| ≤ max (|y*k|/2^24) (1/2^150)) :
    |l-(Real.log d+Real.log 2*R)| ≤ (149+1.45*κ)/2^24 := by
  have pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have kc : |k| ≤ 0.694 := by
    have dev := abs_sub_abs_le_abs_sub k (Real.log 2)
    rw [abs_of_pos pos] at dev
    linarith only [dev,c,log_two_bounds.2]
  have rg := (abs_add_le R g).trans (add_le_add hr hg)
  have a : |y-(R+g)| ≤ (κ+31)/2^24 := fma.trans
    (max_le (by linarith only [rg]) (by linarith only [hk]))
  have mag : |y| ≤ 1.0001*κ+31 := by
    linarith only [a,abs_sub_abs_le_abs_sub y (R+g),rg,hk]
  have ym := mul_le_mul mag kc (abs_nonneg _) (by positivity)
  rw [←abs_mul] at ym
  have out : |l-y*k| ≤ (0.695*κ+22)/2^24 :=
    mul.trans (max_le (by linarith only [ym,hk]) (by linarith only [hk]))
  have diff := mul_le_mul mag
    (show |k-Real.log 2| ≤ 0.035/2^24 by linarith only [c,log_two_bounds.2])
    (abs_nonneg _) (by positivity)
  rw [←abs_mul,mul_sub] at diff
  have scaled := mul_le_mul a (by rw [abs_of_pos pos]; exact log_two_bounds.2 :
    |Real.log 2| ≤ 0.69315) (abs_nonneg _) (by positivity)
  rw [←abs_mul,sub_mul] at scaled
  have approx := mul_le_mul lg (by rw [abs_of_pos pos]; exact log_two_bounds.2 :
    |Real.log 2| ≤ 0.69315) (abs_nonneg _) (by positivity)
  rw [←abs_mul,sub_mul,Real.logb,div_mul_cancel₀ _ pos.ne'] at approx
  have last : |(R+g)*Real.log 2 - (Real.log d+Real.log 2*R)| ≤
      (29*(5/2^24+4/2^48)+1/2^125)*0.69315 := by
    rw [show (R+g)*Real.log 2 - (Real.log d+Real.log 2*R) =
      g*Real.log 2-Real.log d by ring]
    exact approx
  linarith only [out,diff,scaled,last,hk,
    abs_sub_le l (y*k) (y*Real.log 2),abs_sub_le l (y*Real.log 2) ((R+g)*Real.log 2),
    abs_sub_le l ((R+g)*Real.log 2) (Real.log d+Real.log 2*R)]

end

namespace Totals
variable {s r d n g y l : Nat}

theorem logarithm (h : Totals B κ M (v[s]*v[r]) D A O d n)
    (fs : (f32.ex false s).fin) (fr : (f32.ex false r).fin)
    (op : Float.Holds .lg2 true [d] g)
    (fma : G .fma [s,r,g] y) (mul : G .mul [y,0x3f317218] l) :
    (f32.ex false l).fin ∧
    |v[l]-(Real.log v[d]+Real.log 2*(v[s]*v[r]))| ≤ (149+1.45*κ)/2^24 := by
  obtain ⟨fg,err⟩ := op.lg2_error h.denominator h.range.1 h.range.2
  change |v[g]-Real.logb 2 v[d]| ≤ _ at err
  have hg : |v[g]| ≤ 30 := by
    linarith only [err,Float.logb_two_abs h.range.1 h.range.2,
      abs_sub_abs_le_abs_sub v[g] (Real.logb 2 v[d])]
  have sum : |v[s]*v[r]+v[g]| ≤ 1054 :=
    (abs_add_le _ _).trans (by linarith only [h.ref,hg,h.small])
  obtain ⟨fy,ey⟩ := Float.f32_fma fma fs fr fg (sum.trans (by norm_num))
  change |v[y]-(v[s]*v[r]+v[g])| ≤ max (|v[s]*v[r]+v[g]|/2^24) (1/2^150) at ey
  have top : |v[y]| ≤ 1055 := by
    have le := ey.trans (max_le (by linarith only [sum]) (by norm_num) :
      max (|v[s]*v[r]+v[g]|/2^24) (1/2^150) ≤ 1)
    linarith only [le,sum,abs_sub_abs_le_abs_sub v[y] (v[s]*v[r]+v[g])]
  have bound : |v[y]*v[0x3f317218]| ≤ 2^120 := by
    rw [abs_mul]
    exact (mul_le_mul top log_constant.1 (abs_nonneg _) (by positivity)).trans (by norm_num)
  obtain ⟨fl,el,_⟩ := Float.f32_mul mul fy rfl bound
  exact ⟨fl,log_charge h.nonneg h.ref hg err log_constant.2 ey el⟩

end Totals
end Lachesis.FA4SplitContext.Partial
