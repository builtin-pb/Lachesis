import Kernels.FA4Causal.CloseRow
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # The end of a row, over the reals: the quotient and the logarithm

`W` is the sum of the computed weights, `Z` that of the exact ones against the same maximum, `l` the row's own sum.
-/

namespace Lachesis.FA4Causal.Near
open Finset (range)

structure Totals (B κ W Z l : ℝ) : Prop where
  hb : 1 ≤ B
  hu : B ≤ 8192
  hk : 0 ≤ κ
  hk' : κ ≤ 2^10
  hz : 0.996 ≤ Z
  hw : W ≤ 257 * 2^20
  he : |W-Z| ≤ (0.000106+0.0000035*κ)*Z + 1/2^30
  hl : |l-W| ≤ 22*B/2^24*W + 1/2^60

namespace Totals

variable {B κ W Z l : ℝ}

private theorem weights (h : Totals B κ W Z l) : 0.996*Z ≤ W ∧ W ≤ 1.004*Z := by
  have hκ := mul_le_mul_of_nonneg_right h.hk' (by linarith only [h.hz] : 0 ≤ Z)
  have he : |W-Z| ≤ 0.004*Z := by linarith only [hκ,h.he,h.hz]
  constructor <;> linarith only [(abs_le.mp he).1,(abs_le.mp he).2]

private theorem denominator (h : Totals B κ W Z l) : 0.989*W ≤ l ∧ l ≤ 1.011*W := by
  have hw : 0.99 ≤ W := by linarith only [h.weights.1,h.hz]
  have hb := mul_le_mul_of_nonneg_right h.hu (by linarith only [hw] : 0 ≤ W)
  have hl : |l-W| ≤ 0.011*W := by linarith only [hb,h.hl,hw]
  constructor <;> linarith only [(abs_le.mp hl).1,(abs_le.mp hl).2]

private theorem lower (h : Totals B κ W Z l) : 0.985 * Z ≤ l :=
  by linarith only [h.denominator.1,h.weights.1,h.hz]

theorem range (h : Totals B κ W Z l) : 1/2 ≤ l ∧ l ≤ 2^29 := by
  constructor
  · linarith only [h.lower,h.hz]
  · linarith only [h.denominator.2,h.hw]

private theorem discrepancy (h : Totals B κ W Z l) :
    |l-Z| ≤ (0.000108 + 0.0000035*κ + 0.00000132*B) * Z := by
  have hB : 0 ≤ B := by linarith only [h.hb]
  have hz : 0 ≤ Z := by linarith only [h.hz]
  have hw := mul_le_mul_of_nonneg_left h.weights.2 hB
  refine (abs_sub_le l W Z).trans ?_
  linarith only [hw,h.hl,h.he,h.hz,mul_nonneg hB hz]

/-! ## The log-sum-exp -/

private theorem log_gap (h : Totals B κ W Z l) :
    |Real.log l - Real.log Z| ≤ 1.02 * (0.000108 + 0.0000035*κ + 0.00000132*B) := by
  let E := 0.000108 + 0.0000035*κ + 0.00000132*B
  have he : 0 ≤ E := by unfold E; linarith only [h.hb,h.hk]
  have hz : 0 < Z := by linarith only [h.hz]
  have hl : 0 < l := by linarith only [h.range.1]
  have hg (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (hs : x-y ≤ E*Z) (hd : Z ≤ 1.02*y) :
      Real.log x - Real.log y ≤ 1.02*E := by
    rw [← Real.log_div hx.ne' hy.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hx hy)).trans ?_
    rw [sub_le_iff_le_add,div_le_iff₀ hy]
    linarith only [hs,mul_le_mul_of_nonneg_left hd he]
  rw [abs_sub_le_iff]
  exact ⟨hg l Z hl hz (abs_sub_le_iff.mp h.discrepancy).1 (by linarith),
    hg Z l hz hl (abs_sub_le_iff.mp h.discrepancy).2 (by linarith only [h.lower,hz])⟩

/-- The kernel rounds the scaled maximum `r` before it adds the logarithm `g`. -/
private theorem rescale_log {q r g y a k out : ℝ} (hq : 0 < q) (hu : q ≤ 0.7)
    (hy : |y - r| ≤ |r|/2^24 + 1/2^150) (ha : |a - (y+g)| ≤ |y+g|/2^24 + 1/2^150)
    (hln : |k - q| ≤ 0.05/2^24 * q) (hmul : |out-a*k| ≤ |a*k|/2^24 + 1/2^150) :
    |out - (r+g)*q| ≤ 3/2^24*|(r+g)*q| + 0.71/2^24*|r| + 1/2^140 := by
  have h₀ : |a - (r+g)| ≤ |r+g|/2^24 + 1.001/2^24*|r| + 3/2^150 := by
    have h := abs_sub_abs_le_abs_sub (y+g) (r+g)
    rw [add_sub_add_right_eq_sub] at h
    refine (abs_sub_le a (y+g) _).trans ?_
    rw [add_sub_add_right_eq_sub]
    linarith only [h,hy,ha,abs_nonneg r]
  have hf : |a*q - (r+g)*q| ≤ |(r+g)*q|/2^24 + 0.7007/2^24*|r| + 3/2^150 := by
    rw [← sub_mul,abs_mul,abs_mul,abs_of_pos hq]
    linarith only [mul_le_mul_of_nonneg_right h₀ hq.le,hu,mul_le_mul_of_nonneg_right hu (abs_nonneg r)]
  have hk : |a*k - a*q| ≤ 0.05/2^24*|a*q| := by
    rw [← mul_sub,abs_mul,abs_mul,abs_of_pos hq]
    linarith only [mul_le_mul_of_nonneg_left hln (abs_nonneg a)]
  refine (abs_sub_le out (a*q) _).trans ?_
  linarith only [hmul,hf,hk,abs_sub_le out (a*k) (a*q),abs_nonneg ((r+g)*q),abs_nonneg r,
    abs_sub_abs_le_abs_sub (a*q) ((r+g)*q),abs_sub_abs_le_abs_sub (a*k) (a*q)]

theorem finishL (h : Totals B κ W Z l) {g r y a k out L : ℝ} (hr : |r| ≤ κ)
    (hlog : |g - Real.logb 2 l| ≤ 29*(5/2^24+4/2^48)+1/2^125)
    (hy : |y - r| ≤ |r|/2^24 + 1/2^150)
    (ha : |a - (y+g)| ≤ |y+g|/2^24 + 1/2^150)
    (hln : |k - Real.log 2| ≤ 0.05/2^24 * Real.log 2)
    (hmul : |out-a*k| ≤ |a*k|/2^24 + 1/2^150)
    (hex : L = Real.log 2 * r + Real.log Z) :
    |out-L| ≤ 1/2^13 + B/2^19 + κ/2^18 + |L|/2^22 := by
  have hq : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hu : Real.log 2 ≤ 0.7 := by linarith [(abs_le.mp Real.log_two_near_10).2]
  have ht : |(r+g)*Real.log 2 - (Real.log 2 * r + Real.log l)| ≤ 0.000009 := by
    rw [show (r+g)*Real.log 2 - (Real.log 2 * r + Real.log l) =
        (g-Real.logb 2 l)*Real.log 2 by
      rw [← Real.log_div_log,sub_mul,div_mul_cancel₀ _ hq.ne']; ring,abs_mul,abs_of_pos hq]
    exact (mul_le_mul hlog hu hq.le (by positivity)).trans (by norm_num)
  have he : |(r+g)*Real.log 2-L| ≤ 0.00012 + 0.0000036*κ + 0.0000014*B := by
    rw [hex]
    refine (abs_sub_le _ (Real.log 2 * r + Real.log l) _).trans ?_
    rw [add_sub_add_left_eq_sub]
    linarith only [ht,h.log_gap,h.hk,h.hb]
  refine (abs_sub_le out ((r+g)*Real.log 2) L).trans ?_
  linarith only [he,hr,rescale_log hq hu hy ha hln hmul,
    abs_sub_abs_le_abs_sub ((r+g)*Real.log 2) L,abs_nonneg L,h.hk,h.hb]

section
variable (h : Totals B κ W Z l) {M O A N U o R y : ℝ}
  (ha : Acc B M W N U l o) (hM : 1/2^104 ≤ M) (hO : |O| ≤ A)
  (hN : |N-O*Z| ≤ (0.000106+0.0000035*κ)*(A*Z) + 1/2^30*M)
  (hU : U ≤ 1.004*(A*Z) + 1/2^30*M)
  (hR : |R-l⁻¹| ≤ 3.1/2^24*l⁻¹)
  (hy : |y-o*R| ≤ |o*R|/2^24 + 1/2^150)

include h ha hM hO hN hU

/-- The errors above the line and the one below it, `|O|` times, are charged to `A`; what does not shrink with the weights keeps `M`. -/
private theorem ratio :
    |o/l-O| ≤ (0.00024 + 1.025/2^8 + 0.0000072*(κ+B))*A + 0.00000053*B*M := by
  have hl : 0 < l := by linarith only [h.range.1]
  have hm : 0 ≤ M := by linarith only [hM]
  have hb : 0 ≤ B := by linarith only [h.hb]
  have hA := (abs_nonneg _).trans hO
  have hz : A*Z ≤ 1.02*A*l := by
    linarith only [mul_le_mul_of_nonneg_left (show Z ≤ 1.02*l by linarith only [h.lower,hl]) hA]
  have h₁ : 1 ≤ 1.03*l := by linarith only [h.lower,h.hz]
  have hap := mul_nonneg hA hl.le
  have hbp := mul_nonneg hb hap
  have hmp : M ≤ 1.03*B*M*l := by
    linarith only [mul_le_mul_of_nonneg_right h₁ (mul_nonneg hb hm),
      mul_le_mul_of_nonneg_right h.hb hm]
  have hu : U ≤ 1.025*A*l + 1/2^30*M := by linarith only [hz,hU,hap]
  have ho : |o-N| ≤ (0.00001+1.025/2^8+0.0000056*B)*A*l + 0.00000052*B*M*l := by
    linarith only [ha.output,hu,mul_le_mul_of_nonneg_left hu hb,hap,hbp,
      mul_le_mul_of_nonneg_left hM hb,
      mul_le_mul_of_nonneg_right h₁ (mul_nonneg hb hm),
      mul_le_mul_of_nonneg_right h.hb hm,hm]
  have hn : |N-O*l| ≤ (0.000225+0.0000072*κ+0.0000014*B)*A*l + 0.000000001*B*M*l := by
    have he : |O*Z - O*l| ≤ A*((0.000108+0.0000035*κ+0.00000132*B)*Z) := by
      rw [← mul_sub,abs_mul,abs_sub_comm Z l]
      exact mul_le_mul hO h.discrepancy (abs_nonneg _) hA
    refine (abs_sub_le N (O*Z) (O*l)).trans ?_
    linarith only [hN,he,hz,mul_le_mul_of_nonneg_left hz h.hk,
      mul_le_mul_of_nonneg_left hz hb,hmp,hap,mul_nonneg h.hk hap,hbp,hm]
  rw [show o/l-O = (o-O*l)/l by field_simp,abs_div,abs_of_pos hl,div_le_iff₀ hl]
  refine (abs_sub_le o N (O*l)).trans ?_
  linarith only [ho,hn,hap,hbp,mul_nonneg (mul_nonneg hb hm) hl.le]

include hR hy

private theorem estimate :
    |y-O| ≤ (0.00025 + 1.025/2^8 + 0.0000075*(κ+B))*A + 0.00000054*B*M := by
  have he := h.ratio ha hM hO hN hU
  have hA := (abs_nonneg _).trans hO
  have hl : 0 < l := by linarith only [h.range.1]
  have hm : 1/2^104 ≤ B*M := by
    linarith only [hM,mul_le_mul_of_nonneg_right h.hb (show 0 ≤ M by linarith only [hM])]
  have hn : |o/l| ≤ 1.08*A + 0.0000006*B*M := by
    linarith only [he,hm,abs_sub_abs_le_abs_sub (o/l) O,hO,hA,
      mul_le_mul_of_nonneg_right h.hu hA,mul_le_mul_of_nonneg_right h.hk' hA]
  have hr : |o*R-o/l| ≤ 3.1/2^24 * |o/l| := by
    rw [div_eq_mul_inv,← mul_sub,abs_mul,abs_mul,abs_of_pos (inv_pos.mpr hl)]
    linarith only [mul_le_mul_of_nonneg_left hR (abs_nonneg o)]
  have hmul : |y-o/l| ≤ 0.000001*A + 0.000000001*B*M := by
    refine (abs_sub_le y (o*R) (o/l)).trans ?_
    linarith only [hy,hr,abs_sub_abs_le_abs_sub (o*R) (o/l),hn,hm,hA]
  refine (abs_sub_le y (o/l) O).trans ?_
  linarith only [hmul,he,hm,hA,mul_nonneg h.hk hA,mul_le_mul_of_nonneg_right h.hb hA]

/-- So the quotient cannot overflow bf16. -/
theorem before_conversion : |y| ≤ 1.08*A + 0.0000006*B*M := by
  have hA := (abs_nonneg _).trans hO
  have hm : 0 ≤ B*M := mul_nonneg (by linarith only [h.hb]) (by linarith only [hM])
  linarith only [hm,h.estimate ha hM hO hN hU hR hy,abs_sub_abs_le_abs_sub y O,hO,hA,
    mul_le_mul_of_nonneg_right h.hu hA,mul_le_mul_of_nonneg_right h.hk' hA]

theorem finishO {out : ℝ} (hout : |out-y| ≤ max (|y|/2^8) (1/2^134)) :
    |out-O| ≤ (9/2^10 + (B+κ)/2^17)*A + 5*B/2^23*M + 1/2^134 := by
  have hA := (abs_nonneg _).trans hO
  have hm : 0 ≤ B*M := mul_nonneg (by linarith only [h.hb]) (by linarith only [hM])
  have hf := hout.trans (max_le_add_of_nonneg (by positivity) (by positivity))
  refine (abs_sub_le out y O).trans ?_
  linarith only [hf,h.before_conversion ha hM hO hN hU hR hy,h.estimate ha hM hO hN hU hR hy,hA,hm,
    mul_nonneg h.hk hA,mul_nonneg (show 0 ≤ B by linarith only [h.hb]) hA]
end
end Totals

/-! ## The maximum that is subtracted cancels in the mean, and is added back in the logarithm -/

variable {B n : Nat} {s v : Nat → ℝ} {κ M r l o O A L : ℝ}

private theorem shifted (hn : n ≤ 128*B) (s v : Nat → ℝ) (r : ℝ) :
    (∑ k ∈ range (128*B), mass n s r k*v k) =
      (∑ k ∈ range n, (2:ℝ)^(s k)*v k) / 2^r := by
  rw [← Finset.sum_subset (Finset.range_mono hn) (f := fun k => mass n s r k*v k)
    (fun k _ hk => by simp [mass,show ¬k < n from mt Finset.mem_range.mpr hk]),
    Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [mass,ite_eq_left (Finset.mem_range.mp hk),Real.rpow_sub (by norm_num)]
  ring

private theorem reference_mass (hu : κ ≤ 2^10)
    (hr : ∃ j < n, |r-s j| ≤ 80/2^24*κ) :
    0.996 ≤ (∑ k ∈ range n, (2:ℝ)^(s k)) / 2^r := by
  obtain ⟨j,hj,he⟩ := hr
  have h₀ : Real.log 2 ≤ 0.694 := by linarith [(abs_le.mp Real.log_two_near_10).2]
  have h₁ : -0.005 ≤ s j-r := by linarith [(abs_le.mp he).2]
  have h₂ := mul_le_mul_of_nonneg_left h₁ (Real.log_pos (by norm_num : (1:ℝ)<2)).le
  have h₃ : (2:ℝ)^(s j) ≤ ∑ k ∈ range n, (2:ℝ)^(s k) :=
    Finset.single_le_sum (f := fun k => (2:ℝ)^(s k)) (fun _ _ => by positivity) (Finset.mem_range.mpr hj)
  refine le_trans ?_ (div_le_div_of_nonneg_right h₃ (by positivity : (0:ℝ) ≤ 2^r))
  rw [← Real.rpow_sub (by norm_num),Real.rpow_def_of_pos (by norm_num)]
  linarith only [h₀,h₂,Real.add_one_le_exp (Real.log 2*(s j-r))]

/-- A weighted mean lies in the interval given by the mean of the
magnitudes, which in turn is at most any uniform bound. -/
theorem exact_range {w : Nat → ℝ} (hn : 0 < n) (hw : ∀ j < n, 0 < w j)
    (hv : ∀ j < n, |v j| ≤ M) :
    let Z := ∑ j ∈ range n, w j
    let A := (∑ j ∈ range n, w j * |v j|) / Z
    |(∑ j ∈ range n, w j * v j) / Z| ≤ A ∧ A ≤ M := by
  have hp : 0 < ∑ k ∈ range n, w k :=
    Finset.sum_pos (fun _ hk => hw _ (Finset.mem_range.mp hk)) ⟨0,Finset.mem_range.mpr hn⟩
  dsimp only
  constructor
  · rw [abs_div,abs_of_pos hp]
    refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans_eq ?_) hp.le
    exact Finset.sum_congr rfl fun j hj => by rw [abs_mul,abs_of_pos (hw _ (Finset.mem_range.mp hj))]
  · rw [div_le_iff₀ hp,mul_comm M,Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj => ?_
    have h := Finset.mem_range.mp hj
    exact mul_le_mul_of_nonneg_left (hv _ h) (hw _ h).le

theorem normalized (h : Steps n s v κ M B 0 r l o) (hn : n ≤ 128*B)
    (hb : B ≤ 8192) (hk : 0 ≤ κ) (hu : κ ≤ 2^10) (hm : 0 ≤ M)
    (hv : ∀ j < n, |v j| ≤ M) (hr : ∃ j < n, |r-s j| ≤ 80/2^24*κ)
    (hO : O = (∑ k ∈ range n, (2:ℝ)^(s k)*v k) / ∑ k ∈ range n, (2:ℝ)^(s k))
    (hA : A = (∑ k ∈ range n, (2:ℝ)^(s k)*|v k|) / ∑ k ∈ range n, (2:ℝ)^(s k))
    (hL : L = Real.log (∑ k ∈ range n, (2:ℝ)^(s k))) :
    ∃ W N U Z, Acc B M W N U l o ∧ Totals B κ W Z l ∧ (|O| ≤ A ∧ A ≤ M) ∧
      |N-O*Z| ≤ (0.000106+0.0000035*κ)*(A*Z) + 1/2^30*M ∧
      U ≤ 1.004*(A*Z) + 1/2^30*M ∧ L = Real.log 2*r + Real.log Z := by
  have hn' : 0 < n := by obtain ⟨j,hj,_⟩ := hr; omega
  have hp : 0 < ∑ k ∈ range n, (2:ℝ)^(s k) :=
    Finset.sum_pos (fun _ _ => by positivity) ⟨0,Finset.mem_range.mpr hn'⟩
  have hq : 0 < (2:ℝ)^r := by positivity
  obtain ⟨W,N,U,ha,hw,hc⟩ := h.invariant hb hk hu hm hv
  obtain ⟨hW,hN,hU⟩ := hc Transport.one
  have h₁ := shifted hn s (fun _ => 1) r
  simp only [mul_one] at h₁
  have cancel (v : Nat → ℝ) :
      (∑ k ∈ range n, (2:ℝ)^(s k)*v k) / 2^r =
        ((∑ k ∈ range n, (2:ℝ)^(s k)*v k) / ∑ k ∈ range n, (2:ℝ)^(s k)) *
          ((∑ k ∈ range n, (2:ℝ)^(s k)) / 2^r) := by
    rw [← mul_div_assoc,div_mul_cancel₀ _ hp.ne']
  simp only [add_zero,Nat.zero_add,one_mul,h₁,shifted hn s v r,shifted hn s (fun j => |v j|) r,
    cancel v,cancel (fun j => |v j|),← hO,← hA] at hW hN hU
  have hb' : (B:ℝ) ≤ 8192 := by exact_mod_cast hb
  have he : |O| ≤ A ∧ A ≤ M := by
    rw [hO,hA]
    exact exact_range hn' (w := fun k => (2:ℝ)^(s k)) (fun _ _ => by positivity) hv
  have ht := mul_le_mul_of_nonneg_right
    (show (128*B:ℝ)/2^50 ≤ 1/2^30 by linarith only [hb']) hm
  refine ⟨W,N,U,_,ha,⟨?_,hb',hk,hu,reference_mass hu hr,?_,?_,?_⟩,he,?_,?_,?_⟩
  · exact_mod_cast (by omega : 1 ≤ B)
  · linarith only [hw,hb']
  · linarith only [hW,hb']
  · linarith only [ha.sum,hb']
  · exact hN.trans (add_le_add_right ht _)
  · have hz := mul_nonneg ((abs_nonneg _).trans he.1) (div_pos hp hq).le
    linarith only [(abs_le.mp hU).2,ht,hz,mul_le_mul_of_nonneg_right hu hz]
  · rw [hL,Real.log_div hp.ne' hq.ne',Real.log_rpow (by norm_num)]
    ring


/-- **The whole row**, from the numbers after its last block to both results. `r` is the exponent of the maximum kept. -/
theorem row_bound {n B : Nat} {s v : Nat → ℝ} {κ M r l o O A L : ℝ}
    (h : Steps n s v κ M B 0 r l o) (hn : n ≤ 128*B)
    (hb : B ≤ 8192) (hk : 0 ≤ κ) (hu : κ ≤ 2^10) (hM : 1/2^104 ≤ M)
    (hm' : M ≤ 2^15) (hv : ∀ j < n, |v j| ≤ M) (hrκ : |r| ≤ κ)
    (hr : ∃ j < n, |r-s j| ≤ 80/2^24*κ)
    (hO : O = (∑ k ∈ range n, (2:ℝ)^(s k)*v k) / ∑ k ∈ range n, (2:ℝ)^(s k))
    (hA : A = (∑ k ∈ range n, (2:ℝ)^(s k)*|v k|) / ∑ k ∈ range n, (2:ℝ)^(s k))
    (hL : L = Real.log (∑ k ∈ range n, (2:ℝ)^(s k))) :
    (1/2 ≤ l ∧ l ≤ 2^29) ∧
    (∀ {g y a k out : ℝ}, |g - Real.logb 2 l| ≤ 29*(5/2^24+4/2^48)+1/2^125 →
      |y - r| ≤ |r|/2^24 + 1/2^150 → |a-(y+g)| ≤ |y+g|/2^24 + 1/2^150 →
      |k-Real.log 2| ≤ 0.05/2^24 * Real.log 2 → |out-a*k| ≤ |a*k|/2^24 + 1/2^150 →
      |out-L| ≤ 1/2^13 + B/2^19 + κ/2^18 + |L|/2^22) ∧
    (∀ {R y : ℝ}, |R-l⁻¹| ≤ 3.1/2^24*l⁻¹ → |y-o*R| ≤ |o*R|/2^24 + 1/2^150 →
      |y| ≤ 65504 ∧ ∀ {out : ℝ}, |out-y| ≤ max (|y|/2^8) (1/2^134) →
        |out-O| ≤ (9/2^10 + (B+κ)/2^17)*A + 5*B/2^23*M + 1/2^134) := by
  have hm₀ : 0 ≤ M := by linarith
  obtain ⟨W,N,U,Z,ha,ht,ho,hN,hU,hL'⟩ := normalized h hn hb hk hu hm₀ hv hr hO hA hL
  refine ⟨ht.range,fun hg hy ha hk he => ht.finishL hrκ hg hy ha hk he hL',fun hR hy => ⟨?_,ht.finishO ha hM ho.1 hN hU hR hy⟩⟩
  linarith only [ht.before_conversion ha hM ho.1 hN hU hR hy,ho.2,hm',mul_le_mul_of_nonneg_right ht.hu hm₀]
end Lachesis.FA4Causal.Near
