import Proofs.FA4.Output.Statement

/-!
# The two accumulators of an online row

W, N and U sum 1, V and |V| against the computed single-precision
probabilities and rescale factors, without rounding the sums. A block
adds w, n and u. After storage conversion these are t, m and x.
Only the absolute rounding floors use the column bound M. The two
bounds on the D15 window charge are used at the two scales of the
final conversion.
-/

namespace Lachesis.FA4.Out.Online

variable {δ : Precision} {z M W N U l o a w n u t m x l' o' C : ℝ}

/-- Errors after z blocks. The operation counts used below are path
lengths (20 for the sum, 8 MMA instructions and one rescale for PV).
The minimum bounds the cost of subnormal V operands. -/
structure Acc (δ : Precision) (z M W N U l o : ℝ) : Prop where
  weight : 0 ≤ W
  mass : 0 ≤ U ∧ U ≤ W*M
  nonneg : 0 ≤ l
  sum : |l-W| ≤ 22*z/2^24*W + z/2^132
  size : |o| ≤ (1 + δ.unit + 2*z/2^24)*U + 65*z/2^24*M + z/2^149
  output : |o-N| ≤ (δ.unit + 90*z/2^24)*U + (8/2^24 + 128*δ.absolute)*z*M +
    min (17*δ.absolute/2^14*W) (17/2^15*U) + δ.absolute*z/2^28 + z/2^140

theorem Acc.zero (δ : Precision) (hz : 0 ≤ z) (hm : 0 ≤ M) :
    Acc δ z M 0 0 0 0 0 := by
  have hδ := δ.nonneg
  constructor <;> try simp only [mul_zero,zero_mul,sub_self,abs_zero,zero_add,add_zero,min_self]
  all_goals
    first | positivity | exact ⟨le_rfl,le_rfl⟩

private theorem sum_step (h : Acc δ z M W N U l o) (hz : 0 ≤ z) (hu : z+1 ≤ 8192)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hw : 0 ≤ w)
    (hl : |l'-(a*l+w)| ≤ 21/2^24*(a*l+w) + 1/2^138) :
    |l'-(a*W+w)| ≤ 22*(z+1)/2^24*(a*W+w) + (z+1)/2^132 := by
  have h₀ := mul_le_mul_of_nonneg_left h.sum ha
  have h₁ : |a*l-a*W| ≤ 22*z/2^24*(a*W) + z/2^132 := by
    rw [← mul_sub,abs_mul,abs_of_nonneg ha]
    linarith only [h₀,mul_le_of_le_one_left hz ha']
  have hw' := mul_nonneg ha h.weight
  have h₂ := mul_le_mul_of_nonneg_right hu hw'
  have h₃ := mul_nonneg hz hw
  have h₄ := abs_sub_le l' (a*l+w) (a*W+w)
  rw [add_sub_add_right_eq_sub] at h₄
  linarith only [h₁,h₂,h₃,h₄,hl,(abs_le.mp h₁).2,hu,hw,hw']

/-- The rescale is rounded before the current block is added. The
magnitude bound from the previous block already includes its own
probability conversions, with one rounding floor per input. -/
private theorem rescaled (h : Acc δ z M W N U l o) (hz : 0 ≤ z) (hu : z+1 ≤ 8192)
    (hM : 0 ≤ M) (ha : 0 ≤ a) (ha' : a ≤ 1) (hu' : 0 ≤ u)
    (hx : x ≤ (1+δ.unit)*u + 64/2^24*M)
    (hc : |C-a*o| ≤ |a*o|/2^24 + 1/2^150) :
    |C|+x ≤ (1+δ.unit+2*(z+1)/2^24)*(a*U+u) + 65*(z+1)/2^24*M + (z+1)/2^149 ∧
    |a*o| ≤ 1.005*(a*U) + 65/2^24*8192*M + 8192/2^149 := by
  have h₀ : |a*o| ≤ (1+δ.unit+2*z/2^24)*(a*U) + 65*z/2^24*M + z/2^149 := by
    rw [abs_mul,abs_of_nonneg ha]
    linarith only [mul_le_mul_of_nonneg_left h.size ha,mul_le_of_le_one_left hz ha',
      mul_le_of_le_one_left (mul_nonneg hz hM) ha']
  have hv := mul_nonneg ha h.mass.1
  have h₁ : |a*o| ≤ 1.005*(a*U) + 65/2^24*8192*M + 8192/2^149 := by
    linarith only [h₀,hv,hu,hM,mul_le_mul_of_nonneg_right δ.upper hv,mul_le_mul_of_nonneg_right hu hv,mul_le_mul_of_nonneg_right hu hM]
  refine ⟨?_,h₁⟩
  linarith only [h₀,h₁,hv,hM,hu',mul_nonneg hz hu',hc,abs_sub_abs_le_abs_sub C (a*o),hx]

private theorem output_step (h : Acc δ z M W N U l o) (hz : 0 ≤ z)
    (hM : 0 ≤ M) (ha : 0 ≤ a) (ha' : a ≤ 1) (hw : 0 ≤ w) (hu : 0 ≤ u)
    (ht : t ≤ (1+δ.unit)*w + 64/2^24)
    (hx : x ≤ (1+δ.unit)*u + 64/2^24*M)
    (hn : |m-n| ≤ δ.unit*u + 128*δ.absolute*M)
    (hc : |C-a*o| ≤ |a*o|/2^24 + 1/2^150)
    (hp : |o'-(C+m)| ≤ 80/2^24*(|C|+x) + min (δ.absolute*t/2^10) (x/2^11) + 8/2^25*M)
    (hs : |C|+x ≤ 1.005*(a*U+u) + 65/2^24*8192*M + 8192/2^149)
    (ho : |a*o| ≤ 1.005*(a*U) + 65/2^24*8192*M + 8192/2^149) :
    |o'-(a*N+n)| ≤ (δ.unit+90*(z+1)/2^24)*(a*U+u) + (8/2^24 + 128*δ.absolute)*(z+1)*M +
      min (17*δ.absolute/2^14*(a*W+w)) (17/2^15*(a*U+u)) + δ.absolute*(z+1)/2^28 + (z+1)/2^140 := by
  have h₀ : |a*o-a*N| ≤ (δ.unit+90*z/2^24)*(a*U) + (8/2^24 + 128*δ.absolute)*z*M +
      a*min (17*δ.absolute/2^14*W) (17/2^15*U) + δ.absolute*z/2^28 + z/2^140 := by
    rw [← mul_sub,abs_mul,abs_of_nonneg ha]
    linarith only [mul_le_mul_of_nonneg_left h.output ha,mul_le_of_le_one_left hz ha',
      mul_le_of_le_one_left (mul_nonneg δ.nonneg hz) ha',
      mul_le_of_le_one_left (mul_nonneg (mul_nonneg δ.nonneg hz) hM) ha',
      mul_le_of_le_one_left (mul_nonneg hz hM) ha']
  have h₁ : |o'-(a*N+n)| ≤ |o'-(C+m)| + |C-a*o| + |a*o-a*N| + |m-n| := by
    rw [show o'-(a*N+n) = (o'-(C+m))+(C-a*o)+(a*o-a*N)+(m-n) by ring]
    exact le_trans (abs_add_le _ _) (by
      gcongr
      exact le_trans (abs_add_le _ _) (add_le_add_left (abs_add_le _ _) _))
  have h₂ : a*min (17*δ.absolute/2^14*W) (17/2^15*U) + min (δ.absolute*t/2^10) (x/2^11) ≤
      min (17*δ.absolute/2^14*(a*W+w)) (17/2^15*(a*U+u)) + δ.absolute/2^28 + 1/2^29*M := by
    rw [← sub_le_iff_le_add,← sub_le_iff_le_add]
    apply le_min
    · have ht' := mul_le_mul_of_nonneg_left ht δ.nonneg
      have hw' := mul_nonneg δ.nonneg hw
      linarith only [ht',hw',hM,mul_le_mul_of_nonneg_right δ.upper hw',min_le_left (δ.absolute*t/2^10) (x/2^11),
        mul_le_mul_of_nonneg_left (min_le_left (17*δ.absolute/2^14*W) (17/2^15*U)) ha]
    · linarith only [hx,hu,δ.nonneg,mul_le_mul_of_nonneg_right δ.upper hu,min_le_right (δ.absolute*t/2^10) (x/2^11),
        mul_le_mul_of_nonneg_left (min_le_right (17*δ.absolute/2^14*W) (17/2^15*U)) ha]
  linarith only [h₀,h₁,h₂,mul_nonneg ha h.mass.1,hu,mul_nonneg hz hu,hM,hn,hc,hp,hs,ho]

theorem Acc.step (h : Acc δ z M W N U l o) (hz : 0 ≤ z) (hu : z+1 ≤ 8192)
    (hM : 0 ≤ M) (ha : 0 ≤ a) (ha' : a ≤ 1) (hw : 0 ≤ w) (hv : 0 ≤ u ∧ u ≤ w*M)
    (ht : t ≤ (1+δ.unit)*w + 64/2^24)
    (hx : x ≤ (1+δ.unit)*u + 64/2^24*M)
    (hn : |m-n| ≤ δ.unit*u + 128*δ.absolute*M)
    (hl' : 0 ≤ l') (hl : |l'-(a*l+w)| ≤ 21/2^24*(a*l+w) + 1/2^138)
    (hc : |C-a*o| ≤ |a*o|/2^24 + 1/2^150) (hm : |o'| ≤ |C|+x)
    (hp : |o'-(C+m)| ≤ 80/2^24*(|C|+x) + min (δ.absolute*t/2^10) (x/2^11) + 8/2^25*M) :
    Acc δ (z+1) M (a*W+w) (a*N+n) (a*U+u) l' o' := by
  have hw' := add_nonneg (mul_nonneg ha h.weight) hw
  have hv' := add_nonneg (mul_nonneg ha h.mass.1) hv.1
  obtain ⟨hs,ho⟩ := rescaled h hz hu hM ha ha' hv.1 hx hc
  refine ⟨hw',⟨hv',?_⟩,hl',sum_step h hz hu ha ha' hw hl,hm.trans hs,
    output_step h hz hM ha ha' hw hv.1 ht hx hn hc hp ?_ ho⟩
  · linarith only [hv.2,mul_le_mul_of_nonneg_left h.mass.2 ha]
  · linarith only [hs,hv',hu,mul_le_mul_of_nonneg_right δ.upper hv',mul_le_mul_of_nonneg_right hu hv',mul_le_mul_of_nonneg_right hu hM]

#print axioms Acc.step

end Lachesis.FA4.Out.Online
