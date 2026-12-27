import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.MeasureTheory.Function.L2Space

/-! # Mean attention error from random errors in stored rows

Fix any query and cache, however they depend on each other. The dither
proofs derive the noise laws from the sampled bytes. Each logit error
(the scaled query dotted with a key error) is sub-Gaussian with proxy sᵢ².
Each value error has mean zero, second moment at most tᵢ² and is independent
of its own logit error. Testing against all directions avoids requiring a
complete value space.

The numerator uses only pairwise independence between positions.
Mutually independent logits give a sharper inverse denominator estimate.
For shared masks, Inverse.lean proves a bound using pairs alone.
-/

open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace NNReal

namespace SealKV

variable {ι Ω E : Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Reweight by the logit errors and read the perturbed values. -/
noncomputable def noisyAttention (p : ι → ℝ) (v : ι → E) (ξ : ι → Ω → ℝ) (e : ι → Ω → E)
    (ω : Ω) : E :=
  (∑ i, p i * exp (ξ i ω))⁻¹ • ∑ i, (p i * exp (ξ i ω)) • (v i + e i ω)

/-- With softmax weights this just adds the errors to the logits.
Any attention scale can be included in the query. -/
theorem noisyAttention_softmax {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
    [Nonempty ι] (q : Q) (k : ι → Q) (v : ι → E) (ξ : ι → Ω → ℝ) (e : ι → Ω → E) (ω : Ω) :
    let softmax := fun (x : ι → ℝ) i => exp (x i) / ∑ j, exp (x j)
    noisyAttention (softmax (fun i => ⟪q, k i⟫)) v ξ e ω =
      ∑ i, softmax (fun j => ⟪q, k j⟫ + ξ j ω) i • (v i + e i ω) := by
  intro softmax
  have hz : (∑ j, exp ⟪q, k j⟫) ≠ 0 :=
    (Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty).ne'
  unfold noisyAttention softmax
  simp_rw [div_mul_eq_mul_div, ← exp_add, ← Finset.sum_div, Finset.smul_sum, smul_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [inv_div, div_mul_div_comm, mul_comm _ (∑ j, exp ⟪q, k j⟫), mul_div_mul_left _ _ hz]

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable [MeasurableSpace E] [BorelSpace E]

/-- Fubini for two independent rows. Only scalar integrals are needed. -/
private theorem cross {X Y : Ω → E} {x y : E} (h : IndepFun X Y μ)
    (a : AEStronglyMeasurable X μ) (b : AEStronglyMeasurable Y μ)
    (hx : ∀ z, (∫ ω, ⟪z, X ω⟫ ∂μ) = ⟪z, x⟫)
    (hy : ∀ z, (∫ ω, ⟪z, Y ω⟫ ∂μ) = ⟪z, y⟫)
    (hi : Integrable (fun ω => ⟪X ω, Y ω⟫) μ) :
    (∫ ω, ⟪X ω, Y ω⟫ ∂μ) = ⟪x, y⟫ := by
  have hp := h.map_prod_eq_prod_map_map a.aemeasurable b.aemeasurable
  have hm : AEStronglyMeasurable (fun p : E × E => ⟪p.1, p.2⟫)
      (μ.map (fun ω => (X ω, Y ω))) := by
    rw [hp]
    exact a.aestronglyMeasurable_id_map.comp_fst.inner b.aestronglyMeasurable_id_map.comp_snd
  have hm' := a.aemeasurable.prodMk b.aemeasurable
  have hf := (integrable_map_measure hm hm').mpr hi
  rw [← integral_map hm' hm, hp]
  rw [hp] at hf
  rw [integral_prod _ hf]
  have hY' (z : E) : (∫ w, ⟪z, w⟫ ∂μ.map Y) = ⟪z, y⟫ :=
    (integral_map (f := fun w => ⟪z, w⟫) b.aemeasurable (by fun_prop)).trans (hy z)
  simp_rw [hY', real_inner_comm y]
  exact (integral_map (f := fun w => ⟪y, w⟫) a.aemeasurable (by fun_prop)).trans (hx y)

/-- In the second moment only the diagonal differs from the square of the mean. -/
theorem sum_sq {X : ι → Ω → E} {m : ι → E} (hX : ∀ i, MemLp (X i) 2 μ)
    (hind : Pairwise fun i j => IndepFun (X i) (X j) μ)
    (hm : ∀ i z, (∫ ω, ⟪z, X i ω⟫ ∂μ) = ⟪z, m i⟫) :
    (∫ ω, ‖∑ i, X i ω‖ ^ 2 ∂μ) =
      ‖∑ i, m i‖ ^ 2 + ∑ i, ((∫ ω, ‖X i ω‖ ^ 2 ∂μ) - ‖m i‖ ^ 2) := by
  have hi (i j : ι) : Integrable (fun ω => ⟪X i ω, X j ω⟫) μ := by
    refine ((hX i).norm.integrable_mul (hX j).norm).mono
      ((hX i).aestronglyMeasurable.inner (hX j).aestronglyMeasurable) (.of_forall fun ω => ?_)
    rw [Pi.mul_apply, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact norm_inner_le_norm _ _
  rw [← sub_eq_iff_eq_add', ← real_inner_self_eq_norm_sq (∑ i, m i)]
  simp_rw [← real_inner_self_eq_norm_sq, sum_inner, inner_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j)),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j), ← Finset.sum_sub_distrib]
  exact Finset.sum_eq_single_of_mem i (Finset.mem_univ _) fun j _ h =>
    sub_eq_zero.mpr (cross (hind h.symm) (hX i).aestronglyMeasurable (hX j).aestronglyMeasurable
      (hm i) (hm j) (hi i j))

/-- The MGF bound itself forces a zero mean, by tangency at zero. -/
private theorem exp_mean {X : Ω → ℝ} {c : ℝ≥0} (h : HasSubgaussianMGF X c μ) :
    (∫ ω, exp (X ω) ∂μ) ∈ Set.Icc 1 (exp (c / 2)) := by
  have hmin : IsLocalMin (fun r => exp (c * r ^ 2 / 2) - mgf X μ r) 0 := by
    refine Filter.Eventually.of_forall fun r => ?_
    simpa [mgf_zero] using h.mgf_le r
  have hd := hasDerivAt_mgf (X := X) (μ := μ) (t := 0) (by simp [h.integrableExpSet_eq_univ])
  have h₀ : (∫ ω, X ω ∂μ) = 0 := by
    simpa using hmin.hasDerivAt_eq_zero
      (((((hasDerivAt_id' (0 : ℝ)).pow 2).const_mul (c : ℝ)).div_const 2).exp.sub hd)
  constructor
  · have hi : Integrable (fun ω => exp (X ω)) μ := by simpa using h.integrable_exp_mul 1
    have hle := integral_mono (h.integrable.add (integrable_const 1)) hi
      (fun ω => add_one_le_exp (X ω))
    rw [integral_add' h.integrable (integrable_const 1)] at hle
    simpa [h₀] using hle
  · simpa [mgf] using h.mgf_le 1

omit [IsProbabilityMeasure μ] in
theorem exp_sq {X : Ω → ℝ} {c : ℝ≥0} (h : HasSubgaussianMGF X c μ) :
    (∫ ω, exp (X ω) ^ 2 ∂μ) ≤ exp (2 * c) := by
  have hb := h.mgf_le 2
  rw [show (c : ℝ) * 2 ^ 2 / 2 = 2 * c by ring] at hb
  simpa only [mgf, two_mul, exp_add, sq] using hb

omit [MeasurableSpace E] [BorelSpace E] in
private theorem shifted_sq {e : Ω → E} (u : E) (he : MemLp e 2 μ)
    (h₀ : ∀ z, (∫ ω, ⟪z, e ω⟫ ∂μ) = 0) :
    (∫ ω, ‖u + e ω‖ ^ 2 ∂μ) = ‖u‖ ^ 2 + ∫ ω, ‖e ω‖ ^ 2 ∂μ := by
  have hi := ((he.integrable (by norm_num)).const_inner (𝕜 := ℝ) u).const_mul 2
  simp_rw [norm_add_sq_real]
  rw [integral_add ((integrable_const (‖u‖ ^ 2)).fun_add hi) he.norm.integrable_sq,
    integral_add (integrable_const _) hi, integral_const_mul, h₀]
  simp

/-- The mean and variance contribution of a single row. -/
theorem row {ξ : Ω → ℝ} {e : Ω → E} {c : ℝ≥0} {t : ℝ} (p : ℝ) (u : E)
    (hξ : HasSubgaussianMGF ξ c μ) (he : MemLp e 2 μ) (hind : IndepFun ξ e μ)
    (h₀ : ∀ z, (∫ ω, ⟪z, e ω⟫ ∂μ) = 0) (ht : (∫ ω, ‖e ω‖ ^ 2 ∂μ) ≤ t ^ 2) :
    let X := fun ω => (p * exp (ξ ω)) • (u + e ω)
    let m := (p * ∫ ω, exp (ξ ω) ∂μ) • u
    MemLp X 2 μ ∧ (∀ z, (∫ ω, ⟪z, X ω⟫ ∂μ) = ⟪z, m⟫) ∧
      (∫ ω, ‖X ω‖ ^ 2 ∂μ) - ‖m‖ ^ 2 ≤
        p ^ 2 * ((exp (2 * c) - 1) * ‖u‖ ^ 2 + exp (2 * c) * t ^ 2) := by
  intro X m
  have hw : MemLp (fun ω => exp (ξ ω)) 2 μ := by
    simpa using hξ.memLp_exp_mul 1 2
  have hv : MemLp (fun ω => u + e ω) 2 μ := (memLp_const u).add he
  have h2 : IndepFun (fun ω => (p * exp (ξ ω)) ^ 2) (fun ω => ‖u + e ω‖ ^ 2) μ :=
    hind.comp (φ := fun x => (p * exp x) ^ 2) (ψ := fun y => ‖u + y‖ ^ 2)
      (by fun_prop) (by fun_prop)
  have hi := (hw.const_mul p).integrable_sq
  have hj := hv.norm.integrable_sq
  have hn (ω) : ‖X ω‖ ^ 2 = (p * exp (ξ ω)) ^ 2 * ‖u + e ω‖ ^ 2 := by
    unfold X
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  refine ⟨(memLp_two_iff_integrable_sq_norm
    ((hw.const_mul p).aestronglyMeasurable.smul hv.aestronglyMeasurable)).mpr ?_, ?_, ?_⟩
  · change Integrable (fun ω => ‖X ω‖ ^ 2) μ
    simp_rw [hn]
    exact h2.integrable_mul hi hj
  · intro z
    dsimp only [X, m]
    simp_rw [real_inner_smul_right]
    rw [hind.integral_fun_comp_mul_comp (f := fun x => p * exp x) (g := fun y => ⟪z, u + y⟫)
      hξ.aemeasurable he.aemeasurable (by fun_prop)
      (Continuous.measurable (by fun_prop)).aestronglyMeasurable, integral_const_mul]
    simp_rw [inner_add_right]
    have hz := (he.integrable (by norm_num)).const_inner (𝕜 := ℝ) z
    rw [integral_add (integrable_const ⟪z, u⟫) hz, h₀]
    simp
  · simp_rw [hn]
    rw [h2.integral_fun_mul_eq_mul_integral hi.1 hj.1, shifted_sq u he h₀]
    dsimp only [m]
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_pow]
    simp_rw [mul_pow, integral_const_mul]
    have hl := (exp_mean hξ).1
    calc
      _ ≤ p ^ 2 * exp (2 * c) * (‖u‖ ^ 2 + t ^ 2) - p ^ 2 * 1 ^ 2 * ‖u‖ ^ 2 := by
        have := integral_nonneg (μ := μ) (fun ω => sq_nonneg ‖e ω‖)
        gcongr
        exact exp_sq hξ
      _ = _ := by ring

omit [MeasurableSpace E] [BorelSpace E] [IsProbabilityMeasure μ] in
/-- Bound the inverse denominator by the exponential of the negative average
logit error, then apply Cauchy–Schwarz. The numerator may depend on every logit. -/
private theorem normalize {L D : Ω → ℝ} {F : ℝ} {N : Ω → E}
    (hf : MemLp (fun ω => exp (-L ω)) 2 μ)
    (hF : √(∫ ω, exp (-L ω) ^ 2 ∂μ) ≤ F) (hN : MemLp N 2 μ)
    (hd : AEStronglyMeasurable D μ) (hD : ∀ ω, exp (L ω) ≤ D ω) :
    Integrable (fun ω => (D ω)⁻¹ • N ω) μ ∧
      (∫ ω, ‖(D ω)⁻¹ • N ω‖ ∂μ) ≤ F * √(∫ ω, ‖N ω‖ ^ 2 ∂μ) := by
  have hg := hf.integrable_mul hN.norm
  have h (ω) : ‖(D ω)⁻¹ • N ω‖ ≤ exp (-L ω) * ‖N ω‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ((exp_pos _).le.trans (hD ω))), exp_neg]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ (exp_pos _) (hD ω)) (norm_nonneg _)
  have hi := hg.mono' (hd.inv₀.smul hN.aestronglyMeasurable) (.of_forall h)
  refine ⟨hi, (integral_mono hi.norm hg h).trans ?_⟩
  have hcs : (∫ ω, exp (-L ω) * ‖N ω‖ ∂μ) ≤
      √(∫ ω, exp (-L ω) ^ 2 ∂μ) * √(∫ ω, ‖N ω‖ ^ 2 ∂μ) := by
    simpa only [Real.rpow_two, Real.sqrt_eq_rpow] using
      integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) (f := fun ω => exp (-L ω))
        (g := fun ω => ‖N ω‖) Real.HolderConjugate.two_two
        (.of_forall fun _ => (exp_pos _).le) (.of_forall fun _ => norm_nonneg _)
        (by simpa using hf) (by simpa using hN.norm)
  exact hcs.trans (mul_le_mul_of_nonneg_right hF (sqrt_nonneg _))

variable {p : ι → ℝ} {ξ : ι → Ω → ℝ} {e : ι → Ω → E}
  {s t : ι → ℝ≥0}

omit [MeasurableSpace E] [BorelSpace E] in
/-- The displacements have weighted sum zero. Thus we can subtract any one
constant from all the exponential means, for instance the midpoint of their range. -/
private theorem bias_le (hp : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1) (v : ι → E)
    (r b : ι → ℝ) (a : ℝ) (hb : ∀ i, |r i - a| ≤ b i) :
    let y := ∑ i, p i • v i
    ‖∑ i, (p i * r i) • (v i - y)‖ ≤ ∑ i, p i * b i * ‖v i - y‖ := by
  intro y
  have h₀ : ∑ i, p i • (v i - y) = 0 := by
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hp₁, one_smul]
    exact sub_self _
  rw [← sub_zero (∑ i, (p i * r i) • (v i - y)), ← smul_zero a (A := E), ← h₀,
    Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← mul_smul, ← sub_smul, mul_comm a, ← mul_sub, norm_smul, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (hp i)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb i) (hp i)) (norm_nonneg _)

variable (hp : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1)
  (hξ : ∀ i, HasSubgaussianMGF (ξ i) (s i ^ 2) μ) (hind : iIndepFun ξ μ)
  (hrows : Pairwise fun i j =>
    IndepFun (fun ω => (ξ i ω, e i ω)) (fun ω => (ξ j ω, e j ω)) μ)
  (hke : ∀ i, IndepFun (ξ i) (e i) μ)
  (he : ∀ i, MemLp (e i) 2 μ)
  (h₀ : ∀ i z, (∫ ω, ⟪z, e i ω⟫ ∂μ) = 0)
  (ht : ∀ i, (∫ ω, ‖e i ω‖ ^ 2 ∂μ) ≤ (t i : ℝ) ^ 2)

/-- Cauchy–Schwarz needs only this control of the inverse denominator.
The weighted logit shift gives an upper bound by Jensen. -/
def InverseBound (p : ι → ℝ) (ξ : ι → Ω → ℝ) (μ : Measure Ω) (F : ℝ) : Prop :=
  MemLp (fun ω => exp (-(∑ i, p i * ξ i ω))) 2 μ ∧
    √(∫ ω, exp (-(∑ i, p i * ξ i ω)) ^ 2 ∂μ) ≤ F

omit [IsProbabilityMeasure μ] in
include hξ hind in
theorem independent_factor (p : ι → ℝ) :
    InverseBound p ξ μ (exp (∑ i, p i ^ 2 * (s i : ℝ) ^ 2)) := by
  let L := fun ω => ∑ i, p i * ξ i ω
  let c : ℝ≥0 := ∑ i, (⟨p i ^ 2, sq_nonneg (p i)⟩ * s i ^ 2 : ℝ≥0)
  have hL : HasSubgaussianMGF L c μ :=
    HasSubgaussianMGF.sum_of_iIndepFun
      (hind.comp (γ := fun _ => ℝ) (fun i x => p i * x) (by fun_prop))
      (fun i _ => (hξ i).const_mul (p i))
  have hc : (c : ℝ) = ∑ i, p i ^ 2 * (s i : ℝ) ^ 2 := by
    unfold c
    rw [NNReal.coe_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change p i ^ 2 * ((s i ^ 2 : ℝ≥0) : ℝ) = _
    rw [NNReal.coe_pow]
  refine ⟨by simpa [L] using hL.memLp_exp_mul (-1) 2, ?_⟩
  simpa only [Pi.neg_apply, L, two_mul, exp_add, ← sq, sqrt_sq (exp_pos _).le, hc] using
    sqrt_le_sqrt (exp_sq hL.neg)

include hp hp₁ hξ hrows hke he h₀ ht

private theorem noise {F : ℝ} (hF : InverseBound p ξ μ F) (v : ι → E) :
    let y := ∑ i, p i • v i
    let u := fun i => v i - y
    Integrable (fun ω => noisyAttention p v ξ e ω - y) μ ∧
    ∀ (a : ℝ) (b : ι → ℝ), (∀ i, |(∫ ω, exp (ξ i ω) ∂μ) - a| ≤ b i) →
    (∫ ω, ‖noisyAttention p v ξ e ω - y‖ ∂μ) ≤
      F *
        √((∑ i, p i * b i * ‖u i‖) ^ 2 +
          ∑ i, p i ^ 2 * ((exp (2 * (s i : ℝ) ^ 2) - 1) * ‖u i‖ ^ 2 +
            exp (2 * (s i : ℝ) ^ 2) * (t i : ℝ) ^ 2)) := by
  intro y u
  let D := fun ω => ∑ i, p i * exp (ξ i ω)
  let L := fun ω => ∑ i, p i * ξ i ω
  have hd : AEStronglyMeasurable D μ := by
    refine (integrable_finsetSum _ fun i _ => Integrable.const_mul ?_ (p i)).1
    simpa using (hξ i).integrable_exp_mul 1
  have hD (ω) : exp (L ω) ≤ D ω :=
    convexOn_exp.map_sum_le (p := fun i => ξ i ω) (fun i _ => hp i) hp₁
      (fun _ _ => Set.mem_univ _)
  let X := fun i ω => (p i * exp (ξ i ω)) • (u i + e i ω)
  let m := fun i => (p i * ∫ ω, exp (ξ i ω) ∂μ) • u i
  have hr (i) := row (p i) (u i) (hξ i) (he i) (hke i) (h₀ i) (ht i)
  have hX (i) : MemLp (X i) 2 μ := (hr i).1
  have hpair : Pairwise fun i j => IndepFun (X i) (X j) μ := by
    let f := fun i (z : ℝ × E) => (p i * exp z.1) • (u i + z.2)
    have hf (i) : Measurable (f i) := (show Continuous (f i) by unfold f; fun_prop).measurable
    exact fun i j hij => (hrows hij).comp (hf i) (hf j)
  have center (ω) : noisyAttention p v ξ e ω - y = (D ω)⁻¹ • ∑ i, X i ω := by
    have hpos := (exp_pos _).trans_le (hD ω)
    have hsub (i) : u i + e i ω = (v i + e i ω) - y := sub_add_eq_add_sub _ _ _
    unfold X
    simp_rw [hsub, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
    rw [smul_sub, inv_smul_smul₀ hpos.ne']
    rfl
  simp_rw [center]
  have hN := memLp_finsetSum Finset.univ (fun i _ => hX i)
  obtain ⟨hi, hbound⟩ := normalize hF.1 hF.2 hN hd hD
  refine ⟨hi, fun a b hb => hbound.trans ?_⟩
  rw [sum_sq (m := m) hX hpair (fun i => (hr i).2.1)]
  refine mul_le_mul_of_nonneg_left (sqrt_le_sqrt (add_le_add ?_ ?_)) ((sqrt_nonneg _).trans hF.2)
  · exact pow_le_pow_left₀ (norm_nonneg _) (bias_le hp hp₁ v _ b a hb) 2
  · refine Finset.sum_le_sum fun i _ => ?_
    simpa only [NNReal.coe_pow] using (hr i).2.2

/-- One numerator bound for both sources of randomness. -/
theorem noisyAttention_of_inverse {F : ℝ} (hF : InverseBound p ξ μ F) (v : ι → E) :
    let y := ∑ i, p i • v i
    let u := fun i => v i - y
    (∫ ω, ‖noisyAttention p v ξ e ω - y‖ ∂μ) ≤
      F *
        √((∑ i, p i * (exp ((s i : ℝ) ^ 2 / 2) - 1) * ‖u i‖) ^ 2 +
          ∑ i, p i ^ 2 * ((exp (2 * (s i : ℝ) ^ 2) - 1) * ‖u i‖ ^ 2 +
            exp (2 * (s i : ℝ) ^ 2) * (t i : ℝ) ^ 2)) := by
  refine (noise hp hp₁ hξ hrows hke he h₀ ht hF v).2 1
    (fun i => exp ((s i : ℝ) ^ 2 / 2) - 1) (fun i => ?_)
  obtain ⟨hl, hu⟩ := exp_mean (hξ i)
  rw [abs_of_nonneg (sub_nonneg.mpr hl)]
  simpa only [NNReal.coe_pow] using sub_le_sub hu (le_refl (1 : ℝ))

include hind

/-- The row-specific bound of T2063, part 2. Use zero errors for unsealed rows. -/
theorem noisyAttention_error_le (v : ι → E) :
    let y := ∑ i, p i • v i
    let u := fun i => v i - y
    (∫ ω, ‖noisyAttention p v ξ e ω - y‖ ∂μ) ≤
      exp (∑ i, p i ^ 2 * (s i : ℝ) ^ 2) *
        √((∑ i, p i * (exp ((s i : ℝ) ^ 2 / 2) - 1) * ‖u i‖) ^ 2 +
          ∑ i, p i ^ 2 * ((exp (2 * (s i : ℝ) ^ 2) - 1) * ‖u i‖ ^ 2 +
            exp (2 * (s i : ℝ) ^ 2) * (t i : ℝ) ^ 2)) := by
  exact noisyAttention_of_inverse hp hp₁ hξ hrows hke he h₀ ht (independent_factor hξ hind p) v

/-- With common upper bounds, the fluctuations in the bound scale as √P,
where 1/P is the effective number of tokens read. The bias term can persist
even for diffuse attention. Centering the exponential means at the midpoint
halves the bias bound compared with direct substitution. -/
theorem noisyAttention_uniform_le (v : ι → E) {S T D : ℝ}
    (hS : ∀ i, (s i : ℝ) ≤ S) (hT : ∀ i, (t i : ℝ) ≤ T)
    (hD : ∀ i, ‖v i - ∑ j, p j • v j‖ ≤ D) :
    let y := ∑ i, p i • v i
    let P := ∑ i, p i ^ 2
    (∫ ω, ‖noisyAttention p v ξ e ω - y‖ ∂μ) ≤
      exp (P * S ^ 2) * √(((exp (S ^ 2 / 2) - 1) / 2 * D) ^ 2 +
        P * ((exp (2 * S ^ 2) - 1) * D ^ 2 + exp (2 * S ^ 2) * T ^ 2)) := by
  intro y P
  let b := (exp (S ^ 2 / 2) - 1) / 2
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr (one_le_exp_iff.mpr (by positivity))) (by norm_num)
  have hmid (i) : |(∫ ω, exp (ξ i ω) ∂μ) - (1 + b)| ≤ b := by
    obtain ⟨hl, hu⟩ := exp_mean (hξ i)
    rw [NNReal.coe_pow] at hu
    have hs : exp ((s i : ℝ) ^ 2 / 2) ≤ exp (S ^ 2 / 2) := by gcongr; exact hS i
    unfold b
    rw [abs_le]
    constructor <;> linarith only [hl, hu, hs]
  refine ((noise hp hp₁ hξ hrows hke he h₀ ht (independent_factor hξ hind p) v).2 (1 + b) (fun _ => b) hmid).trans ?_
  refine mul_le_mul (exp_le_exp.mpr ?_) (sqrt_le_sqrt (add_le_add ?_ ?_))
    (sqrt_nonneg _) (exp_pos _).le
  · unfold P
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    gcongr
    exact hS i
  · refine pow_le_pow_left₀ (Finset.sum_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (hp i) hb) (norm_nonneg _)) ?_ 2
    calc
      _ ≤ ∑ i, p i * b * D := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hD i) (mul_nonneg (hp i) hb)
      _ = _ := by rw [← Finset.sum_mul, ← Finset.sum_mul, hp₁, one_mul]
  · unfold P
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have hu := hD i
    have hs : 0 ≤ exp (2 * S ^ 2) - 1 :=
      sub_nonneg.mpr (one_le_exp_iff.mpr (by positivity))
    gcongr <;> first | exact hS i | exact hT i

/-- Apply either estimate with the shrunk keys and values (block mean plus
α times the residual). To compare with the exact output Y, add the displacement
already caused by shrinkage, including the change of attention weights. -/
theorem noisyAttention_shrinkage_le (v : ι → E) (Y : E) :
    let y := ∑ i, p i • v i
    (∫ ω, ‖noisyAttention p v ξ e ω - Y‖ ∂μ) ≤
      ‖y - Y‖ + ∫ ω, ‖noisyAttention p v ξ e ω - y‖ ∂μ := by
  intro y
  have hi : Integrable (fun ω => noisyAttention p v ξ e ω - y) μ :=
    (noise hp hp₁ hξ hrows hke he h₀ ht (independent_factor hξ hind p) v).1
  have hi' : Integrable (fun ω => noisyAttention p v ξ e ω - Y) μ := by
    simpa only [sub_add_sub_cancel] using hi.fun_add (integrable_const (y - Y))
  refine (integral_mono hi'.norm (hi.norm.fun_add (integrable_const ‖y - Y‖))
    (fun ω => norm_sub_le_norm_sub_add_norm_sub (noisyAttention p v ξ e ω) y Y)).trans_eq ?_
  rw [integral_add hi.norm (integrable_const _), add_comm]
  simp

#print axioms noisyAttention_error_le
#print axioms noisyAttention_uniform_le
#print axioms noisyAttention_shrinkage_le
#print axioms noisyAttention_softmax

end SealKV
