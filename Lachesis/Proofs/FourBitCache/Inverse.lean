import Proofs.FourBitCache.Noise

/-! # The denominator with pairwise independence

Jensen bounds the inverse by a sum of negative exponentials. On squaring
this sum we use the moment at -1 twice for distinct rows and at -2 once
for a repeated row. All measures used here have finite sample spaces. -/

namespace Dither
open MeasureTheory ProbabilityTheory Real
open scoped NNReal
noncomputable section

variable {ι Ω : Type} [Fintype ι] [Finite Ω] [MeasurableSpace Ω]
  [MeasurableSingletonClass Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

lemma finiteL2 {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (f : Ω → E) : MemLp f 2 μ :=
  (memLp_two_iff_integrable_sq_norm (measurable_of_countable f).aestronglyMeasurable).2
    Integrable.of_finite

def pairFactor (p a : ι → ℝ) : ℝ :=
  √((∑ i, p i * exp (a i / 2)) ^ 2 +
    ∑ i, p i ^ 2 * (exp (2 * a i) - exp (a i)))

private lemma sum_second {X : ι → Ω → ℝ} {B C : ι → ℝ}
    [DecidableEq ι] (hdiag : ∀ i j, (∫ ω, X i ω * X j ω ∂μ) ≤
      B i * B j + if i = j then C i else 0) :
    (∫ ω, (∑ i, X i ω) ^ 2 ∂μ) ≤ (∑ i, B i) ^ 2 + ∑ i, C i := by
  simp only [sq, Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite), ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hdiag i j)
  simpa [Finset.sum_add_distrib] using hh

omit [Fintype ι] [IsProbabilityMeasure μ] in
private lemma mixed {p : ι → ℝ} {ξ : ι → Ω → ℝ} {a : ι → ℝ≥0}
    [DecidableEq ι] (hp : ∀ i, 0 ≤ p i)
    (hξ : ∀ i, HasSubgaussianMGF (ξ i) (a i) μ)
    (hi : Pairwise fun i j => IndepFun (ξ i) (ξ j) μ) (i j : ι) :
    (∫ ω, (p i * exp (-ξ i ω)) * (p j * exp (-ξ j ω)) ∂μ) ≤
      p i * exp ((a i : ℝ) / 2) * (p j * exp ((a j : ℝ) / 2)) +
      if i = j then p i ^ 2 * (exp (2 * a i) - exp (a i)) else 0 := by
  let X := fun i ω => p i * exp (-ξ i ω)
  let B := fun i => p i * exp ((a i : ℝ) / 2)
  let C := fun i => p i ^ 2 * (exp (2 * a i) - exp (a i))
  have hm (i) : (∫ ω, X i ω ∂μ) ≤ B i := by
    unfold X B
    rw [integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ (hp i)
    simpa [mgf] using (hξ i).neg.mgf_le 1
  change (∫ ω, X i ω * X j ω ∂μ) ≤ B i * B j + if i = j then C i else 0
  by_cases h : i = j
  · subst j
    rw [ite_eq_left (rfl : i = i), show B i * B i + C i = p i ^ 2 * exp (2 * a i) by
      unfold B C
      rw [mul_mul_mul_comm, ← exp_add, add_halves]; ring]
    simp only [X, ← sq, mul_pow, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (SealKV.exp_sq (hξ i).neg) (sq_nonneg _)
  · rw [ite_eq_right h, add_zero]
    have hind : IndepFun (X i) (X j) μ :=
      (hi h).comp (φ := fun z => p i * exp (-z)) (ψ := fun z => p j * exp (-z))
        (by fun_prop) (by fun_prop)
    rw [hind.integral_fun_mul_eq_mul_integral
      (measurable_of_countable _).aestronglyMeasurable
      (measurable_of_countable _).aestronglyMeasurable]
    exact mul_le_mul (hm i) (hm j)
      (integral_nonneg fun ω => mul_nonneg (hp j) (exp_pos _).le)
      (mul_nonneg (hp i) (exp_pos _).le)

lemma inverse_pair {p : ι → ℝ} {ξ : ι → Ω → ℝ} {a : ι → ℝ≥0}
    (hp : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1)
    (hξ : ∀ i, HasSubgaussianMGF (ξ i) (a i) μ)
    (hi : Pairwise fun i j => IndepFun (ξ i) (ξ j) μ) :
    SealKV.InverseBound p ξ μ (pairFactor p (fun i => (a i : ℝ))) := by
  classical
  let X := fun i ω => p i * exp (-ξ i ω)
  let B := fun i => p i * exp ((a i : ℝ) / 2)
  let C := fun i => p i ^ 2 * (exp (2 * a i) - exp (a i))
  unfold pairFactor
  refine ⟨finiteL2 _, sqrt_le_sqrt ?_⟩
  calc
    _ ≤ ∫ ω, (∑ i, X i ω) ^ 2 ∂μ := by
      refine integral_mono Integrable.of_finite Integrable.of_finite fun ω =>
        pow_le_pow_left₀ (exp_pos _).le ?_ _
      simpa [X, Finset.sum_neg_distrib] using
        convexOn_exp.map_sum_le (p := fun i => -ξ i ω) (fun i _ => hp i) hp₁
          (fun _ _ => Set.mem_univ _)
    _ ≤ (∑ i, B i) ^ 2 + ∑ i, C i :=
      sum_second (X := X) (B := B) (C := C) (mixed hp hξ hi)

end
end Dither
