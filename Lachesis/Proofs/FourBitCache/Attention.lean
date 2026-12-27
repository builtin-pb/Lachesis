import Proofs.FourBitCache.Row
import Proofs.FourBitCache.Masks
import Proofs.FourBitCache.Inverse

/-! # Attention with the actual decoded rows

Use the snapped attention as the reference for the centered noise estimate.
Dense positions keep their probabilities in the softmax and have zero errors.
The final triangle inequality charges the deterministic snap exactly once. -/
namespace Dither
open MeasureTheory ProbabilityTheory Real
open scoped NNReal RealInnerProductSpace
noncomputable section

variable {n : ℕ} {Ω : Type} (c : Cache n) (q : Row) (d : Ω → Offsets n)

def prob := weights q (read c c.key (fun _ => snap))

def keyError (i : Fin n) (ω : Ω) :=
  logit q (c.compress i) (c.key i) (d ω i false)

def valueError (i : Fin n) (ω : Ω) :=
  displacement (c.compress i) (c.value i) (d ω i true)

lemma prob_nonneg (i : Fin n) : 0 ≤ prob c q i := by
  unfold prob weights
  dsimp only
  positivity

lemma prob_sum [Nonempty (Fin n)] : ∑ i, prob c q i = 1 := by
  simp only [prob, weights, ← Finset.sum_div]
  exact div_self (Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty).ne'

private lemma decoded [Nonempty (Fin n)] (ω : Ω) :
    output c q (d ω) = SealKV.noisyAttention (prob c q)
      (read c c.value (fun _ => snap)) (keyError c q d) (valueError c d) ω := by
  have h := SealKV.noisyAttention_softmax ((√128)⁻¹ • q)
    (read c c.key (fun _ => snap)) (read c c.value (fun _ => snap))
    (keyError c q d) (valueError c d) ω
  unfold prob weights
  simpa only [output, attention, weights, read, restore_eq, inner_add_right,
    real_inner_smul_left, div_eq_inv_mul, mul_add, keyError, logit, valueError] using h.symm

def keySD (i : Fin n) : ℝ≥0 :=
  NNReal.sqrt ⟨variance * amplitude (c.compress i) (c.key i) ^ 2 * ‖q‖ ^ 2 / 128,
    by have := variance_nonneg; positivity⟩

private def valueSD (i : Fin n) : ℝ≥0 :=
  NNReal.sqrt ⟨128 * variance * amplitude (c.compress i) (c.value i) ^ 2,
    by have := variance_nonneg; positivity⟩

lemma keySD_sq (i : Fin n) : (keySD c q i : ℝ) ^ 2 = (terms c q).logitVar i := by
  erw [← NNReal.coe_pow, keySD, NNReal.sq_sqrt]
  change variance * amplitude (c.compress i) (c.key i) ^ 2 * ‖q‖ ^ 2 / 128 = _
  cases h : c.compress i <;> simp [terms, amplitude, h]

private lemma valueSD_sq (i : Fin n) :
    (valueSD c i : ℝ) ^ 2 = (terms c q).valueEnergy i := by
  erw [← NNReal.coe_pow, valueSD, NNReal.sq_sqrt]
  change 128 * variance * amplitude (c.compress i) (c.value i) ^ 2 = _
  cases h : c.compress i <;> simp [terms, amplitude, h]

variable [MeasurableSpace Ω]
    (hu : ∀ i, MeasurePreserving (fun ω => d ω i) (uniform Ω) (uniform Both))

include hu in
private lemma role (i : Fin n) (r : Bool) :
    MeasurePreserving (fun ω => d ω i r) (uniform Ω) (uniform Bytes) :=
  (uniform_eval r).comp (hu i)

include hu in
lemma key_mgf (i : Fin n) :
    HasSubgaussianMGF (keyError c q d i) (keySD c q i ^ 2) (uniform Ω) := by
  erw [keySD, NNReal.sq_sqrt]
  have hf := role d hu i false
  have hg := logit_mgf (c.compress i) (c.key i) q
  rw [← hf.map_eq] at hg
  exact HasSubgaussianMGF.of_map hf.measurable.aemeasurable hg

include hu in
private lemma within (i : Fin n) :
    IndepFun (keyError c q d i) (valueError c d i) (uniform Ω) := by
  have h : IndepFun (fun ω => d ω i false) (fun ω => d ω i true) (uniform Ω) := by
    have h₁ := (uniform_indep (α := Bytes)).indepFun (show false ≠ true by decide)
    rw [indepFun_iff_measure_inter_preimage_eq_mul] at h₁ ⊢
    intro s t hs ht
    have hm := h₁ s t hs ht
    have hh (u : Set Both) : uniform Ω ((fun ω => d ω i) ⁻¹' u) = uniform Both u :=
      (hu i).measure_preimage (Set.Countable.measurableSet (Set.to_countable u)).nullMeasurableSet
    rw [← hh, ← hh, ← hh] at hm
    exact hm
  exact h.comp (measurable_of_countable (logit q (c.compress i) (c.key i)))
    (measurable_of_countable (displacement (c.compress i) (c.value i)))

variable (hi : Pairwise fun i j =>
    IndepFun (fun ω => d ω i) (fun ω => d ω j) (uniform Ω))

include hi in
private lemma across : Pairwise fun i j =>
    IndepFun (fun ω => (keyError c q d i ω, valueError c d i ω))
      (fun ω => (keyError c q d j ω, valueError c d j ω)) (uniform Ω) := by
  let f (i : Fin n) (r : Both) := (logit q (c.compress i) (c.key i) (r false),
    displacement (c.compress i) (c.value i) (r true))
  exact fun {i j} hij => (hi hij).comp
    (measurable_of_countable (f i)) (measurable_of_countable (f j))

variable [Fintype Ω] [MeasurableSingletonClass Ω] [Nonempty Ω]

include hu hi in
private lemma centered_bound [Nonempty (Fin n)] {F : ℝ}
    (hF : SealKV.InverseBound (prob c q) (keyError c q d) (uniform Ω) F) :
    (∫ ω, ‖output c q (d ω) -
      attention q (read c c.key (fun _ => snap)) (read c c.value (fun _ => snap))‖ ∂uniform Ω) ≤
      F * √(terms c q).numeratorSq := by
  have h₀ (i) (z : Row) : (∫ ω, ⟪z, valueError c d i ω⟫ ∂uniform Ω) = 0 :=
    (transport (role d hu i true)
      (fun k => ⟪z, displacement (c.compress i) (c.value i) k⟫)).trans (centered _ _ z)
  have ht (i) : (∫ ω, ‖valueError c d i ω‖ ^ 2 ∂uniform Ω) ≤ (valueSD c i : ℝ) ^ 2 := by
    erw [← NNReal.coe_pow, valueSD, NNReal.sq_sqrt]
    exact le_of_eq ((transport (role d hu i true)
      (fun k => ‖displacement (c.compress i) (c.value i) k‖ ^ 2)).trans (squared _ _))
  have hn := SealKV.noisyAttention_of_inverse (prob_nonneg c q) (prob_sum c q)
    (key_mgf c q d hu) (across c q d hi) (within c q d hu) (fun _ => finiteL2 _) h₀ ht hF
    (read c c.value (fun _ => snap))
  simp only [keySD_sq, valueSD_sq c q] at hn
  simp_rw [decoded c q d]
  refine hn.trans_eq ?_
  unfold Terms.numeratorSq
  congr 2
  apply congrArg₂ (· + ·)
  · congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    cases h : c.compress i <;> simp [terms, prob, attention, h]
  · refine Finset.sum_congr rfl fun i _ => ?_
    cases h : c.compress i <;> simp [terms, prob, attention, h]

include hu hi in
lemma estimate [Nonempty (Fin n)] {F : ℝ}
    (hF : SealKV.InverseBound (prob c q) (keyError c q d) (uniform Ω) F) :
    meanError c q d ≤ (terms c q).shift + F * √(terms c q).numeratorSq := by
  let y := attention q (read c c.key (fun _ => snap)) (read c c.value (fun _ => snap))
  unfold meanError
  rw [← average (fun ω => ‖output c q (d ω) - exactOutput c q‖)]
  calc
    _ ≤ ∫ ω, ‖output c q (d ω) - y‖ + ‖y - exactOutput c q‖ ∂uniform Ω :=
      integral_mono Integrable.of_finite Integrable.of_finite
        (fun _ => norm_sub_le_norm_sub_add_norm_sub _ _ _)
    _ ≤ _ := by
      rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const,
        probReal_univ, one_smul, add_comm]
      exact add_le_add le_rfl (centered_bound c q d hu hi hF)

end
end Dither
