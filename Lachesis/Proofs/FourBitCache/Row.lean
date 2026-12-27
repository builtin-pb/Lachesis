import Proofs.FourBitCache.Byte

/-! # From the byte law to a row and a scaled inner product -/
namespace Dither
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace NNReal
noncomputable section

lemma variance_nonneg : 0 ≤ variance := by norm_num [variance]

/-- A dense row has zero noise amplitude. -/
def amplitude (b : Bool) (x : Input) : ℝ := if b then step x else 0

def displacement (b : Bool) (x : Input) (d : Bytes) : Row :=
  WithLp.toLp 2 fun j => amplitude b x * mid (rotateByte x j (d j))

lemma restore_eq (b : Bool) (x : Input) (d : Bytes) :
    (if b then decode (step x) (encode x d) d else original x) =
      (if b then snap x else original x) + displacement b x d := by
  cases b
  · ext j; simp [displacement, amplitude]
  · simp only [ite_true]
    ext j
    rw [PiLp.add_apply, add_comm, ← sub_eq_iff_eq_add]
    exact decode_error x d j

def logit (q : Row) (b : Bool) (x : Input) (d : Bytes) : ℝ :=
  ⟪q, displacement b x d⟫ / Real.sqrt 128

variable (b : Bool) (x : Input)

private lemma byte_uniform (i : Coord) : MeasurePreserving
    (fun d : Bytes => rotateByte x i (d i)) (uniform Bytes) (uniform (Fin 256)) :=
  (perm_uniform (rotateByte x i)).comp (uniform_eval i)

lemma centered (z : Row) :
    (∫ d, ⟪z, displacement b x d⟫ ∂uniform Bytes) = 0 := by
  simp only [PiLp.inner_apply, Real.inner_apply, displacement]
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_const_mul, integral_const_mul, transport (byte_uniform x i) mid,
    byteMoments.1, mul_zero, mul_zero]

lemma squared :
    (∫ d, ‖displacement b x d‖ ^ 2 ∂uniform Bytes) = 128 * variance * amplitude b x ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, displacement, mul_pow]
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  have h (i : Coord) :
      (∫ d : Bytes, mid (rotateByte x i (d i)) ^ 2 ∂uniform Bytes) = variance :=
    (transport (byte_uniform x i) (fun k => mid k ^ 2)).trans byteMoments.2.1
  simp_rw [integral_const_mul, h]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  norm_num [Coord]
  ring

lemma logit_mgf (q : Row) :
    HasSubgaussianMGF (logit q b x)
      ⟨variance * amplitude b x ^ 2 * ‖q‖ ^ 2 / 128, by have := variance_nonneg; positivity⟩
      (uniform Bytes) := by
  let a := fun i : Coord => q i * amplitude b x / Real.sqrt 128
  let f := fun i (k : Fin 256) => a i * mid (rotateByte x i k)
  let v : Coord → ℝ≥0 := fun i => ⟨(a i)^2 * variance, mul_nonneg (sq_nonneg _) variance_nonneg⟩
  have hi : iIndepFun (fun i (d : Bytes) => f i (d i)) (uniform Bytes) :=
    uniform_indep.comp f (fun _ => measurable_of_countable _)
  have hm (i) : HasSubgaussianMGF (fun d : Bytes => f i (d i)) (v i) (uniform Bytes) := by
    have hu := byte_uniform x i
    have hg := byteMoments.2.2
    rw [← hu.map_eq] at hg
    exact (HasSubgaussianMGF.of_map hu.measurable.aemeasurable hg).const_mul (a i)
  have hv : (∑ i, v i : ℝ≥0) =
      ⟨variance * amplitude b x ^ 2 * ‖q‖ ^ 2 / 128, by have := variance_nonneg; positivity⟩ := by
    apply NNReal.eq
    rw [NNReal.coe_sum]
    change (∑ i, a i ^ 2 * variance) = variance * amplitude b x ^ 2 * ‖q‖ ^ 2 / 128
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [a, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 128)]
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hf : logit q b x = fun d : Bytes => ∑ i, f i (d i) := by
    funext d
    simp only [logit, PiLp.inner_apply, Real.inner_apply, displacement,
      Finset.sum_div, f, a]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hf, ← hv]
  exact HasSubgaussianMGF.sum_of_iIndepFun hi (fun i _ => hm i)

end
end Dither
