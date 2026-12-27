import Proofs.FourBitCache.Range
import Proofs.FourBitCache.Attention

/-! # Four-bit attention bounds for any fixed query and cache -/

namespace Dither
open Real MeasureTheory ProbabilityTheory
noncomputable section
variable {n : ℕ}

/-- The scale exists in BF16 and rounds upward as specified. Every byte choice
fits four bits. Snap error is at most half of one fine-grid interval. -/
theorem fourBit (x : Input) (d : Bytes) :
    IsLeast (possibleSteps x) (step x) ∧
    ∀ j, (0 ≤ encode x d j ∧ encode x d j < 16) ∧
      |snap x j - number (x j)| ≤ step x / 512 := by
  refine ⟨step_least x, fun j => ?_⟩
  obtain ⟨hr, hs⟩ := phase_bounds x j
  exact ⟨by unfold encode; omega, hs⟩

/-- Average over all byte tensors, equally likely, with the cache and query fixed. -/
theorem independent (c : Cache n) (q : Row) :
    meanError c q (id : Offsets n → Offsets n) ≤ (terms c q).bound := by
  cases isEmpty_or_nonempty (Fin n) with
  | inl h =>
    simp [meanError, output, exactOutput, attention, Terms.bound, Terms.numeratorSq, terms]
  | inr h =>
    have hi := uniform_indep (ι := Fin n) (α := Both)
    have hind : iIndepFun (keyError c q (id : Offsets n → Offsets n)) (uniform (Offsets n)) :=
      hi.comp (fun i r => logit q (c.compress i) (c.key i) (r false))
        (fun _ => measurable_of_countable _)
    have hf := SealKV.independent_factor (key_mgf c q id uniform_eval) hind (prob c q)
    refine (estimate c q id uniform_eval (fun _ _ hij => hi.indepFun hij) hf).trans_eq ?_
    unfold Terms.bound
    congr 3
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [keySD_sq]
    cases h : c.compress i <;> simp [prob, terms, h]

private lemma simplifyBound (c : Cache n) (q : Row) :
    (terms c q).bound ≤ (terms c q).simple := by
  let t := terms c q
  let a := sSup (insert 0 (Set.range t.logitVar))
  have hw (i) : 0 ≤ t.weight i := by
    simp only [t, terms, weights]; split <;> positivity
  have hd (i) : 0 ≤ t.distance i := norm_nonneg _
  have hv := variance_nonneg
  have hs (i) : 0 ≤ t.logitVar i := by
    simp only [t, terms]; split <;> positivity
  have ht (i) : 0 ≤ t.valueEnergy i := by
    simp only [t, terms]; split <;> positivity
  have ha (i) : t.logitVar i ≤ a :=
    le_csSup ((Set.finite_range t.logitVar).insert 0).bddAbove
      (Set.mem_insert_of_mem _ (Set.mem_range_self i))
  change t.bound ≤ t.simple
  unfold Terms.bound Terms.simple Terms.numeratorSq
  dsimp only
  refine add_le_add le_rfl (mul_le_mul ?_ (sqrt_le_sqrt ?_)
    (sqrt_nonneg _) (exp_pos _).le)
  · apply exp_le_exp.mpr
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ha i) (sq_nonneg _)
  conv_rhs => rw [add_assoc]
  apply add_le_add
  · rw [Finset.mul_sum]
    apply pow_le_pow_left₀
    · refine Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (hw i) ?_) (hd i)
      exact sub_nonneg.mpr (one_le_exp_iff.mpr (div_nonneg (hs i) (by norm_num)))
    · refine Finset.sum_le_sum fun i _ => ?_
      rw [← mul_assoc, mul_comm _ (t.weight i)]
      have := hw i
      have := hd i
      gcongr
      exact ha i
  · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_add, mul_pow, mul_left_comm (t.weight i ^ 2), mul_left_comm (t.weight i ^ 2)]
    have := ht i
    gcongr <;> exact ha i

/-- Fewer summaries suffice if one can afford a larger bound. -/
theorem simple (c : Cache n) (q : Row) :
    meanError c q (id : Offsets n → Offsets n) ≤ (terms c q).simple := by
  exact (independent c q).trans (simplifyBound c q)

/-- Average over all mask tensors, equally likely. No independence hypothesis
on the expanded rows is passed to the theorem. -/
theorem sharedMasks (c : Cache n) (q : Row) :
    meanError c q (expand (n := n)) ≤ (terms c q).maskBound := by
  cases isEmpty_or_nonempty (Fin n) with
  | inl h =>
    simp [meanError, output, exactOutput, attention, Terms.maskBound, Terms.numeratorSq, terms]
  | inr h =>
    let f (i : Fin n) (r : Both) := logit q (c.compress i) (c.key i) (r false)
    have hi : Pairwise fun i j => IndepFun (keyError c q expand i)
        (keyError c q expand j) (uniform (Masks n)) := by
      intro i j hij
      have hpair := (mask_pair hij).comp
        (measurable_of_countable (f i)) (measurable_of_countable (f j))
      exact hpair
    have hf := inverse_pair (prob_nonneg c q) (prob_sum c q) (key_mgf c q expand mask_uniform) hi
    refine (estimate c q expand mask_uniform (fun _ _ hij => mask_pair hij) hf).trans_eq ?_
    unfold Terms.maskBound pairFactor
    simp only [NNReal.coe_pow, keySD_sq]
    congr 3
    apply congrArg₂ (· + ·)
    · congr 1
      conv_rhs => lhs; rw [← prob_sum c q]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      cases h : c.compress i <;> simp [terms, prob, h, mul_sub]
    · refine Finset.sum_congr rfl fun i _ => ?_
      cases h : c.compress i <;> simp [terms, prob, h]

#print axioms fourBit
#print axioms independent
#print axioms simple
#print axioms sharedMasks

end
end Dither
