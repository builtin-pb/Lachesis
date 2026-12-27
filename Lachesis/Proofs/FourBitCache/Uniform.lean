import Proofs.FourBitCache.Grid
import Proofs.FourBitCache.Noise

/-! # Uniform sampling on finite function spaces -/
namespace Dither
open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

abbrev uniform (α : Type) [MeasurableSpace α] := uniformOn (Set.univ : Set α)

variable {α β ι : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
  [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]

theorem average (f : α → ℝ) : (∫ x, f x ∂uniform α) = (∑ x, f x) / Fintype.card α := by
  rw [integral_fintype Integrable.of_finite]
  simp [Measure.real, uniform, uniformOn_univ, ← Finset.mul_sum, div_eq_inv_mul]

omit [Fintype α] [MeasurableSingletonClass α] in
theorem transport {f : α → β} (hf : MeasurePreserving f (uniform α) (uniform β)) (g : β → ℝ) :
    (∫ x, g (f x) ∂uniform α) = ∫ y, g y ∂uniform β := by
  rw [← integral_map hf.measurable.aemeasurable (measurable_of_countable g).aestronglyMeasurable, hf.map_eq]

theorem perm_uniform (e : Equiv.Perm α) : MeasurePreserving e (uniform α) (uniform α) := by
  refine ⟨measurable_of_countable _, Measure.ext_of_singleton fun x => ?_⟩
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
    show e ⁻¹' {x} = {e.symm x} by ext a; exact e.eq_symm_apply.symm]
  simp [uniform, uniformOn_univ]

variable [Nonempty α] [Nonempty β]

/-- Equal mass at each point suffices. It is enough to permute the source
assignments, carrying the fiber of any output bijectively onto any other. -/
theorem uniform_of_symmetry (f : α → β)
    (h : ∀ x y, ∃ e : Equiv.Perm α, ∀ w, f (e w) = y ↔ f w = x) :
    MeasurePreserving f (uniform α) (uniform β) := by
  let μ := (uniform α).map f
  have mf := measurable_of_countable f
  have hi : IsProbabilityMeasure μ := ⟨by unfold μ; rw [Measure.map_apply mf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  refine ⟨mf, Measure.ext_of_singleton fun x => ?_⟩
  have he (y) : μ {y} = μ {x} := by
    obtain ⟨e, he⟩ := h x y
    unfold μ
    conv_lhs => rw [← (perm_uniform e).map_eq, Measure.map_map mf (measurable_of_countable _)]
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
      Measure.map_apply mf (measurableSet_singleton _)]
    congr 1
    exact Set.ext he
  have hs : (Fintype.card β : ℝ≥0∞) * μ {x} = 1 := by
    simpa [he] using (sum_measure_singleton (μ := μ) (s := Finset.univ))
  change μ {x} = _
  rw [uniform, uniformOn_univ, Measure.count_singleton]
  exact (ENNReal.eq_div_iff (by exact_mod_cast Fintype.card_ne_zero) (by simp)).2 hs

theorem uniform_prod : uniform (α × β) = (uniform α).prod (uniform β) := by
  refine Measure.ext_of_singleton ?_
  rintro ⟨x,y⟩
  rw [← Set.singleton_prod_singleton, Measure.prod_prod, Set.singleton_prod_singleton]
  simp [uniform, uniformOn_univ, Fintype.card_prod, ENNReal.mul_inv]

variable [Fintype ι] [DecidableEq ι]

omit [Nonempty α] in
theorem uniform_pi : uniform (ι → α) = Measure.pi fun _ : ι => uniform α := by
  refine Measure.ext_of_singleton fun x => ?_
  rw [Measure.pi_singleton]
  simp [uniform, uniformOn_univ, ENNReal.inv_pow]

theorem uniform_eval (i : ι) :
    MeasurePreserving (fun x : ι → α => x i) (uniform (ι → α)) (uniform α) := by
  rw [uniform_pi]
  exact measurePreserving_eval _ i

theorem uniform_indep : iIndepFun (fun i (x : ι → α) => x i) (uniform (ι → α)) := by
  rw [uniform_pi]
  exact iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id

end
end Dither
