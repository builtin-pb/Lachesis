import Kernels.SpeculativeTree.Spec

/-! Compare two mixtures while keeping every conditional law fixed.
Positive excess suffices if the computed miss has weight zero.
Otherwise both signed bounds on the child weights are available. -/

namespace Lachesis.SpeculativeTree.Cuts

variable {s : Finset Nat} {a w : Nat → ℝ} {u ρ M δ e g : ℝ} {f : Nat → ℝ}

private theorem complemented (ha : u + ∑ i ∈ s, a i = 1)
    (hw : ρ + ∑ i ∈ s, w i = 1) (f : Nat → ℝ) :
    (∑ i ∈ s, (a i - w i) * f i) +
      (∑ i ∈ s, (a i - w i) * (1 - f i)) = ρ - u := by
  rw [← Finset.sum_add_distrib]
  have h : ∑ i ∈ s, ((a i - w i) * f i + (a i - w i) * (1 - f i)) =
      ∑ i ∈ s, (a i - w i) := Finset.sum_congr rfl fun i _ => by ring
  rw [h, Finset.sum_sub_distrib]
  linarith

theorem mixture (ha : u + ∑ i ∈ s, a i = 1) (hw : ρ + ∑ i ∈ s, w i = 1)
    (hρ : 0 ≤ ρ) (hw0 : ∀ i ∈ s, 0 ≤ w i) (hM : |M-1| ≤ δ)
    (h : ∀ f : Nat → ℝ, (∀ i, f i ∈ Set.Icc (0:ℝ) 1) →
      let E := ∑ i ∈ s, (a i - M * w i) * f i
      E ≤ e ∧ (0 < u → -e ≤ E))
    (hf : ∀ i, f i ∈ Set.Icc (0:ℝ) 1) (hg : g ∈ Set.Icc (0:ℝ) 1) :
    |(u * g + ∑ i ∈ s, a i * f i) - (ρ * g + ∑ i ∈ s, w i * f i)| ≤ δ + e := by
  let D := fun f : Nat → ℝ => ∑ i ∈ s, (a i - w i) * f i
  let flip := fun f : Nat → ℝ => fun i => 1 - f i
  have hf' : ∀ f, (∀ i, f i ∈ Set.Icc (0:ℝ) 1) → ∀ i, flip f i ∈ Set.Icc (0:ℝ) 1 :=
    fun f hf i => ⟨sub_nonneg.mpr (hf i).2, sub_le_self _ (hf i).1⟩
  have hD : ∀ f, (∀ i, f i ∈ Set.Icc (0:ℝ) 1) →
      D f ≤ δ + e ∧ (0 < u → -(δ + e) ≤ D f) := by
    intro f hf
    have hv : 0 ≤ ∑ i ∈ s, w i * f i :=
      Finset.sum_nonneg fun i hi => mul_nonneg (hw0 i hi) (hf i).1
    have hb : ∑ i ∈ s, w i * f i ≤ 1 := by
      refine le_trans (b := ∑ i ∈ s, w i) (Finset.sum_le_sum ?_) (by linarith)
      exact fun i hi => mul_le_of_le_one_right (hw0 i hi) (hf i).2
    have he : |(M-1) * ∑ i ∈ s, w i * f i| ≤ δ := by
      rw [abs_mul, abs_of_nonneg hv]
      exact (mul_le_of_le_one_right (abs_nonneg _) hb).trans hM
    have eq : D f = (M-1) * (∑ i ∈ s, w i * f i) + ∑ i ∈ s, (a i - M*w i)*f i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    obtain ⟨hl,hu⟩ := h f hf
    rw [eq]
    exact ⟨add_le_add (abs_le.mp he).2 hl, fun hp => by
      rw [neg_add]
      exact add_le_add (abs_le.mp he).1 (hu hp)⟩
  have hup : ∀ f g, (∀ i, f i ∈ Set.Icc (0:ℝ) 1) → g ∈ Set.Icc (0:ℝ) 1 →
      (u - ρ)*g + D f ≤ δ + e := by
    intro f g hf hg
    rcases le_or_gt u ρ with hle|hgt
    · exact (add_le_of_nonpos_left (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle)
        hg.1)).trans (hD f hf).1
    have hc : D f + D (flip f) = ρ - u := complemented ha hw f
    have hlo := (hD _ (hf' f hf)).2 (hρ.trans_lt hgt)
    linarith [mul_le_of_le_one_right (sub_nonneg.mpr hgt.le) hg.2]
  have eq : (u * g + ∑ i ∈ s, a i * f i) - (ρ * g + ∑ i ∈ s, w i * f i) =
      (u - ρ)*g + D f := by
    simp only [D, sub_mul, Finset.sum_sub_distrib]
    ring
  rw [eq]
  have hc : D f + D (flip f) = ρ - u := complemented ha hw f
  exact abs_le.mpr ⟨by linarith [hup _ (1-g) (hf' f hf) (hf' (fun _ => g) (fun _ => hg) 0)],
    hup _ _ hf hg⟩

end Lachesis.SpeculativeTree.Cuts
