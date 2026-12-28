import Kernels.SpeculativeTree.DrawCuts

/-! # A shared rounding error costs its magnitude once

The argument only looks at the selected cuts. Neither contiguous storage
of those cuts nor monotonicity of their rounded values is required. -/

namespace Lachesis.SpeculativeTree
namespace variation
noncomputable section

variable {zs : List Nat} {f g : Nat → ℝ} {a b : ℝ}

theorem zero (a : ℝ) (zs : List Nat) :
    variation a (zs.map fun _ => 0) = max 0 (-a) := by
  induction zs generalizing a with
  | nil => rfl
  | cons _ _ ih => rw [List.map_cons, variation, ih]; simp

theorem add (zs : List Nat) (a b : ℝ) (f g : Nat → ℝ) :
    variation (a+b) (zs.map fun z => f z + g z) ≤
      variation a (zs.map f) + variation b (zs.map g) := by
  induction zs generalizing a b with
  | nil =>
    simp only [List.map_nil, variation]
    exact max_le (add_nonneg (le_max_left _ _) (le_max_left _ _))
      (by rw [neg_add]; exact add_le_add (le_max_right _ _) (le_max_right _ _))
  | cons z zs ih =>
    simp only [List.map_cons, variation]
    rw [add_add_add_comm (max 0 (f z - a))]
    refine add_le_add (max_le (add_nonneg (le_max_left _ _) (le_max_left _ _)) ?_) (ih _ _)
    rw [add_sub_add_comm]
    exact add_le_add (le_max_right _ _) (le_max_right _ _)

theorem sum {ι : Type} (s : Finset ι) (zs : List Nat) (e : ι → Nat → ℝ) :
    variation 0 (zs.map fun z => ∑ i ∈ s, e i z) ≤ ∑ i ∈ s, variation 0 (zs.map (e i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, zero]; simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have h := add zs 0 0 (e i) (fun z => ∑ j ∈ s, e j z)
    rw [zero_add] at h
    exact h.trans (add_le_add le_rfl ih)

variable (p : Nat → Prop) [DecidablePred p] (c : ℝ)

private theorem outside (h : ∀ z ∈ zs, ¬p z) (a : ℝ) :
    variation a (zs.map fun z => if p z then c else 0) = max 0 (-a) := by
  rw [← zero a zs]
  exact congrArg _ (List.map_congr_left fun z hz => ite_eq_right (h z hz))

variable (convex : ∀ x y z, x < y → y < z → p x → p z → p y)
include convex

private theorem inside {x : Nat} (hp : p x) (ord : (x :: zs).Pairwise (· < ·)) :
    variation c (zs.map fun z => if p z then c else 0) = max 0 (-c) := by
  induction zs generalizing x with
  | nil => rfl
  | cons y ys ih =>
    obtain ⟨h, ho⟩ := List.pairwise_cons.mp ord
    by_cases hy : p y
    · simp [variation, hy, ih hy ho]
    · apply outside
      intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact hy
      · exact fun h' => hy (convex x y z (h _ List.mem_cons_self)
          ((List.pairwise_cons.mp ho).1 z hz) hp h')

theorem interval (ord : zs.Pairwise (· < ·)) :
    variation 0 (zs.map fun z => if p z then c else 0) ≤ |c| := by
  induction zs with
  | nil => simp [variation]
  | cons x xs ih =>
    by_cases hx : p x
    · rw [List.map_cons, variation, ite_eq_left hx, sub_zero, inside p c convex hx ord]
      rcases le_total 0 c with h|h
      · simp [abs_of_nonneg h, max_eq_right h, max_eq_left (neg_nonpos.mpr h)]
      · simp [abs_of_nonpos h, max_eq_left h, max_eq_right (neg_nonneg.mpr h)]
    · simpa [variation,hx] using ih (List.pairwise_cons.mp ord).2

end
end variation
end Lachesis.SpeculativeTree
