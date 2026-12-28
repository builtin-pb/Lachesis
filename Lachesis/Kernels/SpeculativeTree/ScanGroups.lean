import Kernels.SpeculativeTree.Variation

/-! # Adding variation estimates and counting groups of selected cuts -/

namespace Lachesis.SpeculativeTree.Scan
open Finset
noncomputable section

variable {zs : List Nat} {f g : Nat → ℝ} {a b : ℝ}

theorem vadd (hf : variation 0 (zs.map f) ≤ a) (hg : variation 0 (zs.map g) ≤ b) :
    variation 0 (zs.map fun z => f z + g z) ≤ a + b := by
  have h := variation.add zs 0 0 f g
  rw [zero_add] at h
  exact h.trans (add_le_add hf hg)

/-- Charge one rounding for each distinct index, even when the list of
cuts visits this index several times. -/
theorem groups {E : Nat → ℝ} {φ : Nat → Nat} {K m : Nat}
    (ord : zs.Pairwise (· < ·)) (mono : Monotone φ) (len : zs.length ≤ K)
    (index : ∀ z ∈ zs, φ z < m) (ha : 0 ≤ a)
    (bound : ∀ z ∈ zs, |E (φ z)| ≤ a) :
    variation 0 (zs.map fun z => E (φ z)) ≤ ((min K m : Nat) : ℝ) * a := by
  let I := zs.toFinset.image φ
  let e := fun j z => if φ z = j then E j else 0
  have each (j) (hj : j ∈ I) : variation 0 (zs.map (e j)) ≤ a := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hj
    refine (variation.interval (fun y => φ y = φ z) (E (φ z)) ?_ ord).trans
      (bound z (List.mem_toFinset.mp hz))
    intro i j k hij hjk hi hk
    exact le_antisymm ((mono hjk.le).trans hk.le) (hi.ge.trans (mono hij.le))
  have eq : zs.map (fun z => E (φ z)) = zs.map (fun z => ∑ j ∈ I, e j z) := by
    apply List.map_congr_left
    intro z hz
    have hm : φ z ∈ I := mem_image_of_mem _ (List.mem_toFinset.mpr hz)
    simp [e,hm]
  have n : I.card ≤ min K m := by
    refine le_min (card_image_le.trans ((List.toFinset_card_le zs).trans len)) ?_
    rw [← card_range m]
    apply card_le_card
    intro j hj
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (index z (List.mem_toFinset.mp hz))
  rw [eq]
  apply (variation.sum I zs e).trans
  apply (sum_le_sum each).trans
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr n) ha

end
end Lachesis.SpeculativeTree.Scan
