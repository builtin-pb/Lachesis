import Kernels.SpeculativeTree.ScanSplit

/-! # Finite range and accumulated errors for one chunk -/

namespace Lachesis.SpeculativeTree.Scan
noncomputable section
open Finset Lachesis.Float

variable {r : Nat → Nat} (hu : ∀ i, r i < 0x7f800000)
  (hs : (∑ i ∈ range 4096, value (r i)) ≤ 3/2)
  {zs : List Nat} {φ : Nat → Nat}

local notation "ε" => (1.000002 / 2^24 : ℝ)

theorem zero_approx (d : Nat) : Approx 0 0 d := by
  rw [← show value 0 = 0 from f32_zero]
  exact Approx.exact (by decide)

include hu in
theorem lane_nn (t : Nat) : 0 ≤ laneMass r t :=
  sum_nonneg fun _ _ => (unsigned_fin (hu _)).2

include hu hs

theorem lane_le {t : Nat} (ht : t < 1024) : laneMass r t ≤ 3/2 := by
  rw [← show 4*1024 = 4096 by decide, ← lanes_mass] at hs
  exact (single_le_sum (fun i _ => lane_nn hu i) (mem_range.mpr ht)).trans hs

theorem warp_le {w : Nat} (hw : w < 32) : warpMass r w ≤ 3/2 := by
  rw [← show 4*(32*32) = 4096 by decide, ← lanes_mass, ← warps_mass] at hs
  have nn (i) : 0 ≤ warpMass r i := sum_nonneg fun j _ => lane_nn hu j
  exact (single_le_sum (fun i _ => nn i) (mem_range.mpr hw)).trans hs

theorem part_approx {t n : Nat} (ht : t < 1024) (hn : n ≤ 4) :
    Approx (part r t n) (∑ j ∈ range n, value (r (4*t+j))) 3 := by
  have hm := (sum_le_sum_of_subset_of_nonneg (range_mono hn)
    (f:=fun j => value (r (4*t+j))) (fun _ _ _ => (unsigned_fin (hu _)).2)).trans (lane_le hu hs ht)
  exact (sequential_approx (d:=0) (f:=fun j => r (4*t+j))
    (fun j _ => Approx.exact (hu _)) hm (by omega)).mono (by omega)

theorem first_tree {w : Nat} (hw : w < 32) (ord : zs.Pairwise (· < ·)) (mono : Monotone φ) :
    Approx (warp r w) (warpMass r w) 8 ∧
    (∀ t ∈ Ico (32*w) (32*w+32), Approx (exclusive (four r) t 5 (32*w) 0)
      (∑ j ∈ Ico (32*w) t, laneMass r j) 13) ∧
    variation 0 (zs.map fun z => delta (four r) 5 (32*w) 0 (φ z)) ≤
      36 * ε * warpMass r w := by
  have hf : ∀ j ∈ Ico (32*w) (32*w+2^5), Approx (four r j) (laneMass r j) 3 := by
    intro j hj
    rw [mem_Ico] at hj
    exact part_approx hu hs (by omega : j < 1024) (le_refl 4)
  obtain ⟨b,e,v⟩ := tree (D:=13) (h:=5) (a:=32*w) ord mono hf (zero_approx _)
    (le_of_eq (zero_add _)) (warp_le hu hs hw) (by decide) (by decide)
  simp only [zero_add] at e
  refine ⟨b,e,v.trans ?_⟩
  change (5:Nat) * ε * warpMass r w + ((2:ℝ)^5-1) * ε * warpMass r w ≤ _
  norm_num
  linarith

theorem second_tree (ord : zs.Pairwise (· < ·)) (mono : Monotone φ) :
    (∀ w < 32, Approx (warps r w) (∑ j ∈ range w, warpMass r j) 18) ∧
    variation 0 (zs.map fun z => delta (warp r) 5 0 0 (φ z)) ≤
      36 * ε * ∑ i ∈ range 4096, value (r i) := by
  have he : ∑ j ∈ Ico 0 (0+2^5), warpMass r j = ∑ i ∈ range 4096, value (r i) := by
    rw [Nat.Ico_zero_eq_range,warps_mass,lanes_mass]; rfl
  have hf : ∀ j ∈ Ico 0 (0+2^5), Approx (warp r j) (warpMass r j) 8 := by
    intro j hj
    exact (first_tree hu hs (mem_Ico.mp hj).2 ord mono).1
  obtain ⟨_,e,v⟩ := tree (D:=18) (h:=5) (a:=0) ord mono hf (zero_approx _)
    (le_of_eq ((zero_add _).trans he)) hs (by decide) (by decide)
  simp only [zero_add,Nat.Ico_zero_eq_range,mem_range] at e
  rw [he] at v
  refine ⟨e,v.trans ?_⟩
  norm_num
  linarith

end
end Lachesis.SpeculativeTree.Scan
