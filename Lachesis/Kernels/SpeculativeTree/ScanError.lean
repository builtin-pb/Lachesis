import Kernels.SpeculativeTree.ScanValues

/-! # Charging the two additions after the exclusive scans -/

namespace Lachesis.SpeculativeTree.Scan
noncomputable section
open Finset Lachesis.Float

local notation "ε" => (1.000002 / 2^24 : ℝ)

variable {r : Nat → Nat}

theorem decompose (r : Nat → Nat) {i : Nat} (hi : i < 4096) :
    value (cut r i) - ∑ j ∈ range (i+1), value (r j) =
      (∑ t ∈ range 1024, localDelta (fun j => r (4*t+j)) 4 (i+1-4*t)) +
      (∑ w ∈ range 32, delta (four r) 5 (32*w) 0 (i/4)) +
      delta (warp r) 5 0 0 (i/4/32) +
      roundError (lanes r (i/4)) (warps r (i/4/32)) +
      roundError (base r (i/4)) (part r (i/4) (i%4+1)) := by
  rw [lanes_delta r hi,warps_delta r (by omega : i/4 < 1024),delta,
    ite_eq_right (by omega : ¬i/4/32 < 0),ite_eq_left (by omega : i/4/32 < 0+2^5),
    show value 0 = 0 from f32_zero,Nat.Ico_zero_eq_range]
  unfold cut base roundError warps
  ring

theorem end_bounds (hu : ∀ i, r i < 0x7f800000) (hs : (∑ i ∈ range 4096, value (r i)) ≤ 3/2)
    {i : Nat} (hi : i < 4096) :
    (cut r i < 0x7f800000 ∧ value (cut r i) ≤ 2) ∧
    |roundError (lanes r (i/4)) (warps r (i/4/32))| ≤ ε * ∑ j ∈ range 4096, value (r j) ∧
    |roundError (base r (i/4)) (part r (i/4) (i%4+1))| ≤ ε * ∑ j ∈ range 4096, value (r j) := by
  have hw : i/4/32 < 32 := by omega
  have hl := ((first_tree hu hs hw (zs:=[]) (by simp) monotone_id).2.1 (i/4)
    (mem_Ico.mpr (by omega))).mono (by decide : 13 ≤ 18)
  have hr := (second_tree hu hs (zs:=[]) (by simp) monotone_id).1 _ hw
  have hp := (part_approx hu hs (by omega : i/4 < 1024) (by omega : i%4+1 ≤ 4)).mono
    (by decide : 3 ≤ 19)
  have he := prefix_mass r i
  rw [add_comm (∑ w ∈ range (i/4/32), warpMass r w)] at he
  have hcut := he.le.trans (sum_le_sum_of_subset_of_nonneg
    (range_mono (show i+1 ≤ 4096 from hi)) (fun j _ _ => (unsigned_fin (hu j)).2))
  have hbase := (le_add_of_nonneg_right hp.nonneg).trans hcut
  have last := (hl.add hr (hbase.trans hs) (by decide))
  have res := last.add hp (hcut.trans hs) (by decide)
  exact ⟨⟨res.word,res.upper (hcut.trans hs) (by decide)⟩,
    (hl.local_error hr (hbase.trans hs) (by decide)).trans
      (mul_le_mul_of_nonneg_left hbase (by positivity)),
    (last.local_error hp (hcut.trans hs) (by decide)).trans
      (mul_le_mul_of_nonneg_left hcut (by positivity))⟩

end
end Lachesis.SpeculativeTree.Scan
