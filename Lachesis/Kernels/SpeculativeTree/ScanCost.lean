import Kernels.SpeculativeTree.ScanError

/-! # The cost of the scan on any increasing sublist of cuts -/

namespace Lachesis.SpeculativeTree.Scan
noncomputable section
open Finset

local notation "ε" => (1.000002 / 2^24 : ℝ)

variable {r : Nat → Nat} (hu : ∀ i, r i < 0x7f800000)
  (hs : (∑ i ∈ range 4096, value (r i)) ≤ 3/2)
  {zs : List Nat} {φ : Nat → Nat} (ord : zs.Pairwise (· < ·)) (mono : Monotone φ)

include hu hs ord mono

theorem threads_cost :
    variation 0 (zs.map fun z =>
      ∑ t ∈ range 1024, localDelta (fun j => r (4*t+j)) 4 (φ z+1-4*t)) ≤
      3 * ε * ∑ j ∈ range 4096, value (r j) := by
  apply (variation.sum _ zs (fun t z => localDelta (fun j => r (4*t+j)) 4 (φ z+1-4*t))).trans
  rw [← show 4*1024 = 4096 by decide, ← lanes_mass, mul_sum]
  apply sum_le_sum
  intro t ht
  have m : Monotone fun z => φ z+1-4*t := fun a b h => Nat.sub_le_sub_right
    (Nat.succ_le_succ (mono h)) _
  simpa only [laneMass, show 4-1 = (3:Nat) by decide, Nat.cast_ofNat] using
    lane_cost (f:=fun j => r (4*t+j)) ord m (fun _ _ => hu _) (le_refl 4)
      (lane_le hu hs (mem_range.mp ht))

theorem warps_cost :
    variation 0 (zs.map fun z => ∑ w ∈ range 32, delta (four r) 5 (32*w) 0 (φ z)) ≤
      36 * ε * ∑ j ∈ range 4096, value (r j) := by
  apply (variation.sum _ zs (fun w z => delta (four r) 5 (32*w) 0 (φ z))).trans
  rw [← show 4*(32*32) = 4096 by decide, ← lanes_mass, ← warps_mass, mul_sum]
  exact sum_le_sum fun w hw => (first_tree hu hs (mem_range.mp hw) ord mono).2.2

theorem cost {K : Nat} (len : zs.length ≤ K) (idx : ∀ z ∈ zs, φ z < 4096) :
    variation 0 (zs.map fun z => value (cut r (φ z)) - ∑ j ∈ range (φ z+1), value (r j)) ≤
      ((min K 4096 + min K 1024 + 75 : Nat) : ℝ) * ε * ∑ j ∈ range 4096, value (r j) := by
  have m₁ : Monotone (fun z => φ z/4) := fun _ _ h => Nat.div_le_div_right (mono h)
  have m₂ : Monotone (fun z => φ z/4/32) := fun _ _ h => Nat.div_le_div_right (m₁ h)
  have nn : 0 ≤ ε * ∑ j ∈ range 4096, value (r j) :=
    mul_nonneg (by positivity) (sum_nonneg fun j _ => (unsigned_fin (hu j)).2)
  have a := vadd (threads_cost hu hs ord mono) (warps_cost hu hs ord m₁)
  have b := vadd a (second_tree hu hs ord m₂).2
  have c := vadd b (groups (E:=fun t => roundError (lanes r t) (warps r (t/32))) (m:=1024)
    ord m₁ len (fun z hz => by have := idx z hz; omega) nn
    (fun z hz => (end_bounds hu hs (idx z hz)).2.1))
  have d := vadd c (groups (E:=fun i => roundError (base r (i/4)) (part r (i/4) (i%4+1)))
    ord mono len idx nn (fun z hz => (end_bounds hu hs (idx z hz)).2.2))
  rw [List.map_congr_left (fun z hz => decompose r (idx z hz))]
  apply d.trans
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_ofNat]
  exact le_of_eq (by ring)

end
end Lachesis.SpeculativeTree.Scan
