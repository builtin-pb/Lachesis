import Kernels.SpeculativeTree.ScanCost

/-! # Inclusive cuts in the coordinates of the full row -/

namespace Lachesis.SpeculativeTree
open Finset Scan

theorem inclusive_cut (r : Nat → Nat) {c z : Nat} (lo : 4096*c ≤ z) (hi : z < 4096*(c+1)) :
    inclusive r z = cut (fun i => r (4096*c+i)) (z-4096*c) := by
  unfold inclusive cut base lanes warps warp four part
  simp only [show z/4096 = c by omega,show z/4%1024 = (z-4096*c)/4 by omega,
    show z%4 = (z-4096*c)%4 by omega,Nat.add_assoc]

theorem scanBound {r : Nat → Nat} {K c : Nat} (hu : ∀ z, r z < 0x7f800000)
    (hs : (∑ z ∈ Ico (4096*c) (4096*(c+1)), value (r z)) ≤ 3/2) :
    ScanBound r K c := by
  let f := fun i => r (4096*c+i)
  have hf : ∀ i, f i < 0x7f800000 := fun _ => hu _
  have total : ∑ z ∈ Ico (4096*c) (4096*(c+1)), value (r z) =
      ∑ j ∈ range 4096, value (f j) := by
    rw [sum_Ico_eq_sum_range,show 4096*(c+1)-4096*c = 4096 by omega]
  rw [total] at hs
  constructor
  · intro z lo hi
    rw [inclusive_cut r lo hi]
    exact (end_bounds hf hs (by omega : z-4096*c < 4096)).1
  intro zs ord len good
  have eq (z) (hz : z ∈ zs) :
      localError r c z = value (cut f (z-4096*c)) - ∑ j ∈ range (z-4096*c+1), value (f j) := by
    obtain ⟨lo,hi,_⟩ := good z hz
    rw [localError,inclusive_cut r lo hi,sum_Ico_eq_sum_range,show z+1-4096*c = z-4096*c+1 by omega]
  rw [total,List.map_congr_left eq]
  exact cost hf hs ord (φ:=fun z => z-4096*c) (fun _ _ h => Nat.sub_le_sub_right h _) len
    (fun z hz => by have := (good z hz).2.1; omega)

end Lachesis.SpeculativeTree
#print axioms Lachesis.SpeculativeTree.scanBound
