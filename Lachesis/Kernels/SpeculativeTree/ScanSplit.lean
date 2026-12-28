import Kernels.SpeculativeTree.ScanTree
import Kernels.SpeculativeTree.ScanFour
import Kernels.SpeculativeTree.CoarseBound

/-! # The scan error at each cut, including errors inherited across warps -/

namespace Lachesis.SpeculativeTree.Scan
noncomputable section
open Finset Lachesis.Float

/-- The argument r here starts at the beginning of one chunk. -/
def part (r : Nat → Nat) (t n : Nat) := sequential (fun i => r (4*t+i)) n
def four (r : Nat → Nat) (t : Nat) := part r t 4
def warp (r : Nat → Nat) (w : Nat) := balanced (four r) 5 (32*w)
def lanes (r : Nat → Nat) (t : Nat) := exclusive (four r) t 5 (32*(t/32)) 0
def warps (r : Nat → Nat) (w : Nat) := exclusive (warp r) w 5 0 0
def base (r : Nat → Nat) (t : Nat) := fp .add (lanes r t) (warps r (t/32))
def cut (r : Nat → Nat) (i : Nat) := fp .add (base r (i/4)) (part r (i/4) (i%4+1))

def laneMass (r : Nat → Nat) (t : Nat) := ∑ j ∈ range 4, value (r (4*t+j))
def warpMass (r : Nat → Nat) (w : Nat) := ∑ t ∈ Ico (32*w) (32*w+32), laneMass r t

theorem lanes_mass (r : Nat → Nat) (t : Nat) :
    ∑ u ∈ range t, laneMass r u = ∑ i ∈ range (4*t), value (r i) := by
  induction t with
  | zero => simp
  | succ t ih => rw [sum_range_succ, ih, Nat.mul_succ, sum_range_add]; rfl

theorem warps_mass (r : Nat → Nat) (w : Nat) :
    ∑ v ∈ range w, warpMass r v = ∑ t ∈ range (32*w), laneMass r t := by
  simpa only [warpMass, zero_add, Nat.mul_succ, Nat.Ico_zero_eq_range] using
    sum_blocks (laneMass r) 0 32 w

theorem prefix_mass (r : Nat → Nat) (i : Nat) :
    (∑ w ∈ range (i/4/32), warpMass r w) +
    (∑ t ∈ Ico (32*(i/4/32)) (i/4), laneMass r t) +
    (∑ j ∈ range (i%4+1), value (r (4*(i/4)+j))) =
      ∑ j ∈ range (i+1), value (r j) := by
  rw [warps_mass, sum_Ico_eq_sub _ (show 32*(i/4/32) ≤ i/4 by omega),
    add_sub_cancel, lanes_mass, ← sum_range_add, show 4*(i/4)+(i%4+1) = i+1 by omega]

private theorem partial_sum {t n : Nat} {f g : Nat → ℝ} (ht : t < n)
    (earlier : ∀ j < t, f j = g j) (later : ∀ j, t < j → f j = 0) :
    ∑ j ∈ range n, f j = (∑ j ∈ range t, g j) + f t := by
  rw [← sum_subset (range_mono (show t+1 ≤ n from ht))
    (show ∀ j ∈ range n, j ∉ range (t+1) → f j = 0 from fun j _ hj =>
      later j (by simp only [mem_range] at hj; omega)), sum_range_succ]
  exact congrArg (· + f t) (sum_congr rfl fun j hj => earlier j (mem_range.mp hj))

theorem lanes_delta (r : Nat → Nat) {i : Nat} (hi : i < 4096) :
    ∑ t ∈ range 1024, localDelta (fun j => r (4*t+j)) 4 (i+1-4*t) =
      (∑ t ∈ range (i/4), value (four r t)) + value (part r (i/4) (i%4+1)) -
      ∑ j ∈ range (i+1), value (r j) := by
  rw [partial_sum (t := i/4) (g := fun t => value (four r t) - laneMass r t) (by omega)]
  · rw [sum_sub_distrib, lanes_mass, localDelta, show min (i+1-4*(i/4)) 4 = i%4+1 by omega]
    have h := sum_range_add (fun j => value (r j)) (4*(i/4)) (i%4+1)
    rw [show 4*(i/4)+(i%4+1) = i+1 by omega] at h
    rw [h]
    unfold part
    ring
  · intro j hj
    rw [localDelta, min_eq_right (show 4 ≤ i+1-4*j by omega)]
    rfl
  · intro j hj
    rw [show i+1-4*j = 0 by omega]
    simp [localDelta,sequential,show value 0 = 0 from f32_zero]

theorem warps_delta (r : Nat → Nat) {t : Nat} (ht : t < 1024) :
    ∑ w ∈ range 32, delta (four r) 5 (32*w) 0 t =
      (∑ w ∈ range (t/32), value (warp r w)) + value (lanes r t) -
      ∑ j ∈ range t, value (four r j) := by
  let g := fun w => value (warp r w) - ∑ j ∈ Ico (32*w) (32*w+32), value (four r j)
  rw [partial_sum (t := t/32) (g := g) (by omega)]
  · unfold g
    rw [sum_sub_distrib,delta,ite_eq_right (by omega : ¬t < 32*(t/32)),
      ite_eq_left (by omega : t < 32*(t/32)+2^5), show value 0 = 0 from f32_zero]
    have h := sum_blocks (fun j => value (four r j)) 0 32 (t/32)
    simp only [zero_add, Nat.mul_succ, Nat.Ico_zero_eq_range] at h
    rw [h,sum_Ico_eq_sub _ (show 32*(t/32) ≤ t by omega)]
    unfold lanes
    ring
  · intro j hj
    rw [delta,ite_eq_right (by omega : ¬t < 32*j),ite_eq_right (by omega : ¬t < 32*j+2^5)]
    rfl
  · intro j hj
    rw [delta,ite_eq_left (by omega : t < 32*j)]

end
end Lachesis.SpeculativeTree.Scan
