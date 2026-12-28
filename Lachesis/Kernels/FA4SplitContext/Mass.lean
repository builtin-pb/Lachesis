import Kernels.FA4SplitContext.Ratio
import Kernels.FA4SplitContext.Tile

/-! # Joining the exact sums and the errors

The scaled mass and scaled numerator of a piece use the same units.
Summing the errors charges the weighted absolute mean once, independent
of how many other pieces contain a large value.
-/

namespace Lachesis.FA4SplitContext
open Finset Front

variable {c : Call} {p f a : Launched} {b : Nat}

theorem Host.sum_pieces (H : Host c p f a) (hb : b < c.batch) (g : Nat → ℝ) :
    (∑ s ∈ range (c.count b), ∑ j ∈ c.piece b (c.count b) s, g j) =
    ∑ j ∈ range (c.nk b), g j := by
  have part := (H.partition hb).2
  let P := c.piece b (c.count b)
  have all : (range (c.count b)).biUnion P = range (c.nk b) := by
    ext j
    rw [mem_biUnion,mem_range]
    constructor
    · rintro ⟨s,_,h⟩
      exact (mem_Ico.mp h).2.trans_le (min_le_left _ _)
    · intro h
      obtain ⟨s,⟨hs,hj⟩,_⟩ := part j h
      exact ⟨s,mem_range.mpr hs,hj⟩
  have dis : Set.PairwiseDisjoint (↑(range (c.count b))) P := by
    intro s hs t ht ne
    apply disjoint_left.mpr
    intro j hsj htj
    have hj := (mem_Ico.mp hsj).2.trans_le (min_le_left _ _)
    exact ne ((part j hj).unique ⟨mem_range.mp hs,hsj⟩ ⟨mem_range.mp ht,htj⟩)
  rw [← all, sum_biUnion dis]

namespace Error

/-- Signed values are allowed. g is the reference contribution and
e is the charge allocated to that key. -/
theorem join (H : Host c p f a) (hb : b < c.batch) {g e : Nat → ℝ}
    {r : Nat → ℝ} {x δ : ℝ}
    (each : ∀ s < c.count b, |r s - ∑ j ∈ c.piece b (c.count b) s, g j| ≤
      ∑ j ∈ c.piece b (c.count b) s, e j)
    (last : |x - ∑ s ∈ range (c.count b), r s| ≤ δ) :
    |x - ∑ j ∈ range (c.nk b), g j| ≤ δ + ∑ j ∈ range (c.nk b), e j := by
  rw [← H.sum_pieces hb g, ← H.sum_pieces hb e]
  refine (abs_sub_le _ (∑ s ∈ range (c.count b), r s) _).trans (add_le_add last ?_)
  rw [← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s hs => each s (mem_range.mp hs))

theorem whole (H : Host c p f a) (hb : b < c.batch) (k : KLaunch) (i h e : Nat) :
    let z := ∑ j ∈ range (c.nk b), weight c k b i h j
    let p := fun j => weight c k b i h j / z
    let v := fun j => number c k .v (c.k b+j) h e
    0 < z ∧ (∑ j ∈ range (c.nk b), p j) = 1 ∧
      |∑ j ∈ range (c.nk b), p j * v j| ≤ ∑ j ∈ range (c.nk b), p j * |v j| := by
  intro z p v
  have pos (j) : 0 < weight c k b i h j := by unfold weight; positivity
  have hz : 0 < z := sum_pos (fun j _ => pos j) ⟨0, mem_range.mpr (H.nk_bounds hb).1⟩
  refine ⟨hz,?_,(abs_sum_le_sum_abs _ _).trans ?_⟩
  · dsimp only [p]
    rw [← sum_div]
    exact div_self hz.ne'
  · apply sum_le_sum
    intro j _
    rw [abs_mul, abs_of_pos (show 0 < p j from div_pos (pos j) hz)]

end Error
end Lachesis.FA4SplitContext
