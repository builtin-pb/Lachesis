import Kernels.SpeculativeTree.Spec

/-! # Piecewise errors at the interior cuts of one chunk -/

namespace Lachesis.SpeculativeTree
open Lachesis.Float (f32)

noncomputable section

/-- Positive variation starting at `a`, returning to zero at the end. -/
def variation (a : ℝ) : List ℝ → ℝ
  | [] => max 0 (-a)
  | b::bs => max 0 (b-a) + variation b bs

def localError (r : Nat → Nat) (c z : Nat) : ℝ :=
  value (inclusive r z) - ∑ i ∈ Finset.Ico (4096*c) (z+1), value (r i)

/-- The inclusive scan stays in range. Its interior cuts pay for each
shared error once, over the interval on which it occurs. -/
def ScanBound (r : Nat → Nat) (K c : Nat) : Prop :=
  (∀ z, 4096*c ≤ z → z < 4096*(c+1) →
    inclusive r z < 0x7f800000 ∧ value (inclusive r z) ≤ 2) ∧
  ∀ zs : List Nat, zs.Pairwise (· < ·) → zs.length ≤ K →
    (∀ z ∈ zs, 4096*c ≤ z ∧ z < 4096*(c+1) ∧ 0 < value (r z)) →
      variation 0 (zs.map (localError r c)) ≤
        ((min K 4096 + min K 1024 + 75 : Nat) : ℝ) * (1.000002 / 2^24) *
          ∑ z ∈ Finset.Ico (4096*c) (4096*(c+1)), value (r z)

end
end Lachesis.SpeculativeTree
