import Kernels.SpeculativeTree.Variation
import Mathlib.Algebra.BigOperators.Intervals

/-! # Errors contributed by one scan tree

Before a subtree, its contribution is zero. Inside it, use the exclusive
scan with the actual incoming value. Beyond it, only its balanced sum
matters. Thus the downsweep addition at a fork affects the right child
interval, and the upsweep addition affects the following suffix. -/

namespace Lachesis.SpeculativeTree.Scan
noncomputable section
open Finset

def roundError (x y : Nat) : ℝ :=
  value (fp .add x y) - (value x + value y)

def delta (f : Nat → Nat) (h a s i : Nat) : ℝ :=
  if i < a then 0
  else if i < a+2^h then
    value (exclusive f i h a s) - value s - ∑ j ∈ Ico a i, value (f j)
  else value (balanced f h a) - ∑ j ∈ Ico a (a+2^h), value (f j)

theorem delta_leaf (f : Nat → Nat) (a s i : Nat) : delta f 0 a s i = 0 := by
  unfold delta
  simp only [pow_zero, exclusive, balanced, Nat.Ico_succ_singleton, sum_singleton]
  split_ifs <;> first | rfl | simp [show i = a by omega] | ring

theorem delta_fork (f : Nat → Nat) (h a s i : Nat) :
    let b := a+2^h
    let c := b+2^h
    let l := balanced f h a
    let r := balanced f h b
    delta f (h+1) a s i =
      (delta f h a s i + delta f h b (fp .add s l) i) +
        ((if b ≤ i ∧ i < c then roundError s l else 0) +
          (if c ≤ i then roundError l r else 0)) := by
  have hp : 0 < (2:Nat)^h := by positivity
  have width : a + 2^(h+1) = a + 2^h + 2^h := by rw [pow_succ]; omega
  dsimp only
  simp only [delta, width, exclusive, balanced, roundError]
  by_cases h₀ : i < a
  · simp [h₀, show i < a+2^h by omega, show ¬a+2^h ≤ i by omega, show ¬a+2^h+2^h ≤ i by omega]
  by_cases h₁ : i < a+2^h
  · simp [h₀,h₁, show i < a+2^h+2^h by omega, not_le.mpr h₁, show ¬a+2^h+2^h ≤ i by omega]
  by_cases h₂ : i < a+2^h+2^h
  · simp only [h₀,h₁,h₂,not_le.mpr h₂,le_of_not_gt h₁, ↓reduceIte, and_self]
    rw [← sum_Ico_consecutive (fun j => value (f j)) (Nat.le_add_right a (2^h)) (le_of_not_gt h₁)]
    ring
  simp only [h₀,h₁,h₂,le_of_not_gt h₂, ↓reduceIte, and_false]
  rw [← sum_Ico_consecutive (fun j => value (f j)) (Nat.le_add_right a (2^h))
    (Nat.le_add_right _ (2^h))]
  ring

end
end Lachesis.SpeculativeTree.Scan
