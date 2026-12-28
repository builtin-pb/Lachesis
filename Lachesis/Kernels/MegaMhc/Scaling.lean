import Model.Approx

/-! # Error from the four-way scaling

Start at the same sixteen rounded affine logits as `Scaling.Sinkhorn`.
The target is the finite iteration, including both uses of epsilon.
See scaling.md for the estimates and why the row and column bounds differ. -/

namespace Lachesis.MegaMhc.Scaling
open Lachesis.Float (f32)

noncomputable section

def value (x : Nat) : ℝ := ((f32.ex false x).toRat : ℝ)

/-- Add epsilon to every row softmax entry, then scale columns.
Each further pass scales rows and then columns. -/
def ideal (n eps : Nat) (logits : Nat → Nat → Nat) : Nat → Nat → ℝ :=
  let e := value eps
  let a (i j : Nat) := Real.exp (value (logits i j))
  let first (i j : Nat) := a i j / (∑ k ∈ Finset.range 4, a i k) + e
  let cols (z : Nat → Nat → ℝ) (i j : Nat) := z i j / ((∑ k ∈ Finset.range 4, z k j) + e)
  let pass (z : Nat → Nat → ℝ) := cols fun i j => z i j / ((∑ k ∈ Finset.range 4, z i k) + e)
  pass^[n - 1] (cols first)

/-- Pointwise absolute error at ideal weight w for row logit spread at most D. -/
def radius (n : Nat) (D w : ℝ) : ℝ :=
  let t := 2 * (n : ℝ) - 1
  let h := t * (1.3 + 0.3 * D + (t - 1) / 8)
  w * (0.5 + 2.01 * h * (1 - w)) / 10^6

def SpreadAtMost (logits : Nat → Nat → Nat) (D : ℝ) : Prop :=
  ∀ i < 4, ∀ j < 4, ∀ k < 4, |value (logits i j) - value (logits i k)| ≤ D

/-- The four weights into each output stream, after any positive pass count.
At ordinary epsilon the caller need only see one non-NaN combination weight
among the sixteen for this token. The second alternative covers tiny or zero
epsilon given finite logits of bounded spread. -/
def Gain (eps : Nat) (logits out : Nat → Nat → Nat) : Prop :=
  (f32.ex false eps).fin → 0 ≤ value eps →
  ((1677724 / 2^149 ≤ value eps ∧
      ∃ i < 4, ∃ j < 4, (f32.model (out i j)).isNaN = false) ∨
    ((∀ i < 4, ∀ j < 4, (f32.ex false (logits i j)).fin = true) ∧
      SpreadAtMost logits 85)) →
    ∀ j < 4, (∀ i < 4, (f32.ex false (out i j)).fin = true ∧ 0 ≤ value (out i j)) ∧
      (∑ i ∈ Finset.range 4, value (out i j)) ≤ 1 + 0.5 / 10^6

/-- Both imbalances include the residual after exactly n passes.
All four coefficients entering each output stream are positive. -/
def Accurate (n eps : Nat) (logits out : Nat → Nat → Nat) : Prop :=
  1 ≤ n → n ≤ 20 → (f32.ex false eps).fin →
  1 / 2^21 ≤ value eps → value eps ≤ 1 / 2^18 →
  (∀ i < 4, ∀ j < 4, (f32.ex false (logits i j)).fin = true) →
  ∀ D : ℝ, D ≤ 65 → SpreadAtMost logits D →
    let w := ideal n eps logits
    let y := fun i j => value (out i j)
    (∀ i < 4, ∀ j < 4, (f32.ex false (out i j)).pos = true ∧
      |y i j - w i j| ≤ radius n D (w i j)) ∧
    (∀ i < 4, |(∑ j ∈ Finset.range 4, y i j) - 1| ≤
      |(∑ j ∈ Finset.range 4, w i j) - 1| + ∑ j ∈ Finset.range 4, radius n D (w i j)) ∧
    (∀ j < 4, |(∑ i ∈ Finset.range 4, y i j) - 1| ≤
      1.002 * |(∑ i ∈ Finset.range 4, w i j) - 1| + 0.5 / 10^6)

end

end Lachesis.MegaMhc.Scaling
