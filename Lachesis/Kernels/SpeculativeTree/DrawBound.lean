import Kernels.SpeculativeTree.Spec

namespace Lachesis.SpeculativeTree
open MeasureTheory
open scoped Classical

/-- A residual comparison weighted by its exact stopping probability.
One estimate pays for all cuts. The other saves up to half the support
term on a large residual. The last absolute term handles subnormal
product rounding at an individual visit. -/
def DrawBound (x : Batch) (b K : Nat) (δ : ℝ) : Prop :=
  ∀ w : Walk, w.stop < x.nodes → ∀ A : Set Nat,
    let r := residual (x.tree b) w x.vocab
    let S := mass (x.tree b) x.vocab w.stop
    let ρ := (∑ z ∈ Finset.range x.vocab, value (r z)) / S
    let h := ((min K 4096 + min K 1024 + 3*x.chunks + 165 : Nat) : ℝ) / 2^24
    let e := |ρ * (uniforms x.nodes).real {u | draw r x.vocab (ideal u) ∈ A} -
      ∑ z ∈ Finset.range x.vocab, if z ∈ A then value (r z) / S else 0|
    e ≤ ρ * (h + (K : ℝ)/2^24) + 1/2^140 ∧
    e ≤ ρ * (h + δ) + min ρ (1/2) * ((K : ℝ)/2^24) + 1/2^140

end Lachesis.SpeculativeTree
