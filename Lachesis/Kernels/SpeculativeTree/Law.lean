import Kernels.SpeculativeTree.LawWalk
import Kernels.SpeculativeTree.DrawLaw
import Kernels.SpeculativeTree.ScanBound

namespace Lachesis.SpeculativeTree
open Front MeasureTheory

/-- Total variation for one call of one request with thresholds 1 and 1,
distinct sibling tokens and independent continuous uniforms. The event A
may distinguish lengths, paths and trailing tokens. -/
theorem law {x : Batch} {k : KLaunch} (input : x.Inputs k) {b K : Nat} (hb : b < x.size)
    {δ : ℝ} (sampled : Sampling x b K δ) :
    ∀ A : Set (List Nat),
      let event := {u : Fin (x.nodes+1) → ℝ | emitted x b (ideal u) ∈ A}
      MeasurableSet event ∧
      |(uniforms x.nodes).real event - target (x.tree b) x.vocab x.depth 0 A| ≤
        budget x K δ := by
  exact law_of_drawBound input hb sampled (drawBound_of_scan input sampled scanBound)

end Lachesis.SpeculativeTree
