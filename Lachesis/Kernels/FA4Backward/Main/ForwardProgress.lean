import Kernels.FA4Backward.Main.ForwardTerminal
import Kernels.FA4Backward.Main.ForwardInner

/-! # Progress of the paired backward kernel

In a stalled graph with the preprocess complete, each active main
thread must have finished, including its asynchronous work.
`Cluster.rounds D σ.sound` supplies the script embeddings.

`Forward.clock` proves by induction on synchronized prefixes that
every required phase has all its arrivals. The role lemmas below
exclude a stalled test of such a phase, even at a ring turnover.
`Forward.resolved` then closes the aligned instructions, counted
barriers, allocation protocol and exit. -/

namespace Lachesis.Backward.Main
open Front Setup Script

variable {S : Launches} {D : Setup S} {σ : Stall S} {t : S.Thread}
  {pos : S.Thread → Nat → Nat}

namespace Forward

theorem poll_progress (ticks : ∀ r, Clock σ D pos r) : Polls σ D pos (inside D) := by
  intro t i h mid poll
  by_cases low : warp t < 4
  · exact reduced ticks h low poll
  by_cases high : warp t < 12
  · exact computed ticks h ⟨le_of_not_gt low,high⟩ poll
  by_cases issue : warp t = 12
  · exact emitted ticks h issue mid poll
  by_cases load : warp t = 13
  · exact drained ticks h load poll
  by_cases relay : warp t = 14
  · exact relayed ticks h relay poll
  exact idle ticks h (by omega) poll

end Forward

theorem progress (before : σ.Earlier 1)
    (emb : ∀ t, Active D t →
      (schedule (actions D) (finish D) t).Embedding σ.H t (actions D t) (pos t))
    (h : Active D t) : σ.Done t ∧ σ.Finished t :=
  Forward.resolved before emb (Forward.poll_progress (Forward.clock before emb)) h

end Lachesis.Backward.Main
#print axioms Lachesis.Backward.Main.progress
