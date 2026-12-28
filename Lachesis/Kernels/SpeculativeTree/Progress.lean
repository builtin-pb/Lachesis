import Kernels.SpeculativeTree.FineStall
import Kernels.SpeculativeTree.Stop
import Kernels.SpeculativeTree.Round

/-! # The first unfinished launch cannot leave a wait unanswered -/

namespace Lachesis.SpeculativeTree.Stall
open Front
variable {S : Launches} {n : Nat} {calls : Nat → Batch}

theorem impossible (σ : Stall S n calls) (P : Fine.Plans σ.H) (ok : P.Aligned)
    (full : ∀ (t : S.Thread) (ht : t.1.val%3 = 2), σ.H.Present t →
      (P.atThread t ht).lane.cut = (σ.H.runs t).length)
    (before : ∀ (t : S.Thread) (ht : t.1.val%3 = 2) ⦃e i k y⦄,
      σ.H.X.ev e = .own t (t,i) k y → i ≤ (P.atThread t ht).lane.cut) :
    False := by
  have terminal : σ.Terminal := by
    intro t present z run stop
    exact σ.H.stopped P σ.accepts t present (fun ht => full t ht present) run stop
  obtain ⟨k,_,rk⟩ := σ.round terminal
  apply σ.no_round rk σ.H.transfers P
  intro t ht _
  exact ⟨fun _ _ he => ok t ht he (.inr (.inl rfl)),
    fun _ _ _ _ _ he => before t ht he,
    fun _ _ _ _ _ he hb => ok t ht he (.inl hb)⟩

end Lachesis.SpeculativeTree.Stall
