import Kernels.TopkMask.RangeGroups
import Kernels.TopkMask.RangeOrder

/-! # The state inherited by any active launch

For an earlier grid we have all the performed events and the entire
script. The three-block protocol then returns the state, assuming only
that its own predecessors did the same. -/

namespace Lachesis.TopkMask.History
open Front
variable {S : Launches}

theorem ready_before (H : History S) (T : ∀ t, H.Trace t) (F : ∀ t, (T t).Finish)
    (κ : Fin S.launches.length)
    (earlier : ∀ u : S.Thread, u.1.val < κ.val → H.Present u ∧
      (T u).path.count = (T u).seq.full.length)
    (make : ∀ κ' : Fin S.launches.length, ∀ g < groups S.launches[κ'].ℓ,
      (∀ j < κ'.val, Ready H.X j) →
      (∀ t : S.Thread, t.1 = κ' → H.Present t ∧ (T t).path.count = (T t).seq.full.length) →
      ∃ A phase cta N, H.Group κ' (rawCounter κ'.val g) (counter g) A phase cta N ∧
        H.Exits κ' g T F A phase cta N ∧ H.Releases κ' g T F A ∧
        ∀ u < 256, ∀ s < 3, ∃ n D, Radix.Timeline T F κ' g u s n D) :
    ∀ j < κ.val, Ready H.X j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    let prev : Fin S.launches.length := ⟨j,hj.trans κ.isLt⟩
    apply H.ready_of_groups T F prev
    intro g hg
    refine make prev g hg (fun i hi => ih i hi (hi.trans hj)) ?_
    intro t ht
    exact earlier t (by rw [ht]; exact hj)

end Lachesis.TopkMask.History
#print axioms Lachesis.TopkMask.History.ready_before
