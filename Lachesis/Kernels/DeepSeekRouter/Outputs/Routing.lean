import Kernels.DeepSeekRouter.Outputs.Last
import Kernels.DeepSeekRouter.Cluster.Delivery

/-! # Caller-visible routing from the two families of traces -/

namespace Lachesis.Router.Cluster.Watch
open Front

variable {g : Gate} {S : Launches} {A B : Launched} {H : History g S A B}
    {T : Producer.Tracks H} (D : Watch H)

include D in
theorem routing (E : Producer.Election T) (V : Values A.ℓ) (weight : Nat → Nat)
    (ticket : Tickets A.ℓ V.expert V.ticket) (del : E.Delivered V.expert weight)
    (full : S.prog.Executes H.runs H.X)
    (all : ∀ t : S.Thread, t.1.val = 1 → ∃ R : Trace t V weight, Complete H R ∧ Seen H t R.events) :
    ∃ back, Routing A.ℓ V.expert H.X g weight V.place back := by
  have seen (t : S.Thread) (ht : t.1.val=1) : ∃ R : Trace t V weight, Seen H t R.events := by
    obtain ⟨R,_,h⟩ := all t ht
    exact ⟨R,h⟩
  refine Cluster.routing H V weight ticket ?_ (D.stores_final ticket full seen)
    del.selected del.ids ?_ ?_ (D.confined seen E)
  · intro t ht
    obtain ⟨R,h,_⟩ := all t ht
    exact ⟨R,h⟩
  · intro i hi
    obtain ⟨size,lo,high,_⟩ := del.records i hi
    have small : V.expert i < 65536 := by
      have h := del.ids (i/8) (by omega)
      have eq : 8*(i/8)+i%8=i := by omega
      rcases h with live|pad
      · have v := live (i%8) (by omega);rw [eq] at v;omega
      have v := pad (i%8) (by omega);rw [eq] at v;omega
    exact ⟨size,History.packed small size (D.preserved seen lo (.inr rfl))
      (D.preserved seen high (.inr rfl))⟩
  intro i hi
  exact (D.preserved seen (del.scratch i hi) (.inl rfl)).final rfl (by decide)

#print axioms routing
end Lachesis.Router.Cluster.Watch
