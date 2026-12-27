import Kernels.DeepSeekRouter.Sync.Positions

/-! # No first stalled grid

In either grid suppose there is a blocked wait. Take the least rank
that some thread of the grid has not reached. A finished thread reached
all ranks. A waiting thread reached its own rank, at which some peer had
to be behind. By minimality its own rank cannot be smaller either. -/

namespace Lachesis.Router.Stall
open Front Exec Meet

variable {g : Gate} {S : Launches} {A B : Launched} (σ : Stall g S A B) {n : Nat}

private theorem impossible (ρ : σ.Round n)
    (supply : ∀ t : S.Thread, t.1.val = n → ∃ test, ∃ P : σ.H.Prefix t test, Agenda P) :
    False := by
  classical
  have delayed (t : S.Thread) (ht : t.1.val = n) (b : σ.E) (h : σ.Waiting t b) : σ.Halt t := by
    obtain ⟨_,_,p⟩ := supply t ht
    exact σ.halt ρ ht p h
  let missing (r : Nat) := ¬∀ u : S.Thread, u.1.val = n → σ.H.Reached u r
  have witness : ∃ r, missing r := by
    obtain ⟨t,ht,b,h⟩ := ρ.pending
    obtain ⟨r,_,no⟩ := delayed t ht b h
    exact ⟨r,fun all => no fun u hu => all u (hu.trans ht)⟩
  apply Nat.find_spec witness
  intro t ht
  rcases ρ.peers t ht with done|⟨b,h⟩
  · obtain ⟨_,_,p⟩ := supply t ht
    exact σ.finished_reached done p _
  obtain ⟨r,reach,no⟩ := delayed t ht b h
  exact reach.lower (Nat.find_min' witness (show missing r from
    fun all => no fun u hu => all u (hu.trans ht)))

theorem producer_impossible (ρ : σ.Round 0) {T : Producer.Tracks σ.H}
    (E : Producer.Election T) (clear : ∀ t : S.Thread, t.1.val = 0 → (T t).Clear) : False :=
  σ.impossible ρ (fun t ht => ⟨_,_,Agenda.producer E ht (clear t ht)⟩)

theorem cluster_impossible (ρ : σ.Round 1)
    (supply : ∀ t : S.Thread, t.1.val = 1 →
      ∃ P : Cluster.Start σ.H t, Nonempty (Cluster.Survey P) ∧ P.Clear) : False := by
  apply σ.impossible ρ
  intro t ht
  obtain ⟨P,⟨D⟩,clear⟩ := supply t ht
  exact ⟨_,P,Agenda.cluster D ht clear⟩

end Lachesis.Router.Stall
#print axioms Lachesis.Router.Stall.producer_impossible
#print axioms Lachesis.Router.Stall.cluster_impossible
