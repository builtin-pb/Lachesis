import Kernels.FA4Backward.Main.PulseRank

/-! # Thread 256 fills a local and two remote seats

An expectation on the peer and completion of the transfer are
separate. Neither ordering of those two is assumed. -/

namespace Lachesis.Backward.Main.Pulse
open Front Setup Exec Load

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

variable {S : Launches} {D : Setup S} {t u : S.Thread} {H : History S}
  {pos : S.Thread → Nat → Nat} {a e q : H.E} {w : Word} {i j n m c p k r : Nat}

open Main.Compute

private theorem transfer (h : Active D t) (hw : 4 ≤ warp t ∧ warp t < 12)
    (hi : i < work D t) (tx : tid t%256 = 0) (hk : k < 3) :
    Ticket D t 344 (if k = 1 then block t else Issuer.other t) i k := by
  have ht : tid t = 256 := by unfold warp at hw; omega
  refine ⟨⟨⟨h,by decide,hk,fun e => False.elim (by revert e; decide),?_,?_,?_⟩,hi,
    fun e => False.elim (by revert e; decide),?_⟩,?_⟩
  · by_cases hk : k = 1
    · subst k; rfl
    simp [source,hk]
    unfold peer base Issuer.other Issuer.rank
    omega
  · change warp t = 8
    rw [warp,ht]
  · change lane t = 0
    rw [lane,ht]
  · intro _ _
    change Pulse.send D t 344 i k < (Compute.iteration D t i).length
    simp only [Pulse.send,Compute.iteration,Compute.send,a2740,gate,tx,↓reduceIte,a2743,
      List.length_append,List.length_cons,List.length_nil]
    split_ifs <;> omega
  apply (ds_test hw hi).checked (by decide)
  change (statBook D t).baseAt i + dsIndex D t i <
    (statBook D t).baseAt i + Pulse.send D t 344 i k
  simp only [dsIndex,Pulse.send,highActs,reuse,List.length_append,List.length_cons,List.length_nil]
  split_ifs <;> omega

theorem exchanged (h : Active D t) (hw : 4 ≤ warp t ∧ warp t < 12)
    (hi : i < work D t) (tx : tid t%256 = 0) (hk : k = 0 ∨ k = 2) :
    Ticket D t 344 (Issuer.other t) i k := by
  rcases hk with rfl|rfl
  · exact transfer h hw hi tx (by decide : 0 < 3)
  exact transfer h hw hi tx (by decide : 2 < 3)

theorem local_vote (h : Active D t) (hw : 4 ≤ warp t ∧ warp t < 12)
    (hi : i < work D t) (tx : tid t%256 = 0) :
    Ticket D t 344 (block t) i 1 :=
  transfer h hw hi tx (by decide : 1 < 3)

theorem Label.atIndex {x : Act} (h : Label D t i x) (eq : j = i) : Label D t j x :=
  eq.symm ▸ h

theorem exchange (h : Active D t) (hw : 4 ≤ warp t ∧ warp t < 12)
    (hi : i < work D t) :
    Labeled D t ((statBook D t).baseAt i + (probabilities D t i ++ lowActs t i ++
      highActs t i ++ returned D t ++ writes t 132096 ++ a2735 t).length) (a2740 t) := by
  refine Tagged.optional fun tx => Tagged.cons (.inl .fence) (Tagged.cons
    (.inr ?_) (Tagged.cons (.inr ?_) (Tagged.one ?_)))
  · exact .post (local_vote h hw hi tx) rfl rfl (.inl ⟨rfl,rfl⟩)
  · exact .post (exchanged h hw hi tx (.inl rfl)) rfl rfl (.inr rfl)
  exact .exchange (exchanged h hw hi tx (.inr rfl))

end Lachesis.Backward.Main.Pulse
#print axioms Lachesis.Backward.Main.Pulse.exchange
