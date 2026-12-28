import Kernels.FA4Backward.Main.ExchangePublication
import Kernels.FA4Backward.Main.ExchangeRelay

/-! # The local dS half uses the CTA's own vote at +344

The transmitter has passed the last barrier and crossed the shared
proxy. Its vote and the peer's incoming completion meet at W14. -/

namespace Lachesis.Backward.Main.Exchange
open Front Setup Exec Script Load

set_option maxRecDepth 12000
set_option maxHeartbeats 1100000

variable {S : Launches} {D : Setup S} {H : History S}
  {pos : S.Thread → Nat → Nat} {e : H.E} {i c : Nat}

theorem Handoff.advertised (path : Evidence D H pos) (ack : Handoff D H pos c i e) :
    Advertised D H pos c i e := by
  obtain ⟨u,q,n,v,hu,ct,turn,read,ask,via⟩ := ack.via
  subst c
  obtain ⟨t,ht,same,id⟩ := Life.peer (c:=block u) hu rfl (by decide : 256 < 512)
  have hw : 4 ≤ warp t ∧ warp t < 12 := by unfold warp; omega
  have tx : tid t%256 = 0 := by omega
  have hi := turn.trans_eq (work_eq D same.symm)
  have ticket := Pulse.local_vote ht hw hi tx
  have hit := (publish_cut hw hi tx).2.2
  rw [same] at ticket hit
  obtain ⟨a,x,ev,sync⟩ := received path hu (.inr same) ticket rfl hit ask read
  have lt : proxyAt D t i < Pulse.sendAt D t 344 i 1 := by
    change proxyAt D t i < (statBook D t).baseAt i + Pulse.send D t 344 i 1
    simp [proxyAt,Pulse.send]
  have ad := advertise path ht hw hi tx ev (by simp [tcgen05,ev]) lt
  rw [same] at ad
  obtain ⟨b,m,f,hb,home,fence,paid,left⟩ := ad.via
  refine ⟨b,m,f,hb,home,fence,paid,?_⟩
  intro y mem live
  exact (left y mem live).trans ((sync.along y).trans (via y mem live))

end Lachesis.Backward.Main.Exchange
#print axioms Lachesis.Backward.Main.Exchange.Handoff.advertised
