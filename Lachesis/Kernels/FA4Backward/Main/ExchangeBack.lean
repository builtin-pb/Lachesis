import Kernels.FA4Backward.Main.ExchangeSupply
import Kernels.FA4Backward.Main.LoadReadCompare
import Kernels.FA4Backward.Main.LoadReadRelease
import Kernels.FA4Backward.Main.PulseTickets

/-! # Return of the shared dS credit

Every compute lane passes the same credit before the proxy fence
and the first spill. The local vote reports completed dQ reads.
The peer vote reports the completed copy to its source. -/

namespace Lachesis.Backward.Main.Exchange
open Front Setup Exec Script
open FA4Causal (sm sm_eq)

set_option maxRecDepth 12000
set_option maxHeartbeats 1100000

variable {S : Launches} {D : Setup S} {t u : S.Thread} {H : History S}
  {pos : S.Thread → Nat → Nat} {e y o v w a q z : H.E} {i j k n m c d p r : Nat}
  {x : Ev Place} {l : Place}

variable {r' : Record} {st : List (Lachesis.Access Place Nat .unit)}
  {b : Lachesis.Access Place Nat .unit} {z' : Loc}
local notation "I" => ids S.Thread (Nat × Nat) (Nat × Nat) Place S.host

open FA4Causal (spot)
open Load
variable {g s h : Nat} {act : Act} {v' : Val} {rec : Record}

open Pulse (dsAt)
variable {rd : H.E}

def Notice (H : History S) (pos : S.Thread → Nat → Nat) (u : S.Thread)
    (D : Setup S) (i : Nat) (q : H.E) :=
  ∃ v, H.X.ev q = .own u (u,pos u (dsAt D u (i+1))) 1
    (.acc ⟨sharedBytes (block u) 104 8,
      .read (.strong .acquire .cluster) (.wait (.parity ((i+1)%2 == 0))) v⟩)

private theorem local_step (hw : warp t = 14) (el : lane t = leader D t) (hi : i+1 < work D t) :
    (actions D t)[Pulse.sendAt D t 104 i 0]? = some (Relay.giveLocal t) := by
  apply (Pulse.relay_exact D hw).get (i:=i) (x:=9) (Nat.lt_of_succ_lt hi)
  simp only [Pulse.relayBook,Relay.step,picked,gate,el,hi,↓reduceIte]
  rfl

private theorem peer_step (hw : warp t = 14) (el : lane t = leader D t) (hi : i+1 < work D t) :
    (actions D t)[Pulse.sendAt D t 104 i 1]? = some (Relay.giveBack t) := by
  apply (Pulse.relay_exact D hw).get (i:=i) (x:=5) (Nat.lt_of_succ_lt hi)
  simp only [Pulse.relayBook,Relay.step,picked,gate,el,hi,↓reduceIte]
  rfl

theorem previous_transfer {v : S.Thread} (path : Evidence D H pos)
    (x : Move D H pos v j o rd w a) (le : j ≤ i) (hu : Active D u)
    (hw : 4 ≤ warp u ∧ warp u < 12) (hi : i+1 < work D u)
    (ct : block u = block v)
    (past : H.Present u (pos u m)) (later : dsAt D u (i+1) < m) :
    ∃ q, Notice H pos u D i q ∧ H.X.ReportedTo rd q ∧ H.X.ReportedTo w q := by
  have paired : Pulse.base (Issuer.other v) = Pulse.base (block u) := by
    unfold Pulse.base Issuer.other Issuer.rank; omega
  obtain ⟨t,ht,rank,wt,el,span⟩ := Forward.chosen_at hu paired (by decide : 14 < 16)
  have time := hi.trans_eq span.symm
  have home : Issuer.other t = block u := by unfold Issuer.other Issuer.rank at rank ⊢; omega
  have ticket := Pulse.back_ticket ht wt time el
  have atSend := peer_step wt el time
  unfold Relay.giveBack at atSend
  rw [home] at ticket atSend
  obtain ⟨q,z,wait,ask⟩ := Tensor.acquired path hu past (by decide : 104 ∈ Pulse.offsets)
    (Pulse.ds_test hw hi) later
  obtain ⟨b,y,send,sync⟩ := received path hu (.inl rfl) ticket rfl atSend ask wait
  have cut : (Pulse.relayBook D t).baseAt i < Pulse.sendAt D t 104 i 1 := by
    change _ < (Pulse.relayBook D t).baseAt i + 5
    omega
  obtain ⟨r,_,test,ready⟩ := Tensor.acquired path ht ⟨_,_,_,send⟩ (by decide : 344 ∈ Pulse.offsets)
    (Pulse.relay_test wt (Nat.lt_of_succ_lt time)) cut
  obtain ⟨src,dst⟩ := x.heard path ht rank le test ready
  have via := (CausalPo.ordinary (H.po test send (.inl ((path.emb ht).mono cut)))
    (by simp [tcgen05,test]) (by simp [tcgen05,send])).base.trans sync
  exact ⟨q,⟨z,wait⟩,src.trans via,dst.trans via⟩

theorem previous (path : Evidence D H pos) (x : DerivativeRead D H pos t j h n k e)
    (le : j ≤ i) (hu : Active D u) (hw : 4 ≤ warp u ∧ warp u < 12)
    (hi : i+1 < work D u) (pair : Pulse.base (block u) = block t)
    (past : H.Present u (pos u m)) (later : dsAt D u (i+1) < m) :
    ∃ q, Notice H pos u D i q ∧ H.X.ReportedTo e q := by
  obtain ⟨r,hr,home,wr,el,span⟩ := Forward.chosen_at hu (c:=block u) rfl (by decide : 14 < 16)
  have time := hi.trans_eq span.symm
  have ticket := Pulse.local_ticket hr wr time el
  have atSend := local_step wr el time
  unfold Relay.giveLocal at atSend
  rw [home] at ticket atSend
  obtain ⟨q,z,wait,ask⟩ := Tensor.acquired path hu past (by decide : 104 ∈ Pulse.offsets)
    (Pulse.ds_test hw hi) later
  obtain ⟨b,y,send,sync⟩ := received path hu (.inr home) ticket rfl atSend ask wait
  have cut : Pulse.at336 D r (i+1) < Pulse.sendAt D r 104 i 0 := by
    change (Pulse.relayBook D r).baseAt i + Pulse.slot336 D r i <
      (Pulse.relayBook D r).baseAt i + 9
    simp [Pulse.slot336,picked,gate,time,el]
  have turn := hi.trans_eq (Life.work_eq (u:=u) (t:=t) D (by
    have := x.who.even; unfold Pulse.base at pair; omega))
  have rank : block r = block t + block u%2 := by unfold Pulse.base at pair; omega
  have msg := Tensor.report path x.who hr rank (by omega) ⟨_,_,_,send⟩
    (Pulse.ticket336 x.who.active ⟨x.who.role,x.who.even⟩ x.who.elect
      (Nat.lt_of_succ_lt turn) (by omega))
    (by decide) (commit336 x.who turn) (Pulse.seen336 wr time.le (by omega)) cut
  obtain ⟨_,_,_,_,_,own,sig,paid,test,ready⟩ := msg.arrival
  obtain ⟨o,op,_,issue,_,tracked,_,read⟩ := x.read
  have done := Main.committed hr issue tracked ⟨obj_unit read,by rw [issueOf,read]⟩ own
    ((path.emb x.who.active).mono (before336 x.who turn le x.half x.term))
    sig test path.proto paid ready (Nat.lt_succ_self _)
  have via := (CausalPo.ordinary (H.po test send (.inl ((path.emb hr).mono cut)))
    (by simp [tcgen05,test]) (by simp [tcgen05,send])).base.trans sync
  exact ⟨q,⟨z,wait⟩,done.trans via⟩

end Lachesis.Backward.Main.Exchange
#print axioms Lachesis.Backward.Main.Exchange.previous_transfer
#print axioms Lachesis.Backward.Main.Exchange.previous
