import Kernels.FA4Backward.Main.ExchangeCharge
import Kernels.FA4Backward.Main.LoadReadBridge
import Kernels.FA4Backward.Main.ForwardRestricted
import Kernels.FA4Backward.Main.ExchangeVote
import Kernels.FA4Backward.Main.PulseRelay

/-! # The handoff from W14 to W12 -/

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

open Pulse (at352 relayBook)

structure Handoff (D : Setup S) (H : History S) (pos : S.Thread → Nat → Nat)
    (c i : Nat) (e : H.E) : Prop where
  via : ∃ u q n v, Active D u ∧ block u = c ∧ i < work D u ∧
    H.X.ev q = .own u (u,n) 1 (.acc ⟨sharedBytes (block u) 344 8,
      .read (.strong .acquire .cluster) (.wait (.parity ((i+1)%2 == 0))) v⟩) ∧
    (plan D H pos).wait (.mb (block u) 344) (i+1) q ∧
    ∀ y, H.X.IsMemOp y → (∀ l, H.X.In y l → H.X.space l = .shared ∧ H.X.home l = (1,c)) →
      H.X.Along y q e

theorem relay (path : Evidence D H pos) (ht : Issuer.Selected D t)
    (base : Pulse.base c = block t) (hi : i < work D t)
    (past : H.Present t (pos t m)) (lt : at352 D t (i+1) < m) :
    ∃ e v, Handoff D H pos c i e ∧
      H.X.ev e = .own t (t,pos t (at352 D t (i+1))) 1
        (.acc ⟨sharedBytes (block t) 352 8,
          .read (.strong .acquire .cluster) (.wait (.parity ((i+1)%2 == 0))) v⟩) := by
  obtain ⟨u,hu,ct,hw,el,span⟩ := Forward.chosen_at ht.active
    (base.trans (show block t = Pulse.base (block t) by rw [Pulse.base,ht.even,Nat.sub_zero]))
    (by decide : 14 < 16)
  have turn := hi.trans_eq span.symm
  have entry : (actions D u)[Pulse.sendAt D u 352 i (block u%2)]? =
      some (Relay.notifyPeer u) := by
    apply (Pulse.relay_exact D hw).get (i:=i) (x:=3) turn
    simp only [relayBook,Relay.step,picked,gate,el,↓reduceIte]
    rfl
  have ans := Tensor.response path (Pulse.relay_ticket hu hw turn el) rfl entry ht.active
    (by rw [ct,base]) past
    (Pulse.seen352 ⟨ht.role,ht.even⟩ hi (Nat.zero_lt_succ _)) lt
  obtain ⟨q,z,read,ask⟩ := Tensor.acquired path hu ans.sent (by decide)
    (Pulse.relay_test hw turn)
    (by change (relayBook D u).baseAt i < (relayBook D u).baseAt i+3; omega)
  obtain ⟨a,e,w,v,send,recv,obs⟩ := ans.events
  let b := (relayBook D u).baseAt i
  have step : (actions D u)[b+2]? = some (fixed residentRelease) := by
    apply (Pulse.relay_exact D hw).get (i:=i) (x:=2) turn
    simp only [relayBook,Relay.step,picked,gate,el,↓reduceIte]
    rfl
  have lt : b+2 < Pulse.sendAt D u 352 i (block u%2) := Nat.lt_succ_self _
  obtain ⟨f,hf⟩ := path.prior_fixed hu send (z:=.fence (.restricted (.sharedCta false))) step lt
  have before := CausalPo.ordinary (H.po read hf (.inl ((path.emb hu).mono
    (show b < b+2 by omega)))) (by simp [tcgen05,read]) (by simp [tcgen05,hf])
  have pair : H.X.cluOf f = H.X.cluOf e := by
    rw [Cluster.home hu hf,Cluster.home ht.active recv,ct,ht.even,Nat.sub_zero]
    exact Prod.ext (hu.launch.trans ht.active.launch.symm) base
  refine ⟨_,_,⟨_,_,_,_,hu,ct,turn,read,ask,?_⟩,recv⟩
  intro y mem home
  refine (before.base.along y).trans (local_release hf recv
    (H.po hf send (.inl ((path.emb hu).mono lt)))
    (by simp [strong,scope?,acc?,send,Op.mapR,Op.scope?]) pair obs mem ?_)
  rw [Life.cta hu hf,ct]
  exact home

theorem Handoff.receive (path : Evidence D H pos) (ack : Handoff D H pos c i e) :
    ∃ t o r w a, Move D H pos t i o r w a ∧ Issuer.other t = c := by
  obtain ⟨u,q,_,_,hu,ct,turn,_,ask,_⟩ := ack.via
  have same : Pulse.peer c-Pulse.peer c%2 = block u-block u%2 := by
    unfold Pulse.peer Pulse.base; omega
  obtain ⟨t,ht,bl,id⟩ := Life.peer hu same (by decide : 256 < 512)
  have eq : Issuer.other t = block u := by
    unfold Pulse.peer Pulse.base at bl
    unfold Issuer.other Issuer.rank
    omega
  have time : work D t = work D u := Life.work_eq D (by rw [bl,same])
  rw [← eq] at ask
  obtain ⟨o,r,w,a,send⟩ := recover path ht (by unfold warp; omega) (by omega)
    (turn.trans_eq time.symm) ask
  exact ⟨_,_,_,_,_,send,eq.trans ct⟩

theorem Handoff.passed {rd : H.E} (path : Evidence D H pos)
    (ack : Handoff D H pos (Issuer.other t) j e)
    (x : Move D H pos t i o rd w a) (le : i ≤ j)
    (home : ∀ l, H.X.In w l → H.X.space l = .shared ∧ H.X.home l = (1,Issuer.other t)) :
    H.X.BaseCause w e := by
  obtain ⟨_,_,_,_,hu,ct,_,poll,ask,via⟩ := ack.via
  obtain ⟨s,done,toTest⟩ := (x.heard path hu ct le poll ask).2
  have mem : H.X.Writes w := by simp [Writes,acc?,x.cp,Op.mapR,Op.writes]
  exact (done.reach.path toTest).trans (via w (.inr mem) home)

end Lachesis.Backward.Main.Exchange
#print axioms Lachesis.Backward.Main.Exchange.Handoff.receive
#print axioms Lachesis.Backward.Main.Exchange.relay
