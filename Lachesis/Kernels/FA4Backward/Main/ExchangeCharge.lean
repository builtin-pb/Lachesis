import Kernels.FA4Backward.Main.ExchangeCuts
import Kernels.FA4Backward.Main.LoadReadStamped
import Kernels.FA4Backward.Main.PulseReceipt
import Kernels.FA4Backward.Main.LoadReadHeard

/-! # The copy and its completion at +344

The second seat is the copy completion. Recover the record from
the actual unit event. Neither the record nor its presence depends
on the expectation arriving first. -/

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

variable {rd : H.E}

theorem Move.ticket (x : Move D H pos t i o rd w a) :
    Pulse.Ticket D t 344 (Issuer.other t) i 2 :=
  Pulse.exchanged x.active x.role x.turn x.tx (by decide)

theorem Move.paid (x : Move D H pos t i o rd w a) (path : Evidence D H pos) :
    (plan D H pos).arr (.mb (Issuer.other t) 344) i 2 a := by
  obtain ⟨_,_,hr,form⟩ := path.shaped x.active (Exchange.issued x.role x.turn x.tx) x.issued
    (by intro _ _ _ _ eq; cases eq)
  obtain ⟨u,rfl⟩ := form.1
  obtain ⟨o',_,_,s,_,own,_,_,sig,_⟩ := tile_events path.runs hr
  have eq := x.only _ _ own
  subst o'
  have same : s = a := by
    rcases x.cover _ _ sig with rfl|rfl|e
    · obtain ⟨_,read⟩ := x.rd
      have no := congrArg Lachesis.Access.op (Event.unit.inj (read.symm.trans sig)).2
      cases no
    · have no := congrArg Lachesis.Access.op (Event.unit.inj (x.cp.symm.trans sig)).2
      cases no
    exact e
  subst s
  exact .inr (.inl (Pulse.delivered (u:=u) x.ticket (path.emb x.active) hr x.issued sig))

theorem recover (path : Evidence D H pos)
    (ht : Active D t) (hw : 4 ≤ warp t ∧ warp t < 12) (tx : tid t%256 = 0)
    (hi : i < work D t) (ask : (plan D H pos).wait (.mb (Issuer.other t) 344) (i+1) q) :
    ∃ o r w a, Move D H pos t i o r w a := by
  have seat := Pulse.exchanged ht hw hi tx (k:=2) (by decide)
  have bound : 2 < (Word.mode (.mb (Issuer.other t) 344) i).slots := by
    rw [Word.mode_internal seat.port]; exact seat.limit
  obtain ⟨e,pay,_⟩ := ((path.proto.good H.ok q).wait ask).reached i
    (Nat.lt_succ_self _) 2 bound
  obtain ⟨u,b,d,w,eq,mark,_⟩ := plan.pulse seat.port pay
  obtain ⟨rfl,rfl⟩ := Word.mb.inj eq
  obtain rfl := seat.toSeat.unique w.toSeat
  obtain ⟨_,_,hr,form⟩ := path.stamped (x:=e) (k:=0) (j:=2) ht mark (issued hw hi tx)
  exact moved path.runs ht hw hi tx form hr

theorem Move.heard (x : Move D H pos t i o rd w a) (path : Evidence D H pos)
    (hu : Active D u) (home : block u = Issuer.other t) (le : i ≤ j)
    (poll : H.X.ev q = .own u (u,n) 1 (.acc ⟨sharedBytes (block u) 344 8,
      .read (.strong .acquire .cluster) (.wait (.parity ((j+1)%2 == 0))) v'⟩))
    (ask : (plan D H pos).wait (.mb (block u) 344) (j+1) q) :
    H.X.ReportedTo rd q ∧ H.X.ReportedTo w q := by
  obtain ⟨_,sig⟩ := x.sig
  obtain ⟨_,read⟩ := x.rd
  have pay := x.paid path
  rw [home] at poll ask
  obtain ⟨obs,_,sync⟩ := completion hu home.symm x.issued sig poll path.proto pay ask
    (Nat.lt_succ_of_le le)
  exact ⟨copy_heard H.ok ⟨obj_unit read,by rw [issueOf,read]⟩ sig ⟨obs,sync⟩,
    copy_heard H.ok ⟨obj_unit x.cp,by rw [issueOf,x.cp]⟩ sig ⟨obs,sync⟩⟩

end Lachesis.Backward.Main.Exchange
#print axioms Lachesis.Backward.Main.Exchange.Move.heard
#print axioms Lachesis.Backward.Main.Exchange.recover
