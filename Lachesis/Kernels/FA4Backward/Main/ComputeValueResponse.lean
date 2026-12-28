import Kernels.FA4Backward.Main.ComputeValueAcquire
import Kernels.FA4Backward.Main.ComputeValuePosters

/-! # From a relaxed issuer wait back to a particular elected sender

Between tensor fences an observation suffices, including on +96. -/

namespace Lachesis.Backward.Main.Tensor
open Front Setup Exec Pulse

set_option maxHeartbeats 1300000
set_option maxRecDepth 16384

variable {S : Launches} {D : Setup S} {H : History S} {a e q g : H.E} {t u : S.Thread}
  {k i j n m p c : Nat} {pos : S.Thread → Nat → Nat} {f : Nat → Nat}
  {wr : Wr} {v z : Val} {odd : Bool}

private theorem stamped (path : Load.Evidence D H pos) (ht : Active D t)
    (mark : Load.Stamp.localRmw.here H e t (pos t i))
    {sc : Scope} {d : Upd} (update : Ring.Arrival H.X e d)
    (hit : (actions D t)[i]? = some (.signal (sharedBytes c p 8) sc wr 0)) :
    ∃ v, H.X.ev e = .own t (t,pos t i) 0
      (.acc ⟨sharedBytes c p 8,.rmw (.strong (.relaxed,wr) sc) (.mb 1 0) (some .ret) v⟩) := by
  obtain ⟨name,_,_,named,_⟩ := H.graph
  have loc : name e = .own t (pos t i) 0 0 := mark name named
  have ev := named e
  rw [loc] at ev
  simp only [Prog.evAt] at ev
  obtain ⟨x,hx,_⟩ := Option.map_eq_some_iff.mp ev
  have he := Prog.ev_own named loc hx
  have loud : ∀ v o w val, x ≠ Fields.read t v o w val := by
    rintro v o w val rfl
    obtain ⟨_,_,_,_,_,hx,_⟩ := update
    simp [acc?,he,Fields.read,Op.mapR] at hx
    obtain ⟨rfl,bad⟩ := hx
    cases eq_of_heq bad
  obtain ⟨_,_,hr,⟨v,rfl⟩,_⟩ := path.shaped ht hit he loud
  exact ⟨v.own 0,Prog.ev_own named loc (by rw [ownAt,hr]; rfl)⟩

structure Response (H : History S) (pos : S.Thread → Nat → Nat)
    (t u : S.Thread) (p i j k : Nat) (wr : Wr) : Prop where
  events : ∃ a q v z, H.X.ev a = .own t (t,pos t j) 0
    (.acc ⟨sharedBytes (block u) p 8,.rmw (.strong (.relaxed,wr) .cluster)
      (.mb 1 0) (some .ret) v⟩) ∧
    H.X.ev q = .own u (u,pos u k) 1
      (.acc ⟨sharedBytes (block u) p 8,.read (.strong (pollOrder p) .cluster)
        (.wait (.parity ((i+1)%2 == 0))) z⟩) ∧
    H.X.Obs a q

theorem Response.sent (e : Response H pos t u p i j k wr) : H.Present t (pos t j) := by
  obtain ⟨a,_,_,_,ev,_⟩ := e.events
  exact ⟨a,_,_,ev⟩

theorem voted (path : Load.Evidence D H pos)
    (ticket : Ticket D t p c i k)
    (loc : stamp p c k = .localRmw)
    {sc : Scope}
    (atSend : (actions D t)[sendAt D t p i k]? = some (.signal (sharedBytes c p 8) sc wr 0))
    (ask : (plan D H pos).wait (.mb c p) (i+1) q) :
    ∃ a x, H.X.ev a = .own t (t,pos t (sendAt D t p i k)) 0
      (.acc ⟨sharedBytes c p 8,.rmw (.strong (.relaxed,wr) sc)
        (.mb 1 0) (some .ret) x⟩) ∧
      (H.X.MorallyStrong a q → H.X.Obs a q ∧ (H.X.rel a → H.X.acq q → H.X.Sync a q)) := by
  have bound : k < (Word.mode (.mb c p) i).slots := by
    rw [Word.mode_internal ticket.port]; exact ticket.limit
  obtain ⟨a,pay,_,feedback⟩ := ((path.proto.good H.ok q).wait ask).reached i
    (Nat.lt_succ_self _) k bound
  obtain ⟨v,b,d,site,eq,mark,_,update,_⟩ := plan.pulse ticket.port pay
  obtain ⟨rfl,rfl⟩ := Word.mb.inj eq
  obtain rfl := ticket.toSeat.unique site.toSeat
  rw [loc] at mark
  obtain ⟨x,posted⟩ := stamped path ticket.active mark update atSend
  exact ⟨a,x,posted,feedback⟩

theorem response (path : Load.Evidence D H pos)
    (ticket : Ticket D t p c i k)
    (loc : stamp p c k = .localRmw)
    (atSend : (actions D t)[sendAt D t p i k]? = some (.signal (sharedBytes c p 8) .cluster wr 0))
    (hu : Active D u) (home : c = block u)
    (past : H.Present u (pos u m))
    (test : Series D u p f (i+1)) (lt : f (i+1) < m) :
    Response H pos t u p i (sendAt D t p i k) (f (i+1)) wr := by
  subst c
  obtain ⟨q,z,poll,ask⟩ := acquired path hu past ticket.port test lt
  obtain ⟨a,x,posted,feedback⟩ := voted path ticket loc atSend ask
  obtain ⟨obs,_⟩ := feedback (Compute.post_strength ticket.active hu ticket.toSeat.owner.symm posted poll)
  exact ⟨a,q,x,z,posted,poll,obs⟩

theorem Response.relay (resp : Response H pos t u p i j k wr)
    (left : H.X.ev e = .own t (t,n) 0 (.fence .tcBefore))
    (right : H.X.ev g = .own u (u,m) 0 (.fence .tcAfter))
    (before : n < pos t j) (after : pos u k < m) : RelayAt H e g := by
  obtain ⟨_,_,_,_,sent,waited,obs⟩ := resp.events
  exact ⟨_,_,H.po left sent (.inl before),obs,by rw [blocks,acc?,waited]; rfl,
    H.po waited right (.inl after)⟩

end Lachesis.Backward.Main.Tensor
#print axioms Lachesis.Backward.Main.Tensor.response
