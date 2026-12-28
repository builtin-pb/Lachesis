import Kernels.FA4Backward.Main.ComputeValueChosen
import Kernels.FA4Backward.Main.LoadReadStamped
import Kernels.FA4Backward.Main.ComputeValueRelease

/-! # An observed wait in a prefix recovers its issuer and the exact commit -/

namespace Lachesis.Backward.Main.Tensor
open Front Setup Exec Pulse

set_option maxRecDepth 15000
set_option maxHeartbeats 1300000

variable {S : Launches} {D : Setup S} {H : History S} {e o q : H.E} {t u : S.Thread}
  {p i j k m n : Nat} {pos : S.Thread → Nat → Nat} {op : AsyncOp} {f : Nat → Nat}
  (path : Load.Evidence D H pos)

include path

theorem acquired (hu : Active D u)
    (past : H.Present u (pos u m))
    (port : p ∈ offsets) (test : Series D u p f (i+1))
    (lt : f (i+1) < m) :
    ∃ q v, H.X.ev q = .own u (u,pos u (f (i+1))) 1
        (.acc ⟨sharedBytes (block u) p 8,
          .read (.strong (pollOrder p) .cluster) (.wait (.parity ((i+1)%2 == 0))) v⟩) ∧
      (plan D H pos).wait (.mb (block u) p) (i+1) q := by
  have earlier := (path.emb hu).mono lt
  obtain ⟨_,_,hr,form,_⟩ := (path.emb hu).prior past earlier test.hit
  obtain ⟨v,rfl⟩ := form.1.1
  have poll : ownAt H.runs u (pos u (f (i+1))) 1 0 =
      some (.acc ⟨sharedBytes (block u) p 8,
        .read (.strong (pollOrder p) .cluster) (.wait (.parity ((i+1)%2 == 0))) (v.own 1)⟩) := by
    rw [ownAt,hr]; rfl
  obtain ⟨q,hq⟩ := past.before earlier poll
  exact ⟨q,_,hq,path.pulse.checked ⟨u,p,f,_,hu,port,test,rfl,hq⟩⟩

theorem posted (s : Ticket D t p (block t+j) i 0) (even : block t%2=0)
    (dest : p ∈ [64,80,112,120,144,336])
    (atSend : (actions D t)[sendAt D t p i 0]? = some (.commitBoth t p))
    (rank : block u = block t+j) (hj : j < 2)
    (ask : (plan D H pos).wait (.mb (block u) p) (i+1) q) :
    ∃ c e v,
      H.X.ev c = .own t (t,pos t (sendAt D t p i 0)) 0 (.issue .commit) ∧
      H.X.ev e = .unit c (.signal (sharedBytes (block u) p 8) (.mb 1 0) v) ∧
      (plan D H pos).arr (.mb (block u) p) i 0 e := by
  rw [← rank] at s
  obtain ⟨_,_,hr,form⟩ := path.acquired s dest atSend ask
  obtain ⟨v,rfl⟩ := form.1
  obtain ⟨c,e,own,ev⟩ := multicast_events path.runs hr hj
  rw [← rank] at ev
  exact ⟨c,e,_,own,ev,path.pulse.sent (s.committed dest even (path.emb s.active) hr own ev)⟩

structure Report (D : Setup S) (H : History S) (pos : S.Thread → Nat → Nat)
    (t u : S.Thread) (p i k : Nat) : Prop where
  sender : Issuer.Selected D t
  receiver : Active D u
  arrival : ∃ c e v q z,
      H.X.ev c = .own t (t,pos t (sendAt D t p i 0)) 0 (.issue .commit) ∧
      H.X.ev e = .unit c (.signal (sharedBytes (block u) p 8) (.mb 1 0) v) ∧
      (plan D H pos).arr (.mb (block u) p) i 0 e ∧
      H.X.ev q = .own u (u,pos u k) 1
        (.acc ⟨sharedBytes (block u) p 8,
          .read (.strong (pollOrder p) .cluster) (.wait (.parity ((i+1)%2 == 0))) z⟩) ∧
      (plan D H pos).wait (.mb (block u) p) (i+1) q

theorem report (ht : Issuer.Selected D t) (hu : Active D u)
    (rank : block u = block t+j) (hj : j < 2)
    (past : H.Present u (pos u m))
    (s : Ticket D t p (block t+j) i 0)
    (dest : p ∈ [64,80,112,120,144,336])
    (atSend : (actions D t)[sendAt D t p i 0]? = some (.commitBoth t p))
    (test : Series D u p f (i+1))
    (lt : f (i+1) < m) : Report D H pos t u p i (f (i+1)) := by
  obtain ⟨q,z,tested,ask⟩ := acquired path hu past s.port test lt
  obtain ⟨c,e,v,own,sig,pay⟩ := posted path s ht.even dest atSend rank hj ask
  exact ⟨ht,hu,_,_,_,_,_,own,sig,pay,tested,ask⟩

omit path in
theorem Report.sent (x : Report D H pos t u p i k) : H.Present t (pos t (sendAt D t p i 0)) := by
  obtain ⟨_,_,_,_,_,a,_⟩ := x.arrival
  exact ⟨_,_,_,a⟩

theorem Report.ordered (x : Report D H pos t u p i k)
    (work : Product.Work H t (pos t n) op e) (tracked : op.committed)
    (plain : H.X.obj e = false) (lt : n < sendAt D t p i 0)
    (memory : ∃ l, H.X.In e l ∧ H.X.space l = .tmem)
    {g : H.E} (after : H.X.ev g = .own u (u,pos u j) 0 (.fence .tcAfter))
    (early : k < j) : H.X.BaseCause e g := by
  obtain ⟨_,issue,body⟩ := work
  obtain ⟨_,_,_,_,_,own,sig,pay,tested,ask⟩ := x.arrival
  exact committed_fenced x.receiver issue tracked ⟨plain,body⟩ own
    ((path.emb x.sender.active).mono lt) sig tested path.proto pay ask (Nat.lt_succ_self _)
    memory after ((path.emb x.receiver).mono early)

end Lachesis.Backward.Main.Tensor
#print axioms Lachesis.Backward.Main.Tensor.Report.ordered
#print axioms Lachesis.Backward.Main.Tensor.report
