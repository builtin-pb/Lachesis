import Kernels.FA4Backward.Main.LoadReadRefill

/-! # A commit whose signal reaches a particular free-page test -/

namespace Lachesis.Backward.Main.Load
open Front Setup Exec

set_option maxHeartbeats 460000
set_option maxRecDepth 12288

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {m i j k n h : Nat} {z : Feed} {b : Bool} {x y q f : H.E}
  {a : Tile.Plane} {v : Val} {op : AsyncOp} {p : Nat → Nat}


structure Accepted (D : Setup S) (H : History S) (pos : S.Thread → Nat → Nat)
    (t u : S.Thread) (z : Feed) (i n : Nat) (y : H.E) : Prop where
  test : ∃ o s v q w,
    H.X.ev o = .own t (t,pos t (z.sendAt false D t i 0)) 0 (.issue .commit) ∧
    H.X.ev s = .unit o (.signal (sharedBytes (block u) (z.ready+8) 8) (.mb 1 0) v) ∧
    (plan D H pos).arr (.mb (block u) (z.ready+8)) i 0 s ∧
    H.X.ev q = .own u (u,pos u (z.pollAt true D u n)) 1
      (.acc ⟨sharedBytes (block u) (z.ready+8) 8,
        .read (.strong .acquire .cluster) (.wait (.parity (n%2 == 0))) w⟩) ∧
    (plan D H pos).wait (.mb (block u) (z.ready+8)) n q ∧ H.X.BasePath q y

theorem Writer.accepted (w : Writer D H pos u a n j y)
    (path : Evidence D H pos) (who : Issuer.Selected D t)
    (rank : block u = block t+h) (hh : h < 2) (lt : Feed.tileNo a i < Feed.tileNo a n)
    (issue : H.X.ev x = .own u (u,pos u (Feed.tensorAt D u a n j)) 0 (.issue .bulkMb)) :
    Accepted D H pos t u (Feed.channel a) i n x := by
  obtain ⟨q,v,ev,ask,passed⟩ := w.free path lt issue
  obtain ⟨tile,earlier,later⟩ := repeated lt
  have hn := w.turnBound who.even rank hh
  have hi : i+1 < work D t := by omega
  have ne : Feed.channel a ≠ .kt := by rcases tile with e|e|e <;> rw [e] <;> decide
  obtain ⟨o,s,y,own,sig,pay⟩ := path.commit who (by omega)
    (channel_kind a) ne (who.returns hi tile) rank hh ask (by omega)
  exact ⟨o,s,y,q,v,own,sig,pay,ev,ask,passed⟩

theorem Accepted.follows (ack : Accepted D H pos t u z i n y)
    (path : Evidence D H pos) (hu : Active D u) (hi : i < n)
    (issue : H.X.ev x = .own t (t,pos t k) 0 (.issue op)) (tracked : op.committed = true)
    (body : H.X.IssueEdge x q) (lt : k < z.sendAt false D t i 0) (ht : Active D t) :
    H.X.ReportedTo q y := by
  obtain ⟨o,s,_,a,_,own,sig,pay,wait,ask,passed⟩ := ack.test
  exact (Main.committed hu issue tracked body own ((path.emb ht).mono lt) sig wait
    path.proto pay ask hi).trans passed

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.Accepted.follows
