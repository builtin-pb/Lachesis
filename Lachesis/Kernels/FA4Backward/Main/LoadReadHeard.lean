import Kernels.FA4Backward.Main.LoadReadWriter
import Kernels.FA4Backward.Main.LoadReadEvidence
import Kernels.FA4Backward.Handoff

/-! # What the consumer warp learns at a tile barrier -/

namespace Lachesis.Backward.Main.Load
open Front Setup Exec

set_option maxHeartbeats 460000
set_option maxRecDepth 12288

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {m i j k n h : Nat} {z : Feed} {b : Bool} {x y q f : H.E}
  {a : Tile.Plane} {v : Val} {op : AsyncOp} {p : Nat → Nat}


theorem Writer.heard {sc : Scope} (w : Writer D H pos u a i j x) (path : Evidence D H pos)
    (ht : Active D t) (home : block u = block t)
    (wait : H.X.ev q = .own t (t,n) 1
      (.acc ⟨sharedBytes (block t) a.barrier 8,
        .read (.strong .acquire sc) (.wait (.parity (m%2 == 0))) v⟩))
    (ask : (plan D H pos).wait (.mb (block t) a.barrier) m q)
    (lt : Feed.tileNo a i < m) :
    H.X.ReportedTo x q := by
  obtain ⟨y,_,hr,own,part⟩ := w.event
  have record := hr
  unfold Tile.record at record
  obtain ⟨_,_,_,_,_,iss,_,_,sig,_,uniq,_⟩ := tile_events path.runs record
  have pay := Feed.tile_arrival w.active w.role w.chosen w.turn w.split a
    (pos:=pos) rfl hr iss sig
  rw [home] at sig pay
  rw [uniq _ _ own] at part
  obtain ⟨obs,_,sync⟩ := completion ht rfl iss sig wait path.proto (.inl pay) ask lt
  exact copy_heard H.ok ⟨w.numeric,part⟩ sig ⟨obs,sync⟩

theorem Writer.issued (w : Writer D H pos u a i j x) :
    ∃ o, H.X.ev o = .own u (u,pos u (Feed.tensorAt D u a i j)) 0 (.issue .bulkMb) ∧
      H.X.IssueEdge o x := by
  obtain ⟨_,o,_,own,part⟩ := w.event
  exact ⟨o,own,w.numeric,part⟩

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.Writer.heard
