import Kernels.FA4Backward.Main.LoadReadAccepted
import Kernels.FA4Backward.Main.LoadReadCensus

/-! # Effects of the two orderings of tensor phases

A later store to the same location belongs to a new query tile. Its
empty-page acquisition hears the commit containing the earlier
read. Its prior full-word check covers the earlier resident fill.
Different split numbers cannot compete at a byte. -/

namespace Lachesis.Backward.Main.Load
open Front Setup Exec

set_option maxHeartbeats 460000
set_option maxRecDepth 12288

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {m i j k n h : Nat} {z : Feed} {b : Bool} {x y q f : H.E}
  {a : Tile.Plane} {v : Val} {op : AsyncOp} {p : Nat → Nat}


theorem Writer.overwrite (left : Writer D H pos u a i j x)
    {w : S.Thread} {l : Place} (right : Writer D H pos w a n k y)
    (path : Evidence D H pos)
    (same : block u = block w)
    (lt : Feed.tileNo a i < Feed.tileNo a n)
    (hx : H.X.In x l) (hy : H.X.In y l) (ne : x ≠ y) :
    H.X.Cause x y := by
  obtain ⟨o,own,part⟩ := right.issued
  obtain ⟨group,lo,high⟩ := repeated lt
  have ok : (Feed.channel a).Probe (work D w) n := by
    rcases group with e|e|e
    · exact .inr ⟨.inl e,by omega,right.turn.le⟩
    · exact .inr ⟨.inr e,by omega,right.turn.le⟩
    exact .inl ⟨e,right.turn⟩
  have ord : (Feed.channel a).probeAt D w n < Feed.tensorAt D w a n k := by
    simp only [Feed.tensorAt,Feed.sendAt,Feed.probeAt,Feed.probeSlot,
      Feed.send,high,ite_eq_right right.turn.ne,↓reduceIte]
    split_ifs <;> omega
  obtain ⟨q,v,ev,ask,after⟩ := path.previous_full right.active right.role ok own
    (by simp [tcgen05,own] <;> rfl) ord
  rw [Feed.ready_channel] at ev ask
  have flow := (left.heard path right.active same ev ask (by omega)).trans after
  have page := left.page path.runs hx
  rw [same] at page
  exact page.overwrite (right.page path.runs hy) ne flow part

theorem Writer.after_use (right : Writer D H pos u a n j y)
    (path : Evidence D H pos)
    (who : Issuer.Selected D t)
    (rank : block u = block t+h) (hh : h < 2)
    (lt : Feed.tileNo a i < Feed.tileNo a n)
    (own : H.X.ev f = .own t (t,pos t k) 0 (.issue op)) (tracked : op.committed = true)
    (edge : H.X.IssueEdge f x) (page : Page H (block u) x) (ne : x ≠ y)
    {l : Place} (hy : H.X.In y l)
    (held : i+1 < work D t → k < (Feed.channel a).sendAt false D t i 0) :
    H.X.Cause x y := by
  obtain ⟨o,issue,part⟩ := right.issued
  have ack := right.accepted path who rank hh lt issue
  obtain ⟨_,lo,high⟩ := repeated lt
  have hn := right.turnBound who.even rank hh
  have flow := ack.follows path right.active (by omega) own tracked edge
    (held (by omega)) who.active
  exact page.overwrite (right.page path.runs hy) ne flow part

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.Writer.overwrite
