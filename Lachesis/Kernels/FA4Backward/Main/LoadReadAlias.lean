import Kernels.FA4Backward.Main.LoadReadCross
import Kernels.FA4Backward.Main.LoadReadCycle
import Kernels.FA4Backward.Main.LoadReadEnd
import Kernels.FA4Backward.Main.LoadReadWake

/-! # End of the K and V lifetimes

The MMA's +112 commit protects the operand read. The loader's
+328 release protects the original write. The epilogue waits for
both and crosses one proxy fence before starting its stores. -/

namespace Lachesis.Backward.Main.Load
open Front Setup Exec

set_option maxHeartbeats 460000
set_option maxRecDepth 12288

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {m i j k n h : Nat} {z : Feed} {b : Bool} {x y q f : H.E}
  {a : Tile.Plane} {v : Val} {op : AsyncOp} {p : Nat → Nat}

variable {d : Grad} {s : Nat}

theorem Spill.after_read (w : Spill D H pos u d s k y)
    (path : Evidence D H pos)
    (who : Issuer.Selected D t) (rank : block u = block t+h) (hh : h < 2)
    (issue : H.X.ev f = .own t (t,pos t n) 0 (.issue op)) (tracked : op.committed = true)
    (edge : H.X.IssueEdge f x) (page : Page H (block u) x)
    (lt : n < Pulse.sendAt D t 112 0 0) :
    H.X.Cause x y := by
  obtain ⟨_,_,_,_,_,own,sig,pay,wait,ask⟩ := (w.seen path who rank hh).arrival
  refine .inl (w.cross path (j:=Final.waitAt D u .v) (port:=112) (by omega) wait page ?_)
  exact Main.committed w.active issue tracked edge own ((path.emb who.active).mono lt)
    sig wait path.proto pay ask (by decide)

theorem Spill.after_fill (w : Spill D H pos u d s k y)
    {r : S.Thread} (fill : Writer D H pos r a i j x)
    (path : Evidence D H pos)
    (same : block r = block u) (plane : a = .k ∨ a = .v)
    {l : Place} (hit : H.X.In x l) :
    H.X.ProxyPreserved x y := by
  have page := fill.page path.runs hit
  rw [same] at page
  obtain ⟨_,_,_,_,send,wait,sync⟩ := w.woke fill path same
  refine w.cross path (j:=Final.waitAt D u .v+2) (port:=328) (by omega) wait page ?_
  have pair : Feed.channel a = .q ∨ Feed.channel a = .g := by
    rcases plane with rfl|rfl <;> simp [Feed.channel]
  have ok : (Feed.channel a).Probe (work D r) (work D r) := .inr ⟨pair,fill.active.tiles.1,le_rfl⟩
  obtain ⟨_,_,ev,ask,earlier⟩ := path.previous_full fill.active fill.role ok send
    (by simp [tcgen05,send]) (probes_first fill.chosen pair)
  rw [Feed.ready_channel] at ev ask
  have past := fill.heard path fill.active rfl ev ask
    (by rcases plane with rfl|rfl <;> exact fill.active.tiles.1)
  exact past.trans (earlier.trans sync)

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.Spill.after_fill
