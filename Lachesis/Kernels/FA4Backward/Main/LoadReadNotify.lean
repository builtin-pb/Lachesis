import Kernels.FA4Backward.Main.ComputeValueAcquire
import Kernels.FA4Backward.Main.LoadReadStamped
import Kernels.FA4Backward.Main.LoadReadSpill
import Kernels.FA4Backward.Main.LoadReadWitness
import Kernels.FA4Backward.Main.ComputeValueAckKV

/-! # First return permitting overwrite of K and V

All score products consuming K and all dP products consuming V
precede the same +112 commit. No crossing at the later +120
notification is needed for those operands. -/

namespace Lachesis.Backward.Main.Load
open Front Setup Exec

set_option maxHeartbeats 460000
set_option maxRecDepth 12288

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {m i j k n h : Nat} {z : Feed} {b : Bool} {x y q f : H.E}
  {a : Tile.Plane} {v : Val} {op : AsyncOp} {p : Nat → Nat}

variable {d : Grad} {s : Nat}

theorem Spill.past (w : Spill D H pos u d s k y) :
    H.Present u (pos u (spillAt D u d s k)) := by
  obtain ⟨_,_,_,body⟩ := w.event
  exact ⟨_,_,_,body⟩

theorem Spill.past_proxy (w : Spill D H pos u d s k y) :
    Final.waitAt D u .v+3 < spillAt D u d s k := by
  have lt := Final.loader_past D u d s
  unfold Final.waitAt spillAt
  omega

theorem Spill.seen (w : Spill D H pos u d s k y)
    (path : Evidence D H pos)
    (who : Issuer.Selected D t)
    (rank : block u = block t+h) (hh : h < 2) :
    Tensor.Report D H pos t u 112 0 (Final.waitAt D u .v) := by
  exact Tensor.report path who w.active rank hh w.past
    (Pulse.ticket112 who.active ⟨who.role,who.even⟩ who.elect hh) (by decide)
    who.value_end.2 (Final.location D w.role .v).1 (by have := w.past_proxy; omega)

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.Spill.seen
