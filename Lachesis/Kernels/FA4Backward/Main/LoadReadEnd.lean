import Kernels.FA4Backward.Main.LoadReadNotify

/-! # Endpoints of the persistent operands -/

namespace Lachesis.Backward.Main.Load
open Front Setup Exec

set_option maxHeartbeats 460000
set_option maxRecDepth 12288

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {m i j k n h : Nat} {z : Feed} {b : Bool} {x y q f : H.E}
  {a : Tile.Plane} {v : Val} {op : AsyncOp} {p : Nat → Nat}

open Issuer

theorem scores_before_end (who : Selected D t) (hs : m < work D t) (hi : i < 8) :
    site D t (scoreAt m i) < Pulse.sendAt D t 112 0 0 := by
  refine lt_trans ?_ who.value_end.1
  unfold site scoreAt dvAt
  split_ifs <;> omega

theorem gv_before_end (who : Selected D t) (hs : m < work D t) (hi : i < 8) :
    site D t (gvAt m i) < Pulse.sendAt D t 112 0 0 := by
  refine lt_trans ?_ who.value_end.1
  unfold site gvAt dvAt
  split_ifs <;> omega

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.gv_before_end
