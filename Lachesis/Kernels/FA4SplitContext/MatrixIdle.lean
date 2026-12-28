import Kernels.FA4SplitContext.MatrixScan
import Kernels.FA4SplitContext.TileChoice

/-! # An empty W12 ticket branches straight to relinquish -/
namespace Lachesis.FA4SplitContext.Tile.Matrix
open Front Flow Prepare

variable {L : Type} {e : Env Nat L} {n m x b : Nat} {tail : List (Entry L)}
  {M : Buffer → Nat → List L} {A : Nat → List L}
  {c : FA4SplitContext.Call} {p f a : Launched}
  (text : OfText e forward.line 5309 0) (H : Host c p f a) (G : Tile.Layout e c M A)

include text H G in
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 16384 in
theorem idle (hx : x < c.grid) (ended : c.tickets c.batch ≤ x)
    (next : Walk e n 2159 m [(1170,0),(43,12)] tail) :
    Walk e (n+25) 1449 m (scannedAt c e.lane x) (read 1517 (A 17) c.batch :: tail) := by
  have B := H.batch_le
  have limit := c.grid_le
  obtain ⟨_,no,inc,adv,jump,cap,once,beyond,_⟩ := H.terminal H.selection.1 ended (by omega)
  refine Go.alu (pc:=1449) text rfl rfl rfl rfl rfl (total_value H) ?_
  refine Go.alu (pc:=1450) text rfl rfl rfl rfl rfl no ?_
  refine Go.alu (pc:=1451) (w:=0) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc:=1452) text rfl rfl rfl rfl ?_
  refine Go.alu (pc:=1453) text rfl rfl rfl rfl rfl inc ?_
  refine Go.alu (pc:=1454) (w:=0) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=1455) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=1456) text rfl rfl rfl rfl rfl adv ?_
  refine Go.alu (pc:=1457) text rfl rfl rfl rfl rfl jump ?_
  refine Go.alu (pc:=1458) text rfl rfl rfl rfl rfl cap ?_
  refine Go.alu (pc:=1459) text rfl rfl rfl rfl rfl (a_mov (x+1)) ?_
  refine Go.taken (pc:=1460) text rfl rfl rfl (by decide : 1 ≠ 0) ?_
  refine Go.alu (pc:=1514) text rfl rfl rfl rfl rfl once ?_
  refine Go.alu (pc:=1515) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc:=1516) text rfl rfl rfl rfl ?_
  refine get (pc:=1517) (v:=c.batch) text rfl rfl rfl (G.args 17 (by simp)) (by omega) ?_
  refine Go.alu (pc:=1518) text rfl rfl rfl rfl rfl beyond ?_
  refine Go.alu (pc:=1519) (w:=0) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=1520) (w:=0) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc:=1521) text rfl rfl rfl (by decide : 1 ≠ 0) ?_
  refine Go.alu (pc:=1565) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=1566) (w:=0) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=1567) (w:=0) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=1568) (w:=1) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc:=1569) text rfl rfl rfl (by decide : 1 ≠ 0) ?_
  refine Go.sel ?_ next
  repeat' first | exact True.intro | refine And.intro rfl ?_

end Lachesis.FA4SplitContext.Tile.Matrix
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.idle
