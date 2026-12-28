import Kernels.FA4SplitContext.CorrScan
import Kernels.FA4SplitContext.TileMeet
import Kernels.FA4SplitContext.TileChoice

/-! # Every idle correction warp reaches the release to the allocator -/
namespace Lachesis.FA4SplitContext.Corr.Fix
open Front Flow Prepare Tile

variable {L : Type} {e : Env Nat L} {n m x tid : Nat} {tail : List (Entry L)}
  {c : FA4SplitContext.Call} {p f a : Launched}
  (text : OfText e forward.line 5309 0) (H : Host c p f a)

def closing (e : Env Reg L) := [Prepare.named e 5306 2 416 false,leave]

include text in
theorem finish (peers : e.peers full = 32) {regs : Regs} :
    Walk e (n+3) 5306 m regs (closing e) :=
  syncNamed text peers 2 416 false rfl rfl rfl (by decide) (Tile.exit text)

include text H in
set_option maxHeartbeats 1300000 in
set_option maxRecDepth 16384 in
theorem idle (hx : x < c.grid) (ended : c.tickets c.batch ≤ x) (peers : e.peers full = 32) :
    Walk e (n+29) 3381 m (endsAt c e.lane x (.correction tid)) (closing e) := by
  have limit := c.grid_le
  obtain ⟨_,no,inc,adv,jump,cap,once,beyond,_⟩ := H.terminal H.selection.1 ended (by omega)
  refine Go.alu (pc:=3381) text rfl rfl rfl rfl rfl (total_value H) ?_
  refine Go.alu (pc:=3382) text rfl rfl rfl rfl rfl no ?_
  refine Go.alu (pc:=3383) (w:=0) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc:=3384) text rfl rfl rfl rfl ?_
  refine Go.alu (pc:=3385) text rfl rfl rfl rfl rfl inc ?_
  refine Go.alu (pc:=3386) (w:=0) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=3387) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=3388) text rfl rfl rfl rfl rfl adv ?_
  refine Go.alu (pc:=3389) text rfl rfl rfl rfl rfl jump ?_
  refine Go.alu (pc:=3390) text rfl rfl rfl rfl rfl cap ?_
  refine Go.alu (pc:=3391) text rfl rfl rfl rfl rfl (a_mov (x+1)) ?_
  refine Go.taken (pc:=3392) text rfl rfl rfl (by decide : 1 ≠ 0) ?_
  refine Go.alu (pc:=3446) text rfl rfl rfl rfl rfl once ?_
  refine Go.alu (pc:=3447) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc:=3448) text rfl rfl rfl rfl ?_
  refine Go.alu (pc:=3449) text rfl rfl rfl rfl rfl beyond ?_
  refine Go.alu (pc:=3450) (w:=0) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=3451) (w:=0) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=3452) (w:=0) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=3453) (w:=0) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc:=3454) text rfl rfl rfl (by decide : 1 ≠ 0) ?_
  refine Go.alu (pc:=3500) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=3501) (w:=0) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=3502) (w:=0) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=3503) (w:=1) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc:=3504) text rfl rfl rfl (by decide : 1 ≠ 0) ?_
  exact Go.mono (finish text peers (n:=n)) (by omega)

end Lachesis.FA4SplitContext.Corr.Fix

#print axioms Lachesis.FA4SplitContext.Corr.Fix.idle
