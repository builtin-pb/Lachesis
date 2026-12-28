import Kernels.FA4SplitContext.SoftClose
import Kernels.FA4SplitContext.SoftScan
import Kernels.FA4SplitContext.TileChoice

/-! # A CTA beyond the last ticket has no tensor loads -/

namespace Lachesis.FA4SplitContext.Soft
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
open Front Flow Prepare Tile
open Dispatch (Location)

variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread} {n m : Nat}

theorem idle (H : History c S p f a) (ht : t.1.val = 1) (hw : t.2.2.val < 256)
    (ended : c.tickets c.batch ≤ t.2.1.val) :
    Walk (S.prog.env t) (n+35) 2229 m
      (endsAt c (S.prog.env t).lane t.2.1.val (.soft t.2.2.val)) (closing t 1) := by
  have text := Tile.text H ht
  have limit := c.grid_le
  have hx := (limits H ht).1
  obtain ⟨_,no,inc,adv,jump,cap,once,beyond,_⟩ :=
    H.contract.terminal H.contract.selection.1 ended (by omega)
  refine Go.alu text rfl rfl rfl rfl rfl (total_value H.contract) ?_
  refine Go.alu text rfl rfl rfl rfl rfl no ?_
  refine Go.alu (w:=0) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.past text rfl rfl rfl rfl ?_
  refine Go.alu text rfl rfl rfl rfl rfl inc ?_
  refine Go.alu (w:=0) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu text rfl rfl rfl rfl rfl adv ?_
  refine Go.alu text rfl rfl rfl rfl rfl jump ?_
  refine Go.alu text rfl rfl rfl rfl rfl cap ?_
  refine Go.alu (w:=t.2.1.val+1) text rfl rfl rfl rfl rfl (a_mov _) ?_
  refine Go.taken text rfl rfl rfl (by decide : 1 ≠ 0) ?_
  refine Go.alu text rfl rfl rfl rfl rfl once ?_
  refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
  refine Go.past text rfl rfl rfl rfl ?_
  refine Go.alu text rfl rfl rfl rfl rfl beyond ?_
  refine Go.alu (w:=0) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (w:=0) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken text rfl rfl rfl (by decide : 1 ≠ 0) ?_
  refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (w:=0) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (w:=0) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu text rfl rfl rfl rfl rfl (bank_offset hw) ?_
  refine Go.alu (w:=1024+8*stage t.2.2.val) text rfl rfl rfl rfl rfl
    (by have := inside hw; rw [a_add]; omega) ?_
  refine Go.alu (w:=1) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (w:=1) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken text rfl rfl rfl (by decide : 1 ≠ 0) ?_
  refine Go.sel ?_ (close H ht hw)
  exact ⟨rfl,rfl,rfl,trivial⟩

end Lachesis.FA4SplitContext.Soft
