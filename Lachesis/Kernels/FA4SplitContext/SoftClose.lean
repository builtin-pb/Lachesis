import Kernels.FA4SplitContext.SoftGive
import Kernels.FA4SplitContext.SoftInspect

/-! # Even a warp with no ticket joins the allocator's final barrier -/

namespace Lachesis.FA4SplitContext.Soft
set_option maxRecDepth 16384
open Front Flow Prepare Tile
open Dispatch (Location)

variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {n m par : Nat}

def finalBank (tid par : Nat) : Regs :=
  [(1831,1024+8*stage tid),(1832,par),(43,tid/32)]

def closing (t : S.Thread) (par : Nat) :=
  [observe 3316 (event t 208) (Phase.odd .parity par),
   named (S.prog.env t) 3317 2 416 false,Tile.leave]

theorem close (H : History c S p f a) (ht : t.1.val = 1) (hw : t.2.2.val < 256) :
    Walk (S.prog.env t) (n+8) 3315 m (finalBank t.2.2.val par) (closing t par) := by
  have text := Tile.text H ht
  refine Go.alu text rfl rfl rfl rfl rfl (address hw 208 le_rfl) ?_
  refine Tile.wait text rfl rfl (disp hw le_rfl rfl) (barloc H ht hw 208 rfl le_rfl) rfl ?_
  refine syncNamed text (units H ht).1 2 416 false rfl rfl rfl (by decide) ?_
  refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (w:=1) text rfl rfl rfl rfl rfl ?_ ?_
  · have lim : t.2.2.val/32 < 8 := by omega
    generalize t.2.2.val/32 = w at lim ⊢
    interval_cases w <;> rfl
  refine Go.taken text rfl rfl rfl (by decide : 1 ≠ 0) ?_
  exact Tile.exit text

end Lachesis.FA4SplitContext.Soft
