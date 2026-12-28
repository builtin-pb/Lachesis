import Kernels.FA4SplitContext.SoftBounds
import Kernels.FA4SplitContext.SoftDivide
import Kernels.FA4SplitContext.TileParam

/-! # Scale, row and pipeline addresses invariant over all tickets -/

namespace Lachesis.FA4SplitContext.Soft
set_option maxRecDepth 16384
set_option maxHeartbeats 1100000
open Front Flow Prepare Tile
open Dispatch (Location)
open Corr.Fix (Block)

variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {n m : Nat} {B : Block c} {tail : List (Entry Location)}

theorem configure (H : History c S p f a) (ht : t.1.val = 1) (hw : t.2.2.val < 256)
    (next : Walk (S.prog.env t) n 2376 m (input B t.2.2.val 0 0) tail) :
    Walk (S.prog.env t) (n+24) 2352 m (assigned c t.2.2.val B.b B.s)
      (read 2352 (params t 12) 0x3e47c895 :: tail) := by
  let tid := t.2.2.val
  have text := Tile.text H ht
  have mem := at_field H ht (j:=12) (off:=0) (width:=4) (by decide) (by decide)
    (by decide) (by decide) (by decide) rfl
  rw [field,second H ht,Tile.kernel H] at mem
  obtain ⟨_,_,_,add16,row⟩ := addresses hw
  refine get (v:=0x3e47c895) text rfl rfl rfl mem (by decide) ?_
  refine Go.alu (w:=upper tid) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu text rfl rfl rfl rfl rfl (address hw 208 le_rfl) ?_
  refine Go.alu text rfl rfl rfl rfl rfl (address hw 96 (by decide)) ?_
  refine Go.alu (w:=slotBase tid) text rfl rfl rfl rfl rfl rfl ?_
  iterate 6 refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (w:=(syncId tid).val) text rfl rfl rfl rfl rfl (barrier_id hw) ?_
  refine Go.alu (w:=Corr.Fix.pair 0x3e47c895 0x3e47c895) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu text rfl rfl rfl rfl rfl (address hw 112 (by decide)) ?_
  refine Go.alu text rfl rfl rfl rfl rfl add16 ?_
  refine Go.alu text rfl rfl rfl rfl rfl (address hw 128 (by decide)) ?_
  iterate 3 refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (w:=4*tid) text rfl rfl rfl rfl rfl row ?_
  refine Go.alu (w:=1024+4*tid) text rfl rfl rfl rfl rfl
    (by rw [a_add]; unfold tid; omega) ?_
  iterate 3 refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel ?_ next
  repeat' first | exact True.intro | refine And.intro rfl ?_

end Lachesis.FA4SplitContext.Soft
