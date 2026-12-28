import Kernels.FA4SplitContext.SoftClose
import Kernels.FA4SplitContext.MatrixMail
import Kernels.FA4Causal.Slim

/-! # Consuming W15's terminal message at the end of a ticket -/

namespace Lachesis.FA4SplitContext.Soft
set_option maxRecDepth 16384
open Front Flow Prepare Tile
open Dispatch (Location)

variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {n m i k : Nat}

def pickup (t : S.Thread) (batch i k : Nat) :=
  let x := t.2.1.val
  observe 3308 (shared x 2368 8) (Phase.odd .parity (i%2)) ::
  twins 3309 (shared x 2392 4) (shared x 2396 4) batch 0 ::
  release 3312 (shared x 2376 8) ::
  closing t ((i+k)%2)

theorem receive (H : History c S p f a) (ht : t.1.val = 1) (hw : t.2.2.val < 256) :
    Walk (S.prog.env t) (n+15) 3308 m (leave c t.2.2.val i k) (pickup t c.batch i k) := by
  have text := Tile.text H ht
  have box := Tile.mail H ht
  have b := H.contract.batch_le
  have mem := Tile.elements H ht (off:=2392) (k:=4) (n:=2) rfl rfl (by decide) (by decide)
  refine Tile.wait (v:=i%2) text rfl rfl rfl box.full rfl ?_
  refine Tile.Matrix.readPair (l:=c.batch) (r:=0) text rfl rfl rfl mem (by omega) (by decide) ?_
  refine Go.alu (w:=0) text rfl rfl rfl rfl rfl (by rw [a_lts,ind_zero (lt_irrefl _)]) ?_
  refine Go.alu (w:=1) text rfl rfl rfl rfl rfl rfl ?_
  refine arrive text rfl rfl rfl box.empty rfl rfl (by decide) fun y => ?_
  refine Go.alu text rfl rfl rfl rfl rfl (FA4Causal.flip_ i) ?_
  refine Go.past text rfl rfl rfl rfl ?_
  refine Go.sel ?_ (close H ht hw)
  exact ⟨rfl,rfl,rfl,trivial⟩

end Lachesis.FA4SplitContext.Soft
