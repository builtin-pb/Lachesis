import Kernels.FA4SplitContext.CopyAgain
import Kernels.FA4SplitContext.CorrRead4

/-! # Retiring both Q stages and the mailbox

The initial grid already covers every ticket. The only mailbox reply
in a live loader is the stop packet. Each thread returns one credit,
and the elected one returns a separate credit at offset 264.
-/
namespace Lachesis.FA4SplitContext.Tile.Loader
open Front Lachesis.Flow Prepare Corr.Fix
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {m n tid b j : Nat} {winner : Fin 32}

def finish (c : FA4SplitContext.Call) (e : Env Reg (Option Nat × Loc))
    (winner : Fin 32) (x j : Nat) :=
  let B := shared x
  observe 1303 (B 2368 8) false ::
  read4 1304 (B 2384 4) (B 2388 4) (B 2392 4) (B 2396 4) 0 0 c.batch 0 ::
  release 1306 (B 2376 8) ::
  observe 1308 (B 256 8) false ::
  (byWinner e winner 1309 (release 1313 (B 264 8)) ++ drain e B winner j 0)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1850000 in
theorem finish_path (H : History c S p f a) (ht : t.1.val = 1)
    (pick : (S.prog.env t).elected full = some winner) :
    Walk (S.prog.env t) (n+64) 1303 m (served c tid t.2.1.val b 0 j)
      (finish c (S.prog.env t) winner t.2.1.val j) := by
  have text := Tile.text H ht
  have lim := H.contract.batch_le
  have box := mail H ht
  have q := word H ht (off:=256) rfl (by decide)
  have a' := word H ht (off:=264) rfl (by decide)
  unfold finish
  refine wait (pc:=1303) (v:=0) text rfl rfl rfl box.full rfl ?_
  refine get4 (pc:=1304) text rfl rfl rfl box.words (by decide) (by decide)
    (by change _ < 2^32; omega) (by decide) ?_
  refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
  refine arrive text rfl rfl rfl box.empty rfl rfl (by decide) fun _ => ?_
  refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
  refine wait (v:=0) text rfl rfl rfl q rfl ?_
  refine choice (pc:=1309) (k:=2) (x:=1122) text pick (lowBank rfl) rfl rfl rfl rfl ?_ ?_
  · refine Go.alu (w:=0) text rfl rfl rfl rfl rfl (by rw [a_lts]; exact ind_zero (lt_irrefl _)) ?_
    iterate 3 refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
    refine Go.past (w:=0) text rfl rfl rfl rfl ?_
    refine Go.sel ?_ (drain_path (j:=j) (q:=0) text (drains H ht) pick)
    repeat' first | exact True.intro | refine And.intro rfl ?_
  intro cont
  refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
  refine arrive text rfl rfl rfl a' rfl rfl (by decide) fun _ => ?_
  refine Go.sel ?_ cont
  repeat' first | exact True.intro | refine And.intro rfl ?_

end Lachesis.FA4SplitContext.Tile.Loader
#print axioms Lachesis.FA4SplitContext.Tile.Loader.finish_path
