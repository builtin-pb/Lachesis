import Kernels.FA4SplitContext.MatrixGrant
import Kernels.FA4SplitContext.MatrixDispatch
import Kernels.FA4SplitContext.MatrixScan
import Kernels.FA4SplitContext.TileArgs

/-! # From the stream wait to W12's inclusive scan -/
namespace Lachesis.FA4SplitContext.Tile.Matrix
open Front Flow Prepare
open Dispatch (Location)

def acquire (e : Env Reg Location) (x B : Nat) (A : Nat → List Location) :=
  [read 1360 (A 17) B,collective e 1362 (Nat.pair 512 1336) (grant e x),
   named e 1363 2 416 true,read 1364 (shared x 312 4) 0,exchange e 1369 (fun _ => loQ 1 0)]

variable {c : FA4SplitContext.Call} {p f a : Launched} {m n x : Nat} {tail : List (Entry Location)}

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2100000 in
theorem acquire_walk {e : Env Reg Location} {M : Buffer → Nat → List Location} {A : Nat → List Location}
    (text : OfText e forward.line 5309 0) (H : Host c p f a) (G : Tile.Layout e c M A)
    (d : Device e x) (alloc : e.alloc = some (some 1,.alloc x 1)) (peers : e.peers full = 32)
    (mem : e.bytes (.sp .shared) 4 4 1336 = some (shared x 312 4))
    (next : Walk e n 1395 (m+3) (held c e.lane x) tail) :
    Walk e (n+35) 1360 m (entry c e.lane x) (acquire e x c.batch A ++ tail) := by
  refine get (v:=c.batch) text rfl rfl rfl (G.args 17 (by simp)) (H.batch_le.trans_lt (by decide)) ?_
  refine Go.alu (w:=512) text rfl rfl rfl rfl rfl rfl ?_
  refine reserve text d alloc mem rfl rfl ?_
  refine syncNamed text peers 2 416 true rfl rfl rfl (by decide) ?_
  refine get (v:=0) text rfl rfl rfl mem (by decide) ?_
  iterate 4 refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
  refine gather (j:=0) text (fun _ => loQ 1 0) rfl rfl rfl rfl (by decide) (by decide) ?_
  iterate 25 refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel ?_ next
  repeat' first | exact True.intro | refine And.intro rfl ?_

variable {S : Launches} {t : S.Thread}

noncomputable def opening (c : FA4SplitContext.Call) (p : Launched) (t : S.Thread) :=
  start :: (arguments c t ++ prologue (S.prog.env t) (some 1,.wg t.2.1.val (t.2.2.val/128)) 12 ++
    acquire (S.prog.env t) t.2.1.val c.batch (params t) ++ scan (S.prog.env t) (words c p.ℓ) (params t) c)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1500000 in
theorem enter (H : History c S p f a) (ht : t.1.val = 1) (warp : t.2.2.val/32 = 12)
    (next : Walk (S.prog.env t) n 1449 16 (scannedAt c (S.prog.env t).lane t.2.1.val) tail) :
    Sim (S.prog.env t) (fun _ _ => True) (script (S.prog.env t)) (n+165)
      (S.prog.env t).start (opening c p t ++ tail) := by
  simp only [opening,List.cons_append,List.append_assoc]
  refine startAfter H ht ?_
  refine load_args H ht ?_
  refine matrixWarp (Tile.text H ht) (units H ht).2.2 (units H ht).1 (lane t) warp ?_
  refine acquire_walk (Tile.text H ht) H.contract (layout H ht) (device H ht) (allocator H ht)
    (units H ht).1 (array H ht (off:=312) (k:=4) (n:=4) rfl rfl (by decide) (by decide)) ?_
  exact scan_walk (Tile.text H ht) H.contract (layout H ht) next

end Lachesis.FA4SplitContext.Tile.Matrix
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.enter
