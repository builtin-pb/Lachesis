import Kernels.FA4SplitContext.CorrLseLower
import Kernels.FA4SplitContext.CorrTranspose

/-! # Last notification and the two log sums -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Block
open Front Flow Prepare Tile Rows
variable {S : Launches} {t : S.Thread} {p f a : Launched} {c : FA4SplitContext.Call}
  {m n : Nat} {tail : List (Entry (Option Nat × Loc))}
  (B : Block c) (H : History c S p f a) (ht : t.1.val = 1)

def logs (k : KLaunch) (tid x : Nat) (F : Nat → Final) :=
  release 5242 (Tile.shared x 120 8) ::
    (B.putLog k tid 0 (F 0) ++ B.putLog k tid 1 (F 1))

include H ht in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1500000 in
theorem logs_walk (F : Nat → Final)
    (next : Walk (S.prog.env t) n 5290 m (dispatchRegs c.batch) tail) :
    Walk (S.prog.env t) (n+49) 5241 m
      (raw1 (F 1) (B.across t.2.2.val t.2.1.val (F 0)))
      (B.logs p.ℓ t.2.2.val t.2.1.val F ++ tail) := by
  let r := B.rows
  let q := c.queries
  let origin := addprod (16*q) r.split (scale q r.h)
  let addr := plus origin (extend r.prefixQ)
  have code := Tile.text H ht
  have mem := array H ht (k:=8) (n:=8) (off:=120) (by decide) (by decide) (by decide) (by decide)
  simp only [logs,List.cons_append,List.append_assoc]
  refine Go.alu (w:=1) code rfl rfl rfl rfl rfl rfl ?_
  refine arrive code rfl rfl rfl mem rfl rfl (by decide) fun _ => ?_
  refine Go.alu (w:=1) code rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (w:=extend r.prefixQ) code rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (w:=r.h) code rfl rfl rfl rfl rfl (head r) ?_
  refine Go.alu (w:=scale q r.h) code rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (w:=r.split) code rfl rfl rfl rfl rfl (a_low (k:=16) rfl (by decide)) ?_
  refine Go.alu (w:=r.split) code rfl rfl rfl rfl rfl (widen (by unfold Rows.split; omega)) ?_
  refine Go.alu (w:=origin) code rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (w:=addr) code rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (w:=scale addr 4) code rfl rfl rfl rfl rfl (a_shl rfl) ?_
  refine Go.alu (w:=r.logStart) code rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (w:=wide B.m 2) code rfl rfl rfl rfl rfl (awide (by decide)) ?_
  refine Go.sel ?_ (B.lower_log H ht F (B.upper_log H ht F next))
  repeat' first | exact True.intro | refine And.intro rfl ?_

end Lachesis.FA4SplitContext.Corr.Fix.Block

#print axioms Lachesis.FA4SplitContext.Corr.Fix.Block.logs_walk
