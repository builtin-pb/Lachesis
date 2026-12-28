import Kernels.FA4SplitContext.CorrLane
import Kernels.FA4SplitContext.CorrPrefix

/-! # F4255–5245. Dependence of the partial address on the job and lane

The body may visit both loops or neither. The decoded edges from the
two skipped intervals preserve the values needed at their exits. -/
namespace Lachesis.FA4SplitContext.Corr
open Front Flow Rows

namespace Rows
variable {c : FA4SplitContext.Call}

def calculated (r : Rows c) (tid : Nat) : Regs :=
  (4477,col tid)::(4476,bank tid)::(4466,extend r.job.m)::(4465,extend r.prefixQ)::
    r.registers tid

def pointed (r : Rows c) (tid : Nat) : Regs :=
  (4556,r.partBase tid)::(4476,bank tid)::r.registers tid

end Rows

variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {n : Nat} (ht : t.1.val = 1)
include ht

set_option maxHeartbeats 1900000 in
set_option maxRecDepth 24576 in
theorem base (r : Rows c) (next : Proof H t n 4498 (r.pointed t.2.2.val)) :
    Proof H t n 4484 (r.calculated t.2.2.val) := by
  let tid := t.2.2.val
  let m := extend r.job.m
  let slab := addprod (2048*c.queries) r.split r.headOffset
  let row := addprod 2048 (extend r.prefixQ) slab
  let delta := addprod 2048 (bank tid) (col tid)
  refine alu ht (v:=scale 2048 m) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=scale (scale 2048 m) 256) rfl rfl rfl rfl rfl (a_shl rfl) ?_
  refine alu ht (v:=r.h) rfl rfl rfl rfl rfl (head r) ?_
  refine alu ht (v:=r.headOffset) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=r.split) rfl rfl rfl rfl rfl (widen (by unfold Rows.split; omega)) ?_
  refine alu ht (v:=slab) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=row) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=scale row 4) rfl rfl rfl rfl rfl (a_shl rfl) ?_
  refine alu ht (v:=r.partStart) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=bank tid) rfl rfl rfl rfl rfl (widen (by unfold bank; omega)) ?_
  refine alu ht (v:=col tid) rfl rfl rfl rfl rfl (widen (by unfold col; omega)) ?_
  refine alu ht (v:=delta) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=scale delta 4) rfl rfl rfl rfl rfl (a_shl rfl) ?_
  refine alu ht (v:=r.partBase tid) rfl rfl rfl rfl rfl rfl ?_
  refine sel ?_ next
  repeat' first | exact True.intro | refine And.intro rfl ?_

omit ht in
set_option maxRecDepth 49152 in
set_option maxHeartbeats 2600000 in
private theorem preserved₁ : zone 3551 4432 (3192::3191::Rows.ids) = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 2200000 in
theorem point (r : Rows c) (next : Proof H t n 4498 (r.pointed t.2.2.val)) :
    Proof H t n 3549 (r.registers t.2.2.val) := by
  let tid := t.2.2.val
  have small : tid < 512 := (Tile.limits H ht).2
  refine alu ht (v:=tid) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=4*tid) rfl rfl rfl rfl rfl (by4 small) ?_
  refine skip ht rfl preserved₁ ?_
  refine alu ht (v:=extend r.prefixQ) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=extend r.job.m) rfl rfl rfl rfl rfl rfl ?_
  refine skip ht (j:=4444) (ds:=4466::4465::3192::3191::Rows.ids) rfl (by decide +kernel) ?_
  refine alu ht (v:=bank tid*8) rfl rfl rfl rfl rfl (mask small) ?_
  refine alu ht (v:=bank tid) rfl rfl rfl rfl rfl (shr8 tid) ?_
  refine alu ht (v:=col tid) rfl rfl rfl rfl rfl (mask28 small) ?_
  refine sel (b':=r.calculated tid) ?_ ?_
  · repeat' first | exact True.intro | refine And.intro rfl ?_
  exact skip ht (ds:=4477::4476::4466::4465::Rows.ids) rfl (by decide +kernel) (base ht r next)

end Lachesis.FA4SplitContext.Corr

#print axioms Lachesis.FA4SplitContext.Corr.point
