import Kernels.FA4SplitContext.CorrLogLower

namespace Lachesis.FA4SplitContext.Corr
open Front Flow Rows

variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {n : Nat}

variable (ht : t.1.val = 1)
include ht

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 16384 in
theorem logs (r : Rows c) (next : LogEnd H t n r) :
    Proof H t n 5244 (r.registers t.2.2.val) := by
  let p := r.prefixQ
  let m := r.job.m
  let q := c.queries
  let origin := addprod (16*q) r.split (scale q r.h)
  let base := plus origin (extend p)
  refine alu ht (v:=extend p) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=r.h) rfl rfl rfl rfl rfl (head r) ?_
  refine alu ht (v:=scale q r.h) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=r.split) rfl rfl rfl rfl rfl (a_low (k:=16) rfl (by decide)) ?_
  refine alu ht (v:=r.split) rfl rfl rfl rfl rfl (widen (by unfold Rows.split; omega)) ?_
  refine alu ht (v:=origin) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=base) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=scale base 4) rfl rfl rfl rfl rfl (a_shl rfl) ?_
  refine alu ht (v:=r.logStart) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=wide m 2) rfl rfl rfl rfl rfl (awide (by decide)) ?_
  refine sel (b':=logAddr r t.2.2.val) ?_ ?_
  · repeat' first | exact True.intro | refine And.intro rfl ?_
  exact skip ht (ds:=5321::5320::Rows.ids) rfl (by decide +kernel) (first_log ht r next)

end Lachesis.FA4SplitContext.Corr

#print axioms Lachesis.FA4SplitContext.Corr.logs
