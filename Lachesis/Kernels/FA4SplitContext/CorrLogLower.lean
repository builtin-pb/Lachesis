import Kernels.FA4SplitContext.CorrLogUpper

namespace Lachesis.FA4SplitContext.Corr
open Front Flow Rows

variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {n : Nat}

variable (ht : t.1.val = 1)
include ht

def logAddr (r : Rows c) (tid : Nat) : Regs :=
  (5321,wide r.job.m 2)::(5320,r.logStart)::r.registers tid

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 16384 in
theorem first_log (r : Rows c) (next : LogEnd H t n r) :
    Proof H t n 5258 (logAddr r t.2.2.val) := by
  let p := r.prefixQ
  let m := r.job.m
  let q := c.queries
  let tid := t.2.2.val
  let idx := tid%128
  let tail := limit q p r.extent
  have ht' : tid < 512 := (Tile.limits H ht).2
  refine alu ht (v:=wide m 1024) rfl rfl rfl rfl rfl (awide (by decide)) ?_
  refine alu ht (v:=plus r.logStart (wide m 1024)) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=ofInt 32 ((q:Int)-p)) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=tail) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=or32 p m) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=ind (¬nonneg p m)) rfl rfl rfl rfl rfl (negative ..) ?_
  refine alu ht (v:=wide m 256) rfl rfl rfl rfl rfl (awide (by decide)) ?_
  refine alu ht (v:=extend tail) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=r.count) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=tid) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=idx) rfl rfl rfl rfl rfl (a_low (k:=7) rfl (by decide)) ?_
  refine alu ht (v:=idx) rfl rfl rfl rfl rfl (widen (by unfold idx; omega)) ?_
  refine alu ht (v:=ind (toInt 64 r.count ≤ toInt 64 idx)) rfl rfl rfl rfl rfl (log_le ..) ?_
  refine alu ht (v:=4*tid) rfl rfl rfl rfl rfl (by4 ht') ?_
  refine alu ht (v:=4*tid) rfl rfl rfl rfl rfl (widen (by omega)) ?_
  refine alu ht (v:=4*idx) rfl rfl rfl rfl rfl (mask508 ht') ?_
  refine alu ht (v:=r.logBase tid) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=ind (¬nonneg p m ∨ toInt 64 r.count ≤ toInt 64 idx)) rfl rfl rfl rfl rfl ?_ ?_
  · exact ind_or (p:=¬nonneg p m) (q:=toInt 64 r.count ≤ toInt 64 idx)
  refine branch ht (v:=ind (¬nonneg p m ∨ toInt 64 r.count ≤ toInt 64 idx)) rfl rfl rfl ?_ ?_
  · intro _
    refine sel ?_ (second_log ht r next)
    repeat' first | exact True.intro | refine And.intro rfl ?_
  intro active
  refine selected ht r (stage:=0) (bound:=r.count) (by intro; rw [Nat.cast_zero,sub_zero]) rfl rfl rfl active ?_
  refine sel ?_ (second_log ht r next)
  repeat' first | exact True.intro | refine And.intro rfl ?_

end Lachesis.FA4SplitContext.Corr
