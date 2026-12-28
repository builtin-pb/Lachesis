import Kernels.FA4SplitContext.CorrLseUpper

/-! # The log store for the first 128 rows -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Block
open Front Flow Prepare Tile Rows
variable {S : Launches} {t : S.Thread} {p f a : Launched} {c : FA4SplitContext.Call}
  {m n : Nat} {tail : List (Entry (Option Nat × Loc))}
  (B : Block c) (H : History c S p f a) (ht : t.1.val = 1)

def firstLog (tid : Nat) (F : Nat → Final) : Regs :=
  (5321,wide B.m 2)::(5320,B.rows.logStart)::B.early tid F

include H ht in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1600000 in
theorem lower_log (F : Nat → Final)
    (next : Walk (S.prog.env t) n 5278 m (B.laterLog t.2.2.val F) tail) :
    Walk (S.prog.env t) (n+24) 5254 m (B.firstLog t.2.2.val F)
      (B.putLog p.ℓ t.2.2.val 0 (F 0) ++ tail) := by
  let r := B.rows
  let x := r.prefixQ
  let i := r.job.m
  let q := c.queries
  let tid := t.2.2.val
  let idx := tid%128
  let len := limit q x r.extent
  have code := Tile.text H ht
  have htid : tid < 512 := (Tile.limits H ht).2
  have cmp := B.log_test H.contract (tid:=tid) (u:=0) r.count
    (by rw [Nat.mul_zero,Nat.cast_zero,sub_zero])
  refine logarithm (u:=0) code (F 0) (.inl rfl) ?_ rfl rfl rfl rfl fun l val => ?_
  · exact below (ks:=B.firstLog tid F) (b:=[]) (by simp [Below]) rfl
  refine Go.alu (w:=wide i 1024) code rfl rfl rfl rfl rfl (awide (by decide)) ?_
  refine Go.alu (w:=plus r.logStart (wide i 1024)) code rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (w:=ofInt 32 ((q:Int)-x)) code rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (w:=len) code rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (w:=or32 x i) code rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (w:=ind (¬nonneg x i)) code rfl rfl rfl rfl rfl (negative ..) ?_
  refine Go.alu (w:=wide i 256) code rfl rfl rfl rfl rfl (awide (by decide)) ?_
  refine Go.alu (w:=extend len) code rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (w:=r.count) code rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (w:=tid) code rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (w:=idx) code rfl rfl rfl rfl rfl (a_low (k:=7) rfl (by decide)) ?_
  refine Go.alu (w:=idx) code rfl rfl rfl rfl rfl (widen (by unfold idx; omega)) ?_
  refine Go.alu (w:=ind (toInt 64 r.count ≤ toInt 64 idx)) code rfl rfl rfl rfl rfl (log_le ..) ?_
  refine Go.alu (w:=4*tid) code rfl rfl rfl rfl rfl (by4 htid) ?_
  refine Go.alu (w:=4*tid) code rfl rfl rfl rfl rfl (widen (by omega)) ?_
  refine Go.alu (w:=4*idx) code rfl rfl rfl rfl rfl (mask508 htid) ?_
  refine Go.alu (w:=r.logBase tid) code rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu code rfl rfl rfl rfl rfl cmp ?_
  refine B.log_gate (u:=0) H ht val rfl rfl rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel ?_ next
  repeat' first | exact True.intro | refine And.intro rfl ?_

end Lachesis.FA4SplitContext.Corr.Fix.Block

#print axioms Lachesis.FA4SplitContext.Corr.Fix.Block.lower_log
