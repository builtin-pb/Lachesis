import Kernels.FA4SplitContext.CorrLseWrite
import Kernels.FA4SplitContext.CorrHandoff
import Kernels.FA4SplitContext.CorrInfo

/-! # The log store for row 128 plus the lane -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Block
open Front Flow Prepare Tile Rows
variable {S : Launches} {t : S.Thread} {p f a : Launched} {c : FA4SplitContext.Call}
  {m n : Nat} {tail : List (Entry (Option Nat × Loc))}
  (B : Block c) (H : History c S p f a) (ht : t.1.val = 1)

theorem log_test (K : Host c p f a) {tid u : Nat} (bound : Nat)
    (eq : toInt 64 bound = toInt 64 B.rows.count - ↑(128*u : Nat)) :
    (AluOp.or 1).apply [ind (¬nonneg B.rows.prefixQ B.rows.job.m),
      ind (toInt 64 bound ≤ toInt 64 (tid%128))] = ind (¬B.live tid u) := by
  have yes := B.live_iff K (tid:=tid) bound eq
  rw [ind_or]
  by_cases h : ¬B.live tid u
  · rw [ind_one h,ind_one (yes.mpr h)]
  rw [ind_zero h,ind_zero (mt yes.mp h)]

def early (tid : Nat) (F : Nat → Final) : Regs :=
  (3153,0x3e47c895)::(3151,1)::(3161,c.nq B.b)::(3157,c.q B.b)::
    raw1 (F 1) (raw0 (F 0) (Corr.entry c tid B.rows.job 0))

def laterLog (tid : Nat) (F : Nat → Final) : Regs :=
  let r := B.rows
  (5342,r.logBase tid)::(5337,tid%128)::(5333,extend (limit c.queries r.prefixQ r.extent))::
    (5330,or32 r.prefixQ r.job.m)::(5321,wide r.job.m 2)::B.early tid F

include H ht in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1200000 in
theorem upper_log (F : Nat → Final)
    (next : Walk (S.prog.env t) n 5290 m (dispatchRegs c.batch) tail) :
    Walk (S.prog.env t) (n+12) 5278 m (B.laterLog t.2.2.val F)
      (B.putLog p.ℓ t.2.2.val 1 (F 1) ++ tail) := by
  let r := B.rows
  let tid := t.2.2.val
  let x := r.prefixQ
  let i := r.job.m
  let q := c.queries
  let idx := tid % 128
  let shift := (wide i 2*128)%2^64
  let rem := ofInt 64 ((extend (limit q x r.extent) : Int)-shift)
  let comp := upper q x r.extent i
  have code := Tile.text H ht
  have cmp := B.log_test H.contract (tid:=tid) (u:=1) comp
    (shifted _ _ _ _ (both (B.sign_ok H.contract)).2)
  refine Go.alu (w:=ind (¬nonneg x i)) code rfl rfl rfl rfl rfl (negative ..) ?_
  refine Go.alu (w:=shift) code rfl rfl rfl rfl rfl (a_shl rfl) ?_
  refine logarithm (u:=1) code (F 1) (.inr rfl) ?_ rfl rfl rfl rfl fun l val => ?_
  · exact below (ks:=(5345,shift)::(5344,ind (¬nonneg x i))::B.laterLog tid F)
      (b:=[]) (by simp [Below]) rfl
  refine Go.alu (w:=rem) code rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (w:=comp) code rfl rfl rfl rfl rfl swapped ?_
  refine Go.alu (w:=ind (toInt 64 comp ≤ toInt 64 idx)) code rfl rfl rfl rfl rfl (log_le ..) ?_
  refine Go.alu code rfl rfl rfl rfl rfl cmp ?_
  refine B.log_gate (u:=1) H ht val rfl rfl rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel ?_ next
  repeat' first | exact True.intro | refine And.intro rfl ?_

end Lachesis.FA4SplitContext.Corr.Fix.Block

#print axioms Lachesis.FA4SplitContext.Corr.Fix.Block.upper_log
