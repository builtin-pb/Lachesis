import Kernels.FA4SplitContext.CorrPrefix
import Kernels.FA4SplitContext.CorrStore
import Kernels.FA4SplitContext.CorrLane
import Kernels.FA4SplitContext.CorrMail

/-! # F6038–6084, one log entry in each half tile

A negative prefix or tile is always rejected. Both guards compare
against the lane in all 128 threads. F6080 subtracts another 128
for the second candidate, still in a signed 64-bit word. -/

namespace Lachesis.FA4SplitContext.Corr
open Front Flow Rows

variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {n : Nat}

def LogEnd (H : History c S p f a) (t : S.Thread) (n : Nat) (r : Rows c) :=
  Proof H t n 5290 (mailbox c t.2.2.val r.par)

def pending (r : Rows c) (tid : Nat) : Regs :=
  (5342,r.logBase tid)::(5337,tid%128)::(5333,extend (limit c.queries r.prefixQ r.extent))::
  (5330,or32 r.prefixQ r.job.m)::(5321,wide r.job.m 2)::mailbox c tid r.par

private theorem log_lt {x stage : Nat} {a b : Int} (lt : ¬ b ≤ toInt 64 (x%128))
    (eq : b = a - stage) : ((stage+x%128 : Nat) : Int) < a := by
  have hv : toInt 64 (x%128) = (x%128 : Nat) := by
    unfold toInt
    split <;> omega
  rw [hv] at lt
  omega

variable (ht : t.1.val = 1)
include ht

theorem selected (r : Rows c) {stage bound : Nat}
    (eq : nonneg r.prefixQ r.job.m → toInt 64 bound = toInt 64 r.count - stage)
    {pc u : Nat} {b : Regs}
    (hp : Nat.blt pc 5309)
    (code : forward.line pc =
      (none,.st .weak (.sp .global) 4 (.disp 5342 64 (4*stage : Nat)) [.reg u]))
    (base : b.lookup 5342 = some (r.logBase t.2.2.val))
    (go : ind (¬nonneg r.prefixQ r.job.m ∨ toInt 64 bound ≤ toInt 64 (t.2.2.val%128)) = 0)
    (next : Proof H t n (pc+1) b) : Proof H t n pc b := by
  have yes := ind_eq.mp go
  have pos : nonneg r.prefixQ r.job.m := not_not.mp fun h => yes (.inl h)
  have room := log_lt (x:=t.2.2.val) (fun h => yes (.inr h)) (eq pos)
  have fits : r.base+(stage+t.2.2.val%128) < c.queries :=
    fits_rows H.contract.queries_le pos room
  exact store ht hp code base (width:=4) rfl (by decide) (.inr rfl)
    (r.log_shape _ pos) (r.log_fits _ _ fits) next

end Lachesis.FA4SplitContext.Corr
