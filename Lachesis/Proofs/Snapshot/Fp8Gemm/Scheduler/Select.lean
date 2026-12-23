import Proofs.Snapshot.Fp8Gemm.Scheduler.Operands

/-! # Dispatch to the cluster scheduler

Only the first shuffle communicates a value on this slice. In
particular there is no requirement about elected lanes or the values
read by the other loads between dispatch and that shuffle.
-/

namespace Lachesis.Gemm.Scheduler
open Front Project Flow

variable {ℓ : KLaunch} {a b c u : Nat} {t : Fin ℓ.nthreads}
  {j : Nat} {rs : List (StepOut Loc)}
  (h : Host ℓ program a b c) (x : Trace (ℓ.env program u t) rs)
  (start : x.st 0 = (ℓ.env program u t).start)

def Broadcast : Prop := ∀ i, i < rs.length → (x.st i).pc = 5 →
  6 ≤ (x.st (i+1)).pc → (x.st (i+1)).regs 16 = some (t.val / 32)

variable (agree : Broadcast (t := t) x)

include start agree in
theorem warp (le : j ≤ rs.length) (lo : 5 < (x.st j).pc) (hi : (x.st j).pc ≤ 714) :
    (x.st j).regs 16 = some (t.val / 32) := by
  obtain ⟨i,lt,site,after,carry⟩ := Interval.source x warp_saved
    (by rw [start]; rfl) le lo hi
  exact (carry 16 List.mem_cons_self).trans (agree i (by omega) site after.1)

private def ne (x y : Nat) := AluOp.apply (.setp .ne 32 false) [x,y]

include h start agree

end Lachesis.Gemm.Scheduler
