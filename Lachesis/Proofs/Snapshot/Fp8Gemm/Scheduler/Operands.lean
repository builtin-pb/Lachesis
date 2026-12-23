import Proofs.Snapshot.Fp8Gemm.Scheduler.Sites
import Proofs.Snapshot.Shared.Project.Calculate
import Proofs.Snapshot.Fp8Gemm.Scheduler.Schedule

/-! # Control registers on all issued traces from launch

The warp number offered at the first shuffle and the scheduler's
lane and rank have no data or synchronization dependencies.
-/

namespace Lachesis.Gemm.Scheduler

open Front Project Flow

variable {ℓ : KLaunch} {a b c u : Nat} {t : Fin ℓ.nthreads}
  {j : Nat} {rs : List (StepOut Loc)}
  (h : Host ℓ program a b c) (x : Trace (ℓ.env program u t) rs)
  (start : x.st 0 = (ℓ.env program u t).start)

include h in
theorem threads : ℓ.nthreads = 256 := by rw [KLaunch.nthreads,h.threads]; rfl

include h in
theorem tid_initial : (ℓ.env program u t).initial 0 = some t.val := by
  have ht : t.val < 256 := Nat.lt_of_lt_of_eq t.isLt (threads h)
  change some (t.val % ℓ.block.1) = some t.val
  rw [h.threads]
  exact congrArg some (Nat.mod_eq_of_lt ht)

include h start

theorem thread (le : j ≤ rs.length) (lo : 3 < (x.st j).pc) (hi : (x.st j).pc ≤ 162) :
    (x.st j).regs 14 = some t.val := by
  refine x.calculate (xs := [t.val]) start rfl le tid_saved save_thread lo hi ?_
  intro k hk site
  have arg := Interval.initial x tid_live start rfl (by omega : k ≤ rs.length) site.le
  rw [tid_initial h] at arg
  simp [TState.val,arg]

theorem warp_number (le : j ≤ rs.length) (pc : (x.st j).pc = 5) :
    (x.st j).regs 15 = some (t.val / 32) := by
  have ht : t.val < 256 := Nat.lt_of_lt_of_eq t.isLt (threads h)
  have eq : AluOp.apply (.shr 32 false) [t.val,5] = t.val / 32 := by
    change (t.val % 2^32) >>> 5 = _
    rw [Nat.shiftRight_eq_div_pow,Nat.mod_eq_of_lt (by omega : t.val < 2^32)]
  rw [← eq]
  refine x.calculate start rfl le warp_source compute_warp (by omega) pc.le ?_
  intro k hk site
  have arg := thread h x start (by omega : k ≤ rs.length) (by omega) (by omega)
  simp [TState.val,arg]

theorem lane (le : j ≤ rs.length) (pc : (x.st j).pc = 718) :
    (x.st j).regs 132 = some (t.val % 32) := by
  have eq : AluOp.apply (.and 32) [t.val,31] = t.val % 32 := by
    change (t.val &&& (2^5-1)) % 2^32 = _
    rw [Nat.and_two_pow_sub_one_eq_mod]
    omega
  rw [← eq]
  refine x.calculate start rfl le lane_saved compute_lane (by omega) pc.le ?_
  intro k hk site
  have arg := thread h x start (by omega : k ≤ rs.length) (by omega) site.le
  simp [TState.val,arg]

theorem at_entry (le : j ≤ rs.length) (pc : (x.st j).pc = 718) :
    Start (t.val % 32) (x.st j) := by
  have site : (ℓ.env program u t).code[(x.st j).pc]? =
      some (none,.alu (.setp .lt 32 false) 604 [.reg 132,.imm 4]) := by rw [pc]; exact first
  exact ⟨pc,x.unfaulted start le site rfl,lane h x start le pc⟩

end Lachesis.Gemm.Scheduler
