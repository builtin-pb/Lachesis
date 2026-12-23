import Proofs.Snapshot.Fp8Gemm.Iterations.Mma
import Proofs.Snapshot.Fp8Gemm.Prologue.Path
import Proofs.Snapshot.Shared.Project.Computed

/-! # The arrival that arms the six deliveries -/
namespace Lachesis.Gemm.Iterations
open Front Project Flow Scheduler Reader

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t : Thread ℓ} {r : Fin 4}
  {i j k : Nat}

open Prologue
namespace Load

variable {h : Host ℓ program a b c} (v : View h runs G)
local notation "X" => v.run t
local notation "L" => List.length (runs t)
local notation "R" => ℓ.clusters.rank (Fin.val (Prod.fst t))

variable {win : Nat → Nat → Fin 32}
def charge (r : Nat) (w : Bool) := decide (r % 2 = 0) && w
def skipCharge (r : Nat) (w : Bool) := (!charge r w).toNat

open Relay
section
set_option maxRecDepth 64000
set_option maxHeartbeats 7000000
trace_registers armer from text in program.body at 45 => 50 with [16,19,24] => [54]

private theorem start45 : Interval.check ⟨46,49,[]⟩ program.body := by by_reduction
private theorem once49 : Interval.check ⟨0,49,[]⟩ program.body := by by_reduction
private theorem keep54 : Interval.check ⟨50,405,[54]⟩ program.body := by by_reduction
private theorem keep321 : Interval.check ⟨406,643,[342]⟩ program.body := by by_reduction
private theorem invert : program.body[405]? = some (none,.alu (.not 1) 342 [.reg 54]) :=
  by by_reduction
end

private theorem enabled (elec : Warp.Elections ℓ program runs (won win))
    (role : View.assigned t .loader) (live : i ≤ L) (pc : ((X).st i).pc = 405) :
    ((X).st i).regs 54 = some (charge R (won win t)).toNat := by
  have w := role.loader_warp
  refine Calculation.saved (v.start t) rfl (by decide) start45 once49 keep54
    armer_ok live (by omega) pc.le (vs := [(16,some 2),(19,some (if won win t then 1 else 0)),
      (24,some (R%2))]) ?_ ?_
  · intro k lt hk
    exact ⟨(firstWarp v t (i := k) (by omega) (by omega) (by omega)).trans (congrArg _ w),
      Prologue.firstVote v elec t (i := k) (by omega) (by omega) (by omega),
      Mma.side v (k := k) (by omega) (by omega) (by omega), trivial⟩
  rw [armer_formula]
  unfold charge
  cases won win t <;> rcases (show R%2 = 0 ∨ R%2 = 1 by omega) with zero|one <;>
    first | rw [zero]; rfl | rw [one]; rfl

theorem payer (elec : Warp.Elections ℓ program runs (won win))
    (role : View.assigned t .loader) (live : i ≤ L)
    (lo : 405 < ((X).st i).pc) (hi : ((X).st i).pc ≤ 643) :
    ((X).st i).regs 342 = some (skipCharge R (won win t)) := by
  have inv : skipCharge R (won win t) = AluOp.apply (.not 1) [(charge R (won win t)).toNat] := by
    unfold skipCharge
    cases charge R (won win t) <;> rfl
  rw [inv]
  refine (X).calculate (v.start t) rfl live keep321 invert lo hi ?_
  intro j lt pc
  simp [TState.val,enabled v elec role (lt.le.trans live) pc]

end Load

end Lachesis.Gemm.Iterations
