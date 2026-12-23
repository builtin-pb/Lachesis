import Proofs.Snapshot.Fp8Gemm.Reader.Cover
import Proofs.Snapshot.Fp8Gemm.Scheduler.Select

/-! # Checking every role from the shared dispatch point -/

namespace Lachesis.Gemm

open Front Project Flow Reader Scheduler

inductive Job
  | schedule
  | work (d : Client)
  | idle
  deriving DecidableEq

def job (r w : Nat) : Job :=
  if w = 2 then .work .loader else if w = 1 ∧ r = 0 then .schedule
  else if w = 0 then .work .mma else if 4 ≤ w then .work .output else .idle

namespace Job
def beginAt : Job → Nat
  | .schedule => 718
  | .work d => (Reader.sites d).first
  | .idle => 1853

def delay : Job → Nat
  | .work .loader => 1
  | .schedule => 5
  | .work .mma => 7
  | _ => 9

def path (r w : Nat) : Block where
  pc := 372
  inputs := [(16,some (.lit w)),(23,some (.lit r)),
    (309,some (.lit (AluOp.apply (.setp .ne 32 false) [w,2])))]
  outputs := []
  bound := 10
  stop _ p := p == (job r w).beginAt
  args := {window := r * PTX.ctaSharedWindow}

set_option maxRecDepth 64000
set_option maxHeartbeats 15000000 in
theorem branch {r w : Nat} (hr : r < 4) (hw : w < 8) :
    (path r w).check program.body.toArray =
      some ⟨.done (job r w).delay,(job r w).beginAt,[]⟩ := by
  interval_cases r <;> interval_cases w <;> by_reduction

theorem pred : program.body[370]? =
    some (none,.alu (.setp .ne 32 false) 309 [.reg 16,.imm 2]) := by by_reduction
theorem saved : Interval.check ⟨371,372,[309]⟩ program.body := by by_reduction
theorem beforeGate : intact 0 372 [] program.body := by by_reduction
theorem start_plain : unmasked program.body 372 := by by_reduction

def finish : Job → Nat
  | .work .loader => 713
  | .schedule => 807
  | .work .mma => 1081
  | _ => 1853

theorem within (z : Job) : intact z.beginAt z.finish [] program.body := by
  cases z with
  | work d => cases d <;> by_reduction
  | _ => by_reduction

theorem end_site (z : Job) : z.finish = 1853 ∨
    program.body[z.finish]? = some (none,.bra 1853) := by
  cases z with
  | work d => cases d <;> first | exact .inl rfl | exact .inr (by by_reduction)
  | schedule => exact .inr (by by_reduction)
  | idle => exact .inl rfl

end Job
end Lachesis.Gemm
