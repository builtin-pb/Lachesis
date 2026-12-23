import Proofs.Snapshot.Fp8Gemm.Iterations.Observations
import Proofs.Snapshot.Fp8Gemm.Iterations.Armer
import Proofs.Snapshot.Fp8Gemm.Traffic.Peers
import Proofs.Snapshot.Shared.Slice.Operands
import Proofs.Snapshot.Shared.Slice.Branch

/-! # A common description of the two physical loop bodies -/
namespace Lachesis.Gemm.Iterations
open Front Project Flow Scheduler Reader

variable {ℓ : KLaunch}
  {t : Thread ℓ} {r : Fin 4}
  {n k : Nat}

namespace Load

inductive Part | first | rest deriving DecidableEq, Repr

namespace Part
def openAt : Part → Nat | first => 439 | rest => 495
def closeAt : Part → Nat | first => 489 | rest => 542
def cursor : Part → Nat | first => 371 | rest => 409
def left : Part → Nat | first => 470 | rest => 527
def right : Part → Nat | first => 483 | rest => 538
/-- Where rank `r` sends a piece. A leader sends the second half of `A` from its own line. -/
def copy (p : Part) (r : Nat) : Traffic.Input → Nat
  | .A k => p.left + 5*(k.val*(1-r%2))
  | .B => p.right
def syncReg : Part → Nat | first => 391 | rest => 430
def barrier : Part → Nat | first => 374 | rest => 412
def waitAt (p : Part) := p.openAt + 5
def armAt (p : Part) := p.openAt + 8
def voteAt (p : Part) := p.openAt + 17
def flag (p : Part) := p.barrier + 13
noncomputable def slice : Part → Slice.Fragment | first => firstPass | rest => nextPass

def entry (p : Part) (r n : Nat) (pay : Bool) : Values :=
  [(194,some (r%2)),(342,some (!pay).toNat),(340,some (sent n)),(p.cursor,some (n%8))]

def values (r t n : Nat) (pay pick : Bool) (odd : Nat) : Valuation :=
  bindInputs r t pick fun
    | 194 => odd
    | 342 => (!pay).toNat
    | 340 => sent n
    | 371 | 409 => n%8
    | _ => 0

/-- Slot and parity are the only varying inputs, besides the two
ballots. The arm predicate and actual election are established separately. -/
def args (r t n : Nat) (pay pick : Bool) : Valuation := values r t n pay pick (r%2)

variable (p : Part) (rank tid index : Nat) (pay pick : Bool)
local notation "B" => Part.slice p
local notation "ρ" => args rank tid index pay pick

set_option maxRecDepth 64000
set_option maxHeartbeats 8000000

theorem checked : (B).check limits program.body := by cases p; exact firstChecked; exact nextChecked
theorem lo : (B).first = p.openAt := by cases p <;> by_reduction
theorem hi : (B).last = p.closeAt := by cases p <;> by_reduction
theorem external : (B).supplied = [(p.voteAt,p.flag,.var 2)] := by cases p <;> by_reduction
theorem init : (B).regs (B).first ρ = p.entry rank index pay := by cases p <;> by_reduction

theorem wait : (B).required program.body ρ p.waitAt := by cases p <;> by_reduction
theorem arm :
    (B).guardAt program.body ρ (p.armAt-1) (p.armAt+1) p.armAt pay := by
  cases p <;> cases pay <;> by_reduction

/-- The elected lane issues each of its rank's copies. -/
theorem send (d : Traffic.Input) :
    (B).guardAt program.body ρ (p.openAt+22) (p.right+1) (p.copy rank d) pick := by
  unfold args copy
  rcases Nat.mod_two_eq_zero_or_one rank with e|e <;> rw [e] <;> clear e <;>
    rcases d with k|_ <;> (try fin_cases k) <;> cases p <;> cases pick <;> cases pay <;> by_reduction

end Part

end Load

end Lachesis.Gemm.Iterations
