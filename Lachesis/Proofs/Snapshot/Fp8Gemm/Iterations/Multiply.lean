import Proofs.Snapshot.Shared.Project.Ballots
import Proofs.Snapshot.Fp8Gemm.Iterations.Descriptors
import Proofs.Snapshot.Fp8Gemm.Iterations.Residue

/-! # Predicates and barrier operands across the four multiplies -/
namespace Lachesis.Gemm.Iterations
open Front Project Flow Scheduler Reader

variable {a b : Nat}
  {l : Fin 32}
  {i : Nat}

open Prologue
namespace Mma

def ballots : List Ballot := [
  ⟨916,769,770,766,913⟩,⟨932,784,785,781,929⟩,⟨951,802,803,799,948⟩,
  ⟨972,822,823,819,969⟩,⟨991,838,839,835,988⟩]

def inspect (_ : Nat) (l : Flow.Line) : List (Src Nat) :=
  match l with
  | (some (d,_),.bra _) => [.reg d]
  | (_,.commit a _) => [a]
  | (_,.mma _ _ _ a _ b i _ _ _) => [a,b,i]
  | _ => Slice.signals l

set_option maxRecDepth 64000
set_option maxHeartbeats 8000000

noncomputable def body : Slice.Fragment := by_elab
  Slice.extract text 895 1002 (constants.map Prod.fst) inspect limits (Ballot.supply ballots 2)

theorem checked : body.check limits program.body := by by_reduction
theorem lo : body.first = 895 := by by_reduction
theorem hi : body.last = 1002 := by by_reduction
theorem fields : body.supplied = Ballot.supply ballots 2 := by by_reduction
theorem verified : ∀ b ∈ ballots, b.Good program := by decide +kernel

end Mma

end Lachesis.Gemm.Iterations
