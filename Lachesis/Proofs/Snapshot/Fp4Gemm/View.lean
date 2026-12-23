import Proofs.Snapshot.Fp4Gemm.Beats
import Proofs.Snapshot.Shared.Project.Units
import Proofs.Kit.Warp.Election

/-! # An execution seen from its threads

The runs of a launch with an admitted execution of their events, or, in a stall, of the events done. The records may hold
effects issued past an undefined step (`Prog.Later`), so that nothing here supposes the kernel defined. -/
namespace Lachesis.Fp4
open Front Static Project Warp
open Flow (Term Valuation State)

variable {ℓ : KLaunch} {E : Type}

structure View (ℓ : KLaunch) (runs : Thread ℓ → List (StepOut Loc)) (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) where
  name : E → Name (Thread ℓ) Loc
  index : Index (ℓ.prog program) runs G name
  units : Units runs name
  run : ∀ t, Trace ((ℓ.prog program).env t) (runs t)
  start : ∀ t, (run t).st 0 = ((ℓ.prog program).env t).start
  met : (ℓ.prog program).Met runs
  issued : ∀ t, Prog.Later ((ℓ.prog program).env t) ((ℓ.prog program).env t).start (runs t)
  admitted : G.Admitted

end Lachesis.Fp4
