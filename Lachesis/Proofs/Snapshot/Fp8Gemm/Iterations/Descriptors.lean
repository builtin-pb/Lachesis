import Proofs.Snapshot.Fp8Gemm.Iterations.Observations
import Proofs.Snapshot.Fp8Gemm.Iterations.Mma
import Proofs.Snapshot.Shared.Slice.Saved

/-! # The two descriptor bases survive every iteration -/
namespace Lachesis.Gemm.Iterations
open Front Project Flow Scheduler Reader

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t : Thread ℓ} {r : Fin 4}
  {i : Nat}

namespace Mma

def descA : Nat := 0x4000404000010000 + 2176
def descB : Nat := 0x4000404000010000 + 10368

def constants : Values :=
  [(688,some descA),(693,some descB),(700,some (descA % 2^32)),(702,some (descB % 2^32))]

set_option maxRecDepth 64000
set_option maxHeartbeats 6000000

noncomputable def setup : Slice.Fragment := by_elab
  Slice.extract text 810 837 (constants.map Prod.fst) (fun _ _ => []) limits

private theorem check : setup.check limits program.body := by by_reduction
private theorem entrance : Interval.check ⟨811,836,[]⟩ program.body := by by_reduction
private theorem once : Interval.check ⟨0,836,[]⟩ program.body := by by_reduction
private theorem frame : Interval.check ⟨837,1081,constants.map Prod.fst⟩ program.body :=
  by by_reduction
private theorem straight : intact 810 837 [] program.body := by by_reduction

def params (r t : Nat) : Valuation := bindInputs r t false (fun _ => 0)

private theorem four : ∀ r : Fin 4, setup.regs setup.last (params r 0) = constants := by
  decide +kernel

private theorem tuple (r t : Nat) (hr : r < 4) : setup.regs setup.last (params r t) = constants := by
  have eq : setup.regs setup.last (params r t) = setup.regs setup.last (params r 0) := by by_reduction
  exact eq.trans (four ⟨r,hr⟩)

variable {h : Host ℓ program a b c} {v : View h runs G}

theorem descriptors (le : i ≤ (runs t).length) (pc : ((v.run t).st i).pc = 895) :
    Has ((v.run t).st i) constants := by
  have fixed : Slice.Fixed ((ℓ.prog program).env t) limits (params (ℓ.clusters.rank t.1) t.2) :=
    bounded h false (reg:=fun _ => 0) (by intro; decide)
  refine Slice.Fragment.saved (v.start t) rfl fixed (config h) check (a:=810) (z:=836)
    (by by_reduction) (by by_reduction) (by by_reduction) (by decide)
    entrance once straight frame (vs:=[]) (by by_reduction) (tuple _ _ (h.rank_lt t.1))
    le (by rw [pc]; decide) (by rw [pc]; decide) (by intros; trivial)

end Mma

end Lachesis.Gemm.Iterations
