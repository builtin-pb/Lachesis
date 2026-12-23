import Proofs.Snapshot.Fp8Gemm.Result.Element
import Proofs.Snapshot.Fp8Gemm.Result.Scales
import Proofs.Snapshot.Fp8Gemm.Result.Bytes
import Proofs.Snapshot.Fp8Gemm.Result.Sums
import Proofs.Snapshot.Fp8Gemm.Result.Blocks

/-! # What every complete execution computes: the output -/
namespace Lachesis.Gemm.Result
open Front Project Flow

/-- A complete execution, seen whole. -/
theorem computes {ℓ : KLaunch} {a b c : Nat} (h : Host ℓ program a b c) {runs : Thread ℓ → List (StepOut Loc)}
    (hr : (ℓ.prog program).Runs runs) (done : (ℓ.prog program).Complete runs) {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
    (hx : (ℓ.prog program).Executes runs G) (ad : G.Admitted) : Output ℓ program G := by
  choose S run fate using id done
  obtain ⟨v,win,F,ends⟩ := full_at h hr hx ad run
  exact ⟨fun i hi j hj => element F ends fate (scales F) (bytes F) (sums F) hi hj,blocks F,reach F⟩

/-- **Every complete admitted execution of every launch computes its output.** -/
theorem output : ∀ ℓ d, decodeKernelText text = .ok d → Contract ℓ d → ∀ runs, (ℓ.prog d).Runs runs → (ℓ.prog d).Complete runs →
    ∀ (E : Type) (X : Exec _ E), (ℓ.prog d).Executes runs X → X.Admitted → Output ℓ d X := by
  intro ℓ d dec ⟨_,_,_,con⟩ runs hr done E G hx ad
  obtain rfl : program = d := Except.ok.inj (decoded.symm.trans dec)
  exact computes con hr done hx ad

end Lachesis.Gemm.Result
