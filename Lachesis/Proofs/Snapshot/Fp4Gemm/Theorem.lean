import Proofs.Snapshot.Fp4Gemm.Claim
import Proofs.Snapshot.Fp4Gemm.SumsLast
import Proofs.Snapshot.Fp4Gemm.Elements
import Proofs.Snapshot.Fp4Gemm.BoundSum

/-! # The claim, with its output and its error bound -/
namespace Lachesis.Fp4
open Front Static Project Warp

section
variable {ℓ : KLaunch} {E : Type} {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {v : View ℓ runs G} {wins : Thread ℓ → Bool} {T : Tale v (fun t => (runs t).length) wins}

/-- **What a complete execution computes.** -/
theorem computes (D : Done T) : Output ℓ program G :=
  ⟨fun _ hi _ hj => Elements.element D.toWhole D.full (last_all D.toWhole) hi hj,fun _ _ _ _ wr iss => sums_all D.toWhole wr iss,
    fun _ _ wr ni at_ glob => Elements.global_only D.toWhole wr ni at_ glob⟩
end

/-- **Every complete execution of every launch the host makes computes `Output`.** -/
theorem outputs (ℓ : KLaunch) (d : KDecoded) (dec : decodeKernelText text = .ok d) (con : Contract ℓ d) (runs) (hr : (ℓ.prog d).Runs runs) (done : (ℓ.prog d).Complete runs)
    (E : Type) (X : Exec _ E) (hx : (ℓ.prog d).Executes runs X) (ad : X.Admitted) : Output ℓ d X := by
  obtain rfl : program = d := Except.ok.inj (decoded.symm.trans dec)
  obtain ⟨v,wins,T,D⟩ := done_tale (.of con) hr done hx ad
  exact computes D

/-- **The claim, its output and its bound**: the PTX decodes; every launch the host makes is safe and has a complete admitted
execution; and every one of its complete admitted executions computes `Output` and, on inputs meeting `Values`, leaves every
element of `out` `Within` the bound. -/
theorem claim_within : KernelClaim text Contract ∧
    ∀ ℓ d, decodeKernelText text = .ok d → Contract ℓ d → ∀ runs, (ℓ.prog d).Runs runs → (ℓ.prog d).Complete runs →
      ∀ (E : Type) (X : Exec _ E), (ℓ.prog d).Executes runs X → X.Admitted →
        Output ℓ d X ∧ (Numeric.Values ℓ d → Numeric.Within ℓ d X) := by
  refine ⟨claimed,fun ℓ d dec con runs hr done E X hx ad => ⟨outputs ℓ d dec con runs hr done E X hx ad,fun V => ?_⟩⟩
  obtain rfl : program = d := Except.ok.inj (decoded.symm.trans dec)
  obtain ⟨v,wins,T,D⟩ := done_tale (.of con) hr done hx ad
  exact Numeric.within D.toWhole D.full V (Numeric.last_values D.toWhole V)

#print axioms claimed
#print axioms outputs
#print axioms claim_within
end Lachesis.Fp4
