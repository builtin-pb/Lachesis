import Proofs.Snapshot.Fp8Gemm.Numeric.Kernel
import Proofs.Snapshot.Fp8Gemm.Numeric.Multiply
import Proofs.Snapshot.Fp8Gemm.Result.Computes
import Proofs.Snapshot.Fp8Gemm.Claimed

/-! # The claim, with its output and its error bound -/
namespace Lachesis.Gemm
open Front Project Flow Result

/-- **Every clear element of `out` is within the stated error of the exact scaled product**, in every complete execution of
every launch the host makes. -/
theorem Numeric.close {ℓ : KLaunch} {a b c : Nat} (h : Host ℓ program a b c)
    {runs : Thread ℓ → List (StepOut Loc)} (hr : (ℓ.prog program).Runs runs) (done : (ℓ.prog program).Complete runs)
    {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} (hx : (ℓ.prog program).Executes runs G) (ad : G.Admitted) :
    Numeric.Within ℓ program G := by
  choose S run fate using id done
  obtain ⟨v,win,F,_⟩ := full_at h hr hx ad run
  refine (Numeric.computed ⟨F,hr,hx⟩ (Result.once F) (Numeric.multiplied F) (Numeric.multiplied_cells F)).within ?_ (computes h hr done hx ad).1
  have low := h.sizes.1
  have cap := h.capacity.1
  unfold memory at cap
  nlinarith

/-- **The claim and its bound**: the PTX decodes; every launch the host makes is safe and has a complete admitted execution;
and every one of its complete admitted executions computes `Output` and leaves each element of `out` whose inputs are
`Clear` within the allowed error of the exact scaled product (`Within`). -/
theorem claim_within : KernelClaim text Contract ∧
    ∀ ℓ d, decodeKernelText text = .ok d → Contract ℓ d → ∀ runs, (ℓ.prog d).Runs runs → (ℓ.prog d).Complete runs →
      ∀ (E : Type) (X : Exec _ E), (ℓ.prog d).Executes runs X → X.Admitted →
        Result.Output ℓ d X ∧ Numeric.Within ℓ d X := by
  refine ⟨claimed,fun ℓ d dec ⟨_,_,_,con⟩ runs hr done E X hx ad => ?_⟩
  obtain rfl : program = d := Except.ok.inj (decoded.symm.trans dec)
  exact ⟨computes con hr done hx ad,Numeric.close con hr done hx ad⟩

#print axioms claimed
#print axioms Result.output
#print axioms claim_within
end Lachesis.Gemm
