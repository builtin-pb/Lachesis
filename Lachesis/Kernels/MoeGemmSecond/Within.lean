import Kernels.MoeGemmSecond.Close
import Kernels.MoeGemmSecond.Output
import Kernels.MoeGemmSecond.Claim

/-! # The claim, with what the kernel computes and how near that is -/

namespace Lachesis.MoeGemmSecond
open Front

theorem Result.accurate {k : KLaunch} {E : Type} {G : Exec (ids (Fin k.nctas × Fin k.nthreads) Nat Nat Loc) E} (h : Result k G) : Accurate k G := by
  intro g hg m hm n hn hC
  obtain ⟨ls, w, h1, h2, h3⟩ := h g hg m hm n hn
  obtain ⟨v, hv, h4, h5⟩ := product_close hC
  obtain rfl := h3 v hv
  exact ⟨ls, w, h1, h2, h4, h5⟩

/-- **The claim, its results and their bound**: every launch that the contract admits is safe, and some run of it comes to its end; whatever its threads issue writes nothing but the output's tiles; and a complete run leaves each counted element the kernel's product, finite and within the allowed error of the exact one where the token and the row of weight are clear. -/
theorem claim_within : (KernelClaim text fun k _ => Contract k) ∧
    ∀ (k : KLaunch) (d : KDecoded), decodeKernelText text = .ok d → Contract k → k.Admits d → ∀ runs, (k.prog d).Issued runs → ∀ (E : Type) (G : Exec _ E), (k.prog d).Executes runs G → G.Admitted →
      Confined k G ∧ ((k.prog d).Complete runs → Result k G ∧ Accurate k G) := by
  refine ⟨claim, fun k d dec hc ha runs hi E G he had => ?_⟩
  obtain ⟨h1, h2⟩ := results k d dec hc ha runs hi E G he had
  exact ⟨h1, fun h => ⟨h2 h, (h2 h).accurate⟩⟩

#print axioms claim_within
end Lachesis.MoeGemmSecond
