import Kernels.GemmListener.Out
import Kernels.GemmListener.WorldAll

/-! # What the product computes, proved

The statement's words are in `Computes.lean`, as they were given.
-/

namespace Lachesis.GemmListener
open Front

/-- **Every complete run leaves each number as its sum, scaled, where all that enters is finite, and within the error allowed of the exact one where it is `Clear`; and it writes nothing else.** -/
theorem results : ∀ d, decodeKernelText text = .ok d → ∀ k, Contract k → k.Admits d →
    ∀ runs, (k.prog d).Runs runs → (k.prog d).Complete runs → ∀ (E : Type) (X : Exec _ E), (k.prog d).Executes runs X → X.Admitted →
      (∀ i < M k, ∀ j < N k, Element k d X i j ∧ Close k d X i j) ∧ Confined k X := by
  intro d hd k hk ha runs hr hc E X hx hX
  obtain ⟨W, R, rfl, rfl, hD, -⟩ := whole ⟨hk, ha, Decoded.of hd⟩ ⟨Prog.runs_later hr.1, hr.2⟩ hx hX
  exact elements R (hD hc) hc

end Lachesis.GemmListener
#print axioms Lachesis.GemmListener.results
