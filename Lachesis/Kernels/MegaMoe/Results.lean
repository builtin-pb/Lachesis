import Kernels.MegaMoe.Claim
import Kernels.MegaMoe.Numbers
import Kernels.MegaMoe.RestM
import Kernels.MegaMoe.Num7
import Kernels.MegaMoe.TailM

/-!
# What the layer computes, proved

`Output` (`Layer.lean`) follows a row through the buffer (`Numbers`): from the input to its place in the pool, with its scales and its weight (`Seed…`); into the stages (`Fill…`) and through the 64 multiplies of 32 terms each (`Prod…`); from the epilogue's registers to the numbers between the products (`Num…`); once more so through the second matrix; and from the results to the output (`Tail…`). What a finished run leaves beside, the words for the next launch among it, is `remains` (`Rest…`).
-/

namespace Lachesis.MegaMoe
open Front Exec World

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

theorem layer (hx : (k.prog d).Executes W.runs W.H) (hc : (k.prog d).Complete W.runs) : Layer W where
  first := Num.layer_first hx hc
  second := Num.layer_second hx hc
  out _ h _ hh := out_numbers hx hc (rooms_safe W hx) h hh

/-- **What the kernel computes**: every complete execution of every launch that the contract admits computes the layer. -/
theorem results : ∀ d, decodeKernelText text = .ok d → ∀ k C, Contract k C → k.Admits d →
    ∀ runs, (k.prog d).Runs runs → (k.prog d).Complete runs → ∀ (E : Type) (X : Exec _ E), (k.prog d).Executes runs X → X.Admitted → Output k d C X := by
  intro d hd k C hC ha runs hr hc E X hx hX
  let W := World.of (⟨hC, ha, Decoded.of hd⟩ : Setup k d C) (runs := runs) ⟨hr.later, hr.2⟩ hx hX
  exact output_of (W := W) hx (World.remains hx hc (rooms_safe W hx)) (layer hx hc)
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.results
