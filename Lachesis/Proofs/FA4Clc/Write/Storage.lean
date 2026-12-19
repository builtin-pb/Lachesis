import Proofs.FA4Clc.Write.Trace
import Proofs.Kit.Barriers.Continue.Range

/-! # Fixed launch facts for the footprint proof -/

namespace Lachesis.FA4Clc.Proof.Out
open Front Flow Flow.Barriers

def storage : Var := ⟨"__dynamic_shmem__0",.shared,1024,232448,1024,[]⟩

theorem addressSpace :
    (decodeKernelText text).toOption.map
      (fun d => (Footprints.array d 232448,d.V.vars.filter (·.space == .global))) =
      some (some storage,[]) := by native_decide

theorem storage_eq {d : KDecoded} {ℓ : KLaunch} (hd : decodeKernelText text = .ok d)
    (single : ℓ.cluster = (1,1,1)) (smem : 232448 ≤ ℓ.dyn) :
    Footprints.Holds storage d ℓ ∧ d.V.vars.filter (·.space == .global) = [] := by
  have h := addressSpace
  rw [hd] at h
  simp only [Except.toOption,Option.map_some,Option.some.injEq,Prod.mk.injEq] at h
  exact ⟨Footprints.array_holds single h.1 smem,h.2⟩

#print axioms storage_eq
end Lachesis.FA4Clc.Proof.Out
