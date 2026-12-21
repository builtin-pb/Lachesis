import Proofs.FA4.Elements
import Proofs.FA4.Output.Statement
import Proofs.FA4.Statement
import Proofs.Exist.Decoded

/-!
# Realizability on the whole launch contract

The only parameter slots large enough for a map are exactly one map
wide. Nonoverlap then identifies each entry of the launch's map list
with the entry returned by a lookup at one of those slots, and each
tensor copy reads one of those maps (`Forward.placed`).
-/

namespace Lachesis.FA4.Out.Proof

open Lachesis.Front

variable {ℓ : KLaunch} {d : KDecoded}

theorem elements (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d) :
    Realizable.Elements ℓ :=
  hc.toForward.elements (of_decode params_of hd) (by decide)

theorem barriers (hd : decodeKernelText text = .ok d) : Exist.Counts (ℓ.prog d) ∧ Exist.Syncs (ℓ.prog d) := by
  have hi : (decodeKernelText text).toOption.map (fun d => d.body.all fun p => match p.2 with
      | .bar _ x f => (x matches .imm _) && (f matches .sync | .arrive) | _ => true) = some true := by native_decide
  rw [hd] at hi
  exact ⟨Exist.counts_of_immediate (Option.some.inj hi), Exist.syncs_of_immediate (Option.some.inj hi)⟩

/-- The contract and the decoded body supply the same launch facts
for an arbitrary execution and one with fixed approximation choices. -/
theorem fit (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d) : Exist.Fit (ℓ.prog d) :=
  Exist.fit_of_decoded hd hc.cluster (single_of hd).1 (barriers hd).1 (barriers hd).2 (elements hd hc)
    (hc.toForward.placed hd)

/-- Every launch satisfying the contract has complete runs of all its threads and an admitted execution of them. -/
theorem realizable (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d) : Realizable (ℓ.prog d) :=
  Exist.realizable_of_safe (fit hd hc) (safe hd hc)

#print axioms realizable

end Lachesis.FA4.Out.Proof
