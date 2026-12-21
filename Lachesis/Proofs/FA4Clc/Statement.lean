import Proofs.FA4Clc.Memory
import Proofs.FA4Clc.Progress
import Proofs.FA4.Elements
import Proofs.Exist.Decoded

/-!
# Safety and existence of a complete execution

The launch and the decoded barrier counts give fitness. Safety
then supplies a complete run, including the responses to cancellation
requests.
-/

namespace Lachesis.FA4Clc

open Lachesis.Front

/-- Every admitted prefix is bounded and free of races, reads of leftover
contents and other wrong steps. Each live thread has a valid next step,
no run hangs under D-FAIR, and no complete run faults. This includes
every assignment of cancelled clusters to running CTAs. -/
theorem safe {d : KDecoded} (hd : decodeKernelText text = .ok d) {ℓ : KLaunch} (hc : Contract ℓ d) :
    (ℓ.prog d).Safe :=
  ⟨Proof.defined_steps hd hc,
    ⟨Proof.bound ℓ d,fun _ hr _ _ he ha => Proof.prefixes hd hc hr he ha⟩,
    (Proof.responds hd hc).no_hang⟩

/-- There is a complete admitted execution at every launch in the contract. A thread of a cancelled cluster is
complete without taking any steps. -/
theorem complete {d : KDecoded} (hd : decodeKernelText text = .ok d)
    {ℓ : KLaunch} (hc : Contract ℓ d) : Realizable (ℓ.prog d) := by
  have hi : (decodeKernelText text).toOption.map (fun d => d.body.all fun p => match p.2 with
      | .bar _ x f => (x matches .imm _) && (f matches .sync | .arrive) | _ => true) = some true := by native_decide
  exact Exist.realizable_of_safe (Exist.fit_of_decoded hd hc.cluster (single_of hd).1
    (Exist.counts_of_immediate (FA4.of_decode hi hd)) (Exist.syncs_of_immediate (FA4.of_decode hi hd))
    (hc.toForward.elements (FA4.of_decode params_of hd) (by decide)) (hc.toForward.placed hd)) (safe hd hc)

#print axioms safe
#print axioms complete

end Lachesis.FA4Clc
