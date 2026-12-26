import Kernels.Adam.Thread
import Kernels.Adam.Sample
import Proofs.Exist.Decoded

/-! # FusedAdam in AdamW and L2 modes

Each thread owns its elements. A bounded walk covers both arms and every tail, including empty visits. No thread waits on another.
-/

namespace Lachesis.Adam

open Front

/-- Every admitted launch meeting the host contract is safe. -/
theorem safe {d : KDecoded} (hd : decodeKernelText text = .ok d) {ℓ : KLaunch} (hc : Setup ℓ d) :
    (ℓ.prog d).Safe := by
  have h := Decoded.of hd
  have ⟨hp,calm,hw,_⟩ := h.2.2.2
  exact Flow.private_safe (Own ℓ) (bound ℓ) hc.admits hp.2.2.2 hp.2.1 calm hw
    (fun _ _ => Own.init hc) (fun _ _ _ => Own.unique hc) (fun _ _ => Own.not_param)
    (fun _ => thread hc h)

#print axioms safe

/-- No CTA barrier counts or tensor maps remain to check. -/
private theorem fit {d : KDecoded} (hd : decodeKernelText text = .ok d)
    {ℓ : KLaunch} (hc : Setup ℓ d) : Exist.Fit (ℓ.prog d) := by
  obtain ⟨hp,_,_,_,calm,_⟩ := Decoded.of hd
  refine Exist.fit_of_decoded hd hc.cluster hp ?_ ?_ ?_ ?_
  · exact fun _ _ _ _ _ _ _ _ h => (Bool.false_ne_true (calm _ (List.mem_of_getElem? h))).elim
  · exact fun _ _ _ _ _ h => (Bool.false_ne_true (calm _ h)).elim
  · simp [Realizable.Elements,hc.maps]
  · intro _ _ _ _ _ _ _ _ _
    refine ⟨fun _ _ _ h => (Bool.false_ne_true (calm _ (List.mem_of_getElem? h))).elim,?_⟩
    intro _ _ hv _ hu
    rw [(valid_calm calm hv).1] at hu
    cases hu

/-- The contract admits a run in which each read takes the last write. -/
theorem serial_of_contract {d : KDecoded} (hd : decodeKernelText text = .ok d)
    {ℓ : KLaunch} (hc : Setup ℓ d) : Exist.SerialRealizable (ℓ.prog d) :=
  Exist.serial_of_safe (fit hd hc) (safe hd hc)

/-- Every launch the contract admits has a complete execution. -/
theorem realizable {d : KDecoded} (hd : decodeKernelText text = .ok d) {ℓ : KLaunch} (hc : Setup ℓ d) :
    Realizable (ℓ.prog d) :=
  Exist.realizable_of_safe (fit hd hc) (safe hd hc)

#print axioms serial_of_contract

/-- The three-block example has a complete run on a B300 in either mode. -/
theorem sample_realizable (adamw : Bool) : Realizable ((sample adamw).prog text.program) :=
  realizable text.decoded ⟨sample_contract, sample_admits adamw⟩

/-- The text decodes, a launch meets the contract, and every such launch is safe and has a complete run. -/
theorem claim : KernelClaim text fun ℓ _ => Contract ℓ := by
  refine ⟨_, text.decoded, by decide +kernel, ⟨sample, sample_admits true, sample_contract⟩, ?_⟩
  intro ℓ ha hc
  exact ⟨safe text.decoded ⟨hc, ha⟩, realizable text.decoded ⟨hc, ha⟩⟩

#print axioms claim

end Lachesis.Adam
