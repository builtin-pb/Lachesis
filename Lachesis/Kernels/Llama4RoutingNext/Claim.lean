import Kernels.Llama4RoutingNext.Safe
import Kernels.Llama4RoutingNext.Stall
import Kernels.Llama4RoutingNext.Compute
import Proofs.Exist.Decoded

/-!
# A routing kernel that is told on the device how many tokens there are: the claim, proved

`Contract.lean` has the text, the contract and two calls, as `host.md` explains them. `Count.lean` shows that every thread loads the caller's count, `Walk0.lean` to `Walk10.lean` that a thread follows its tree, `World.lean` that no line fails (`defined`), `Safe.lean` that every admitted execution is right, and `Stall.lean` that no thread waits for ever. `Outputs.lean` states what the kernel computes, and `Compute.lean` proves it. A safe launch has a complete run (`Proofs/Exist`).
-/

namespace Lachesis.Llama4RoutingNext
open Front

variable {k : KLaunch} {d : KDecoded}

theorem safe (h : Setup k d) : (k.prog d).Safe := by
  refine Prog.safe_of (defined h) ⟨steps k, fun runs hr E G he ha _ => ?_⟩ (no_hang h)
  choose z hz using hr.1
  obtain ⟨A, ts, F', W, hb⟩ := world h hr he ha z hz
  exact ⟨fun t => (hb t).1, W.right⟩

theorem realizable (h : Setup k d) (hd : decodeKernelText text = .ok d) : Realizable (k.prog d) := by
  have hbar : (d.body.all fun p => match p.2 with | .bar _ x f => (x matches .imm _) && (f matches .sync | .arrive) | _ => true) = true := by
    rw [h.dec.body]; decide +kernel
  exact Exist.realizable_of_safe (Exist.fit_of_decoded hd h.host.cluster h.dec.peers (Exist.counts_of_immediate hbar) (Exist.syncs_of_immediate hbar) (by simp [Realizable.Elements, h.host.maps])
    fun _ _ _ _ _ _ _ _ _ => ⟨fun g a b hm => by
      have := no_line h (fun i => !(i matches .cpFenceProxy ..)) (by decide +kernel) g _ (List.mem_of_getElem? hm)
      simp at this, fun _ _ hv _ hu => by rw [no_unit h hv] at hu; cases hu⟩) (safe h)

/-! ## The claim -/

/-- **Every launch that the contract admits is safe, and some run of it comes to its end.** -/
theorem claim : KernelClaim text fun k _ => Contract k := by
  obtain ⟨d, hd, hs⟩ := call_admits true
  have dec := Decoded.of hd
  exact ⟨d, hd, dec.unfused, ⟨call (2 ^ 34) true, hs, call_contract (.inl rfl) true⟩, fun k ha hc => ⟨safe ⟨hc, ha, dec⟩, realizable ⟨hc, ha, dec⟩ hd⟩⟩

/-- **The kernel's claim and what it computes**: `claim`, and at every launch that the contract admits, writes only in the words of `Out`, and at the end of every complete run the active tokens divided among places, with the maps, tiles and totals that say so (`Result`). -/
theorem claim_outputs : (KernelClaim text fun k _ => Contract k) ∧ Results := ⟨claim, results⟩

#print axioms claim
#print axioms claim_outputs

end Lachesis.Llama4RoutingNext
