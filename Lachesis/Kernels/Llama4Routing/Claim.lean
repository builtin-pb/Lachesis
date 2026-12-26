import Kernels.Llama4Routing.Safe
import Kernels.Llama4Routing.Stall
import Kernels.Llama4Routing.Compute
import Kernels.Llama4Routing.Sample
import Proofs.Exist.Decoded

/-!
# A routing kernel: the claim, proved

The kernel is the shipped one with one edit of its source, `E-bound-store.patch` (`host.md`, The text). `Contract.lean` has its text, the contract and one call. `safe` puts the parts together: no thread comes to a line without a step (`defined`), every admitted execution is right (`World.right`) and bounded (`world`), and no thread waits for ever (`no_hang`). A safe launch has a complete run (`Proofs/Exist`). `claim_outputs` adds what the kernel computes (`Results.lean`, proved in `Compute.lean`). `Sample.lean` has a second call that the contract admits, with tiles of 192.
-/

namespace Lachesis.Llama4Routing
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
  obtain ⟨d, hd, hs⟩ := sample_admits
  have dec := Decoded.of hd
  exact ⟨d, hd, dec.unfused, ⟨sample, hs, sample_contract⟩, fun k ha hc => ⟨safe ⟨hc, ha, dec⟩, realizable ⟨hc, ha, dec⟩ hd⟩⟩

/-- **The kernel's claim and what it computes**: `claim`, and at every launch that the contract admits, writes only in the words of `Out`, and at the end of every complete run the tokens divided among places, with the maps, tiles and totals that say so (`Result`). -/
theorem claim_outputs : (KernelClaim text fun k _ => Contract k) ∧ Results := ⟨claim, results⟩

#print axioms claim
#print axioms claim_outputs

end Lachesis.Llama4Routing
