import Kernels.Sampler.Lockstep.Safe
import Kernels.Sampler.Sample
import Proofs.Exist.Decoded
import Kernels.Sampler.Rounds

/-! # Safety and existence for joint top-k and top-p sampling

For each block, `won` gives a schedule for the decoded instructions, bounded by the vocabulary and the range of possible thresholds. `Lockstep.safe` transfers this bound to every admitted execution and rules out faults and stalls. Immediate barrier counts and the absence of tensor maps let `Exist.realizable_of_safe` construct a complete execution.
-/

namespace Lachesis.Sampler
open Front Lockstep Sampling
open text (program decoded)

variable {ℓ : KLaunch}

theorem no_maps (adm : ℓ.Admits program) : ℓ.maps = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro p hp
  obtain ⟨-, ⟨q, n, hq, h1, h2, -⟩, -⟩ := adm.maps p hp
  have small : program.params.all (fun q => decide (q.size ≤ 8)) = true := by by_reduction
  have := of_decide_eq_true (List.all_eq_true.mp small q (List.of_mem_zip hq).1)
  omega

set_option maxRecDepth 8000 in
theorem fits (hc : ℓ.Admits program ∧ Contract ℓ program) : Exist.Fit (ℓ.prog program) := by
  have bars : program.body.all (fun p => match p.2 with
      | .bar _ x f => (x matches .imm _) && (f matches .sync | .arrive) | _ => true) = true := by by_reduction
  have peers : program.peers = false := by by_reduction
  have fences : program.body.all (fun p => !(p.2 matches .cpFenceProxy ..)) = true := by by_reduction
  refine Exist.fit_of_decoded decoded (shape_of hc).cluster peers (Exist.counts_of_immediate bars) (Exist.syncs_of_immediate bars)
    (by simp [Realizable.Elements, no_maps hc.1]) fun _ _ _ _ _ _ t _ _ => ⟨fun g a b h => ?_, fun _ _ hv u hu => ?_⟩
  · have := List.all_eq_true.mp fences _ (List.mem_of_getElem? h); simp at this
  · cases Lockstep.shape (c := t.1) (t := t.2) plain hv <;> cases hu

/-- Each admitted launch satisfying the host contract is safe and has a complete execution. -/
theorem claim : KernelClaim text Contract := by
  refine ⟨program, decoded, ⟨rfl, rfl⟩, ⟨launch 32 32 151936 false, launches (32, 32, 151936, false) (by simp)⟩, fun ℓ adm host => ?_⟩
  have hc := And.intro adm host
  have shape := (shape_of hc).threads
  obtain ⟨N, win⟩ := won hc
  have hs := safe plain (by rw [shape]) (by rw [shape]; decide) win written
  exact ⟨hs, Exist.realizable_of_safe (fits hc) hs⟩

#print axioms claim

end Lachesis.Sampler
