import Proofs.FA4.Flow.Checked
import Proofs.FA4.Flow.Next
import Proofs.FA4.Memory
import Proofs.FA4.Warp.Hang
import Proofs.FA4.Warp.Publish
import Proofs.Kit.Coherent
import Proofs.Kit.Warp.Retry

/-!
# FA4 safety

The finite path checks yield one profile for all threads. For an admitted
execution it gives the exit bound and the next step, and locates both sides
of each hand-off. For issued records, the only possible failure left by
the paths and returned waits is a final deallocation. Its later effects
supply no ordinary prefix. For a proposed stall the profile ranks the
unanswered waits. Only the restriction to events already done must be
admitted in that case.
-/

namespace Lachesis.FA4

open Lachesis Lachesis.Front

/-- The two instructions excluded by the generic prefix argument are absent from the decoded body. -/
private theorem exclusions {d : KDecoded} (hd : decodeKernelText text = .ok d) (ℓ : KLaunch) :
    (∀ t, ((ℓ.prog d).env t).NoCancel) ∧
    ∀ t g k ds a, (g, Instr.ldNc k ds a) ∉ ((ℓ.prog d).env t).code := by
  have h : (decodeKernelText text).toOption.map (fun x => x.body.all fun p => match p.2 with
    | .tryCancel .. | .ldNc .. => false | _ => true) = some true := by native_decide
  rw [hd] at h
  simp only [Except.toOption, Option.map, Option.some.injEq, List.all_eq_true] at h
  exact ⟨fun _ g a mb cm hm => Bool.false_ne_true (h (g, .tryCancel a mb cm) hm),
    fun _ g k ds a hm => Bool.false_ne_true (h (g, .ldNc k ds a) hm)⟩

/-! ## The statement -/

/-- **FA4 is safe, for every launch its contract admits** (`Prog.Safe`): for the code the file's text decodes to, no
admitted execution leaves a thread with no valid step; one bound covers every thread's run in every admitted execution
of runs stopped anywhere, none of which goes wrong, and none of complete runs is faulty; and no run hangs. It says
nothing of the output (O, LSE) nor that a complete run exists: a later `claim` adds both beside it, on this
`Contract`, its own premises a further structure.

The code is FA4 as edited for the model (`kernels/index.json`, frozen): `.uni` dropped from 70 branches, the
`.rn` rounding mode written on each unmarked add, sub and mul, each ring stage re-acquired before its refill, a common
`setmaxnreg` site and `tcgen05` hand-off fences repaired, cache hints dropped, and the target set to the B300; a defect
in that kernel is a question about those edits, not a counterexample to `safe`. The environment is the model's launch
(`Front/Kernel.lean`): each CTA starts with its whole Tensor Memory free and every byte its launch gives, so no
co-resident holder shares its Tensor Memory, nothing outside the kernel writes its memory, and no programmatic
dependent launch has run before it (tx-verify's EXT-LAUNCH, here built into the launch, not premised). -/
theorem safe {d : KDecoded} (hd : decodeKernelText text = .ok d) {ℓ : KLaunch} (hc : Contract ℓ d) :
    (ℓ.prog d).Safe := by
  classical
  have cert := Cut.checked hd
  have hn := hc.threads hd
  obtain ⟨hcanc,hnc⟩ := exclusions hd ℓ
  apply Prog.safe_of_waits (d.body.length * (tiles ℓ + 1) * (2^24 + 1)) hcanc
  · obtain ⟨nodup,nowrite,_,_,C,ok⟩ := warp_facts hd
    apply Warp.ordinary_of_inputs hc.admits nodup nowrite (full_warps hd hc)
      ok (warp_block hd hc)
    intro runs hr inputs
    obtain ⟨f,h⟩ := Cut.paths cert hd hc hr inputs
    constructor
    · intro t x live no
      by_contra absent
      obtain ⟨r,v,hv⟩ := h.next cert (x := x) ⟨le_rfl,live⟩ no.1
        (fun code _ => (absent ⟨_,_,_,code⟩).elim)
      exact no.2 r v hv
    · exact fun _ x _ le hf _ _ _ code => h.retire cert (x := x) ⟨le,hf⟩ code
  · intro runs hr E G he ha
    have inputs : Warp.Inputs ℓ d runs := warp_inputs hd hc hr he ha
    obtain ⟨f,h⟩ := Cut.paths cert hd hc hr inputs
    have labels := h.protocol
    have mat := Matrix.trace hd hc (h.check Cut.Labels.matrix)
    have P : Protocol.Context d f G := ⟨hn,labels,.full he,ha⟩
    have flow : Protocol.Flow f G := P.flow mat he
    have A : Allocator.Context d f G :=
      ⟨h.allocator Cut.allocation,h.scope he,hn,he,ha,labels,flow⟩
    have M : Matrix.Execution d f G :=
      ⟨hn,he,ha,mat,labels,flow,WarpPoints.publish (S := fun pc => Matrix.marker pc = some .sync)
        hd hc hr inputs he ha h.points.sites (mat.mark (m := .sync)) mat.warp_prior⟩
    have cog := he.coherent hr hnc
    obtain ⟨order,fed,valid,done⟩ := h.memory P M A hcanc cog
    exact ⟨h.thread cert A,order,cog,fed,valid,P.phases mat,done⟩
  · intro runs hr E G he D hang ex
    have inputs : Warp.Inputs ℓ d runs := warp_inputs_hang hd hc hr he hang
    obtain ⟨f,h⟩ := Cut.paths cert hd hc hr inputs
    exact h.points.responds hd hc hr he D hang f (h.allocator Cut.allocation) (h.scope he)
      h.protocol (Matrix.trace hd hc (h.check Cut.Labels.matrix)) inputs ex

#print axioms safe

end Lachesis.FA4
