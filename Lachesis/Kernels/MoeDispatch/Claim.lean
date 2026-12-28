import Kernels.MoeDispatch.Results
import Kernels.MoeDispatch.Text
import Kernels.MoeDispatch.Real
import Kernels.MoeDispatch.Safe
import Kernels.MoeDispatch.Exist
import Kernels.MoeDispatch.Outcome

/-!
# One-sided MoE dispatch on eight B300s

The claim concerns the edited fence path. It orders what PTX's text leaves unordered in the
shipped one: counts, token rows, the phase word and returned rows. The edits also give up early starts
for prepare-dispatch and sanitize in every layer. host.md gives the cost on two GPUs.

Only calls whose busiest rank has more than 256 tokens are covered. The reader
of the dispatched rows is a stand-in for local experts. Combine itself is the
edited library kernel, including its writes to the final BF16 output.
-/
namespace Lachesis.Dispatch
open Front

/-- Safety and realizability for the Env.b300 launches of Contract.lean.
Results.lean specifies delivery, routing, each output row and the state for reuse. -/
theorem dispatch : LaunchesClaim texts Contract ∧ Results texts := by
  constructor
  · obtain ⟨ds,hd,exampleAdmits,host⟩ := real_is
    rw [texts_read] at hd
    cases hd
    refine ⟨programs,texts_read,?_,⟨_,exampleAdmits,host⟩,?_⟩
    · intro d mem
      simp only [programs,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨rfl,rfl⟩
    rintro S ha ⟨a,valid,eq⟩
    have hc : Hosted a S := ⟨valid,eq⟩
    have hs := safe hc ha
    exact ⟨hs,runs_of_safe hc ha hs⟩
  intro ds hd
  rw [texts_read] at hd
  cases hd
  intro a valid S eq ha runs run complete E G full ok
  exact (History.of (C:=a) ⟨valid,eq⟩ ha run.issued full ok).outcome full complete

theorem claim : LaunchesClaim texts Contract := dispatch.1
theorem results : Results texts := dispatch.2

end Lachesis.Dispatch
#print axioms Lachesis.Dispatch.claim
#print axioms Lachesis.Dispatch.results
