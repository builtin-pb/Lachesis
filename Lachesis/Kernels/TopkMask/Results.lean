import Kernels.TopkMask.Claim
import Kernels.TopkMask.NoNaN
import Kernels.TopkMask.RadixSelection
import Kernels.TopkMask.RangeResults

/-! # FlashInfer top-k masking in every launch of the stream

Safety removes all failed lines before reasoning about the values.
The statement for non-NaN rows follows from the bit-level row statement. -/

namespace Lachesis.TopkMask
open Front

theorem results : Results := by
  have stores := stores_of_selection safe (by
    intro S H exec _ clean T whole κ prior
    let F := fun t => Classical.choice (T t).finish
    refine ⟨H.ready_of_groups T F κ ?_,Radix.Team.selection exec whole clean κ prior
      (H.plans clean T F κ prior)⟩
    intro g hg
    exact H.finished_group clean T F κ g hg prior fun t _ =>
      ⟨by intro _ _ _ _ h; exact exec.own_event h,whole t⟩)
  intro ds hd S hc ha runs hi E X he hx
  rw [decoded] at hd
  cases hd
  obtain ⟨h, done⟩ := stores S ha hc runs (hi.runs (safe S ha hc).parts.1 he hx) E X he hx
  refine ⟨h, fun hdone j g hg => ?_⟩
  obtain ⟨ready, row⟩ := done hdone j g hg
  exact ⟨ready, fun r hr => ⟨row r hr, Row.noNaN_of_row (row r hr)⟩⟩

end Lachesis.TopkMask
#print axioms Lachesis.TopkMask.results
