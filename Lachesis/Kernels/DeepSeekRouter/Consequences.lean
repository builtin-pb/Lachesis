import Kernels.DeepSeekRouter.Safety
import Kernels.DeepSeekRouter.Outputs.Prefix
import Kernels.DeepSeekRouter.Outputs.Routing

/-! # What the caller observes in an arbitrary admitted execution -/

namespace Lachesis.Router.History
open Front Cluster

variable {g : Gate} {S : Launches} {A B : Launched} (H : History g S A B)

theorem consequences (full : S.prog.Executes H.runs H.X) :
    Confined A.ℓ H.X g (capacity A.ℓ) ∧
    (S.prog.Complete H.runs → ∃ ids weight place back, Routing A.ℓ ids H.X g weight place back) := by
  obtain ⟨_,⟨E⟩⟩ := H.selection
  let D := observer (H.frame full)
  by_cases pub : D.Published
  · obtain ⟨V,w,del,C⟩ := D.assembled E pub
    refine ⟨(D.confined (C.seen D.supplied) E).enlarge V.fits,?_⟩
    intro complete
    exact ⟨V.expert,w,V.place,D.routing E V w C.ticket del full
      (C.complete D.supplied (H.left full complete))⟩
  refine ⟨D.confined_early E pub,?_⟩
  intro complete
  obtain ⟨t,⟨ht,_⟩,_⟩ := H.cluster_slot (by decide : 0 < 2048)
  exact (pub (D.published_of_exit ht (H.left full complete t ht))).elim

end Lachesis.Router.History

#print axioms Lachesis.Router.History.consequences
