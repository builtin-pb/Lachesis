import Kernels.DeepSeekRouter.Cluster.Histogram

/-! # The first cluster arrival, before values need justification

This path applies to every thread, with any answers to the packed loads.
The atomic reply is constrained only when the track is given an allowed
alternative at that step. -/

namespace Lachesis.Router.Cluster
open Front Flow

variable {g : Gate} {S : Launches} {A B : Launched} {t : S.Thread} {allow : Record → Prop}
    {T : Track (S.prog.env t) (Follows (S := S) t.1 allow)}

noncomputable def headEvents (t : S.Thread) (k : KLaunch) (u v : Told) (d : Contribution) : Events :=
  early t u ++ args t ++ cleared t v ++ d.actions t k

theorem head (H : History g S A B) (ht : t.1.val = 1) (ad : Entry (S := S) t allow)
    (start : T.state 0 = (S.prog.env t).start) :
    ∃ (u v : Told) (d : Contribution), u.ins 0 = some ⟨4,warp t⟩ ∧ d.preferred t A.ℓ allow ∧
      Segment T 0 (d.arrived t A.ℓ) 782 2 0 (d.retained t A.ℓ) (headEvents t A.ℓ u v d) := by
  obtain ⟨u,hu,p⟩ := prelude H ht ad start
  have q := p.join (readArgs H ht ad.toAcceptArgs p.resume)
  obtain ⟨v,r⟩ := single H ht ad q.resume
  obtain ⟨d,hd,z⟩ := histogram H ht r.resume
  exact ⟨u,v,d,hu,hd,(q.join r).join z⟩

end Lachesis.Router.Cluster

#print axioms Lachesis.Router.Cluster.head
