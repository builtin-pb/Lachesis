import Kernels.DeepSeekRouter.Cluster.Suffix
import Kernels.DeepSeekRouter.Cluster.Sheet
import Kernels.DeepSeekRouter.Isolate

/-! # The path with unconstrained values

Past the first cluster arrival the tile loop may be arbitrarily long.
It can be crossed up to any requested finite prefix without requiring
a histogram, an offset, or a padding count to be correct. -/

namespace Lachesis.Router.Cluster
open Front Lachesis.Flow

variable {g : Gate} {S : Launches} {A B : Launched} {t : S.Thread}
    {allow : Record → Prop} {T : Track (S.prog.env t) (Follows (S := S) t.1 allow)}

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
theorem loose (H : History g S A B) (ht : t.1.val = 1)
    (ad : Meetings (S := S) t allow) (d : Contribution) (cap : Nat)
    (p : Segment T (d.arrived t A.ℓ) (d.arrived t A.ℓ) 782 2 0 (d.retained t A.ℓ) []) :
    ∃ s : Sheet, s.Good t A.ℓ allow ∧
      Segment T (d.arrived t A.ℓ) (tileAt t A.ℓ d) 1086 11 3
        ((851,rank t)::s.regs t A.ℓ d) (s.events t A.ℓ d) ∧
      LooseLoop t T A.ℓ d s cap := by
  obtain ⟨s,good,q⟩ := sheet H ht ad.toGates ad.scans d p
  refine ⟨s,good,q,?_⟩
  have keep : Keeps ((851,rank t)::s.regs t A.ℓ d) (s.regs t A.ℓ d) := by
    by_cases act : slot t < 8*rows A.ℓ <;>
      simp only [Sheet.regs,tileRegs,scanIn,totals,Contribution.retained,act,↓reduceIte] <;>
      repeat' first | refine ⟨rfl,?_⟩ | trivial
  have r := q.keep (s.regs t A.ℓ d) keep
  rcases isolated r.toWalk r.phase (text H ht)
      (saved t A.ℓ d (s.hist A.ℓ) (s.start t A.ℓ) s.total) cap with
    past | ⟨j,ys,beg,bound,walk,phase,all⟩
  · exact .inl past
  obtain ⟨z,hz,f⟩ := suffix H ht ad.toGates ad.election d s ⟨walk.resume,phase⟩
  exact .inr ⟨j,ys,z,beg,bound,walk.path,all,hz,f⟩

end Lachesis.Router.Cluster

#print axioms Lachesis.Router.Cluster.loose
