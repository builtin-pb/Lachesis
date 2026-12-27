import Kernels.DeepSeekRouter.Cluster.Offsets
import Kernels.DeepSeekRouter.Cluster.Across

/-! # A row of the expert histogram and its reduction

A thread's `Sheet` contains the replies of both reductions. The event
list and scalar results are functions of those replies. The walk
applies both to an arbitrary continuation after a failed load and to
a continuation where all read records are determined. -/

namespace Lachesis.Router.Cluster
open Front Lachesis.Flow
open AllReduce (VectorRead)

variable {g : Gate} {S : Launches} {A B : Launched} {t : S.Thread}
    {allow : Record → Prop} {T : Track (S.prog.env t) (Follows (S := S) t.1 allow)}

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
theorem sheet (H : History g S A B) (ht : t.1.val = 1)
    (ad : Gates (S := S) t allow) (ha : ScanOffers (S := S) t allow)
    (d : Contribution)
    (p : Segment T (d.arrived t A.ℓ) (d.arrived t A.ℓ) 778 2 0 (d.retained t A.ℓ) []) :
    ∃ s : Sheet, s.Good t A.ℓ allow ∧
      Segment T (d.arrived t A.ℓ) (tileAt t A.ℓ d) 1070 11 3
        ((830,rank t)::s.regs t A.ℓ d) (s.events t A.ℓ d) := by
  obtain ⟨a,b,p⟩ := publish H ht ad d p
  obtain ⟨u,hu,q⟩ := fetch d H ht p.resume 8 le_rfl
  let h := histograms A.ℓ u
  have r := reduceRanks H ht d u q.resume
  obtain ⟨c,v⟩ := prepareScan H ht ad d h r.resume
  obtain ⟨w,hw,z⟩ := upsweep H ht ha d h v.resume
  let total := swept (rounded A.ℓ (partialSum h 8)) w 5
  have f := publishWarp H ht d h total z.resume
  obtain ⟨l,y,x,hy,hx,g⟩ := across H ht ad d h total f.resume
  have tail := skipOptional H ht g.resume
  have path := ((((((p.join q).join r).join v).join z).join f).join g).join tail
  rw [List.append_nil,List.append_nil] at path
  exact ⟨⟨a,b,u,c,w,l,y,x⟩,⟨hu,hw,hy,hx⟩,path⟩

end Lachesis.Router.Cluster
