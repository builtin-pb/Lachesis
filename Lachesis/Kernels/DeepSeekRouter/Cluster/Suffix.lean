import Kernels.DeepSeekRouter.Cluster.SurveyData
import Kernels.DeepSeekRouter.Cluster.Counters
import Kernels.DeepSeekRouter.Cluster.Route

/-! # From the tile loop's rejoin to exit -/

namespace Lachesis.Router.Cluster
open Front Lachesis.Flow

variable {g : Gate} {S : Launches} {A B : Launched} {t : S.Thread}
    {allow : Record → Prop} {T : Track (S.prog.env t) (Follows (S := S) t.1 allow)}
    {i : Nat}

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
theorem suffix (H : History g S A B) (ht : t.1.val = 1)
    (ad : Gates (S := S) t allow)
    (ha : allow (Dispatch.ballot (S := S) t 11 1548 0 (offers 1548 0)))
    (d : Contribution) (s : Sheet)
    (p : Segment T i i 1532 11 3 (s.regs t A.ℓ d) []) :
    ∃ z : Suffix, z.Good t A.ℓ d allow ∧
      T.Walk i (endAt t A.ℓ d i) (S.prog.env t).code.length (counterMeet t + 3) []
        (z.events t A.ℓ d s i) := by
  have p := save H ht p
  obtain ⟨e,q⟩ := storeCounters H ht ha p.resume
  obtain ⟨a,b,r⟩ := beforeRoute H ht ad q.resume
  obtain ⟨u,w,hu,f⟩ := route H ht r.resume
  obtain ⟨c,first,y⟩ := exit H ht ad f.resume
  exact ⟨⟨e,a,b,u,w,c,first⟩,hu,(((p.join q).join r).join f).toWalk.join y⟩

end Lachesis.Router.Cluster
