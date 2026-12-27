import Kernels.DeepSeekRouter.Survey
import Kernels.DeepSeekRouter.Cluster.Loose

namespace Lachesis.Router.Cluster
open Front Lachesis.Flow Meet

variable {g : Gate} {S : Launches} {A B : Launched} {H : History g S A B}
    {t u : S.Thread} {m i n : Nat} {P : Start H t}

theorem survey (P : Start H t) (ht : t.1.val = 1) : Nonempty (Survey P) := by
  obtain ⟨D⟩ := publisher P ht
  obtain ⟨s,good,h,l⟩ :=
    loose H ht (intake_meetings t) D.d (P.cut+1) D.path.resume
  exact ⟨D,s,good,h,l⟩

end Lachesis.Router.Cluster
