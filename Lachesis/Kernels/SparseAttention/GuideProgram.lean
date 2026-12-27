import Kernels.SparseAttention.OutputCoverage
import Kernels.SparseAttention.GuideRows
import Kernels.SparseAttention.GuideProducers
import Kernels.SparseAttention.GuideStart
import Kernels.SparseAttention.GuidePath

/-! # Each warp follows a common sequence of meetings -/

namespace Lachesis.SparseAttention.History
open Front

variable {k : KLaunch} {d : KDecoded}

theorem scripts (H : History k d) (t : Thread k) : ∃ cs, H.Script t cs := by
  have body : ∃ cs, ∀ u : Thread k, u.1 = t.1 → wp u = wp t →
      H.Ready u (initialMeetings u) 0 cs (H.work u) := by
    by_cases hw : wp t < 4
    · refine ⟨H.rowCalls t.1 (wp t) t.1 (initialMeetings t) (tasks k H.runs t.1),?_⟩
      intro u hc hu
      have hm : initialMeetings u = initialMeetings t := by unfold initialMeetings; rw [hu]
      rw [work,Tree.dispatch,ite_eq_left (by omega),← hu,← hc,← hm]
      exact Ready.soft
    · exact H.other t (by omega)
  obtain ⟨cs,ok⟩ := body
  refine ⟨introCalls (wp t) ++ cs,?_⟩
  intro u hc hu
  rw [← hu]
  exact (ok u hc hu).prologue _

end Lachesis.SparseAttention.History
#print axioms Lachesis.SparseAttention.History.scripts
