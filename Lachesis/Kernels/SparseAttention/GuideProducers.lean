import Kernels.SparseAttention.GuideGather
import Kernels.SparseAttention.GuideIssuer
import Kernels.SparseAttention.GuideNine
import Kernels.SparseAttention.GuideRotary
import Kernels.SparseAttention.Opening

/-! # A single meeting list for each warp outside the softmax group -/

namespace Lachesis.SparseAttention.History
open Front

variable {k : KLaunch} {d : KDecoded}

theorem other (H : History k d) (t : Thread k) (hw : 4 ≤ wp t) :
    ∃ cs, ∀ u : Thread k, u.1 = t.1 → wp u = wp t →
      H.Ready u (initialMeetings u) 0 cs (H.work u) := by
  by_cases gather : wp t < 8
  · refine ⟨.fixed 2152 (wp t) :: gatherCalls (tasks k H.runs t.1).length,?_⟩
    intro u hc hu
    rw [work,Tree.dispatch,ite_eq_right (by omega),ite_eq_left (by omega),← hu,← hc]
    exact Ready.gather (by omega)
  by_cases issuer : wp t = 8
  · refine ⟨[.fixed 2430 0],?_⟩
    intro u hc hu
    rw [work,Tree.dispatch,ite_eq_right (by omega),ite_eq_right (by omega),
      Tree.producers,ite_eq_right (by omega),ite_eq_left (by omega)]
    exact Ready.issuer
  refine ⟨[],?_⟩
  intro u hc hu
  rw [work,Tree.dispatch,ite_eq_right (by omega),ite_eq_right (by omega),
    Tree.producers,ite_eq_right (show wp u ≠ 8 by omega)]
  split
  · exact Ready.warpNine
  · exact Ready.rotary

end Lachesis.SparseAttention.History
#print axioms Lachesis.SparseAttention.History.other
