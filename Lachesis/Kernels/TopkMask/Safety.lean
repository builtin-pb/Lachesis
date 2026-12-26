import Kernels.TopkMask.Faults
import Kernels.TopkMask.Failures

/-! # Reduction of safety to conflicting accesses and progress

The trace bound, successful instructions, defined data and resource
operations, CTA lifetime and final resource checks apply separately
to each admitted execution. -/

namespace Lachesis.TopkMask
open Front Exec

variable {S : Launches}

theorem safe_of_histories
    (hc : Contract S [text.program]) (ha : S.Admits [text.program])
    (access : ∀ H : History S, S.prog.Executes H.runs H.X → ¬H.X.Race)
    (progress : ¬S.prog.Hangs) : S.prog.Safe := by
  refine ⟨⟨Rounds.budget, fun runs hi E X he hx => ?_⟩, progress⟩
  let H := History.of hc ha hi he hx
  have hw : ¬X.Wrong := by
    rintro (r | ⟨e,ho⟩ | u | i | c | f)
    · exact access H he r
    · exact H.no_leftover ho
    · exact H.no_phase u
    · exact H.valid i
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := c
      exact H.no_request h
    · exact H.no_failure he f
  exact ⟨H.length_le he, hw, fun _ bad => bad.elim hw fun b => b.elim H.lifetime H.no_leak⟩

end Lachesis.TopkMask
#print axioms Lachesis.TopkMask.safe_of_histories
