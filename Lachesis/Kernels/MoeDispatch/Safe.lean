import Kernels.MoeDispatch.Progress
import Kernels.MoeDispatch.Payload.Safe
import Kernels.MoeDispatch.Boundary.Fed
import Kernels.MoeDispatch.Private.Fail
import Kernels.MoeDispatch.Private.Valid
import Kernels.MoeDispatch.Private.Lifetime
import Kernels.MoeDispatch.Length.All

/-! # Safety at every issued prefix, and progress

Complete visibility of the issued events gives the aligned paths.
The separate progress argument uses the restriction to the events
already performed at a putative stall. -/

namespace Lachesis.Dispatch
open Front Exec
variable {S : Launches} {C : Calls}

theorem History.sound_run (H : History S C) (full : S.prog.Executes H.runs H.X) :
    (∀ t, (H.runs t).length ≤ 2^34) ∧ ¬H.X.Faulty := by
  have R : H.Ready := .inl (History.present full)
  obtain ⟨D⟩ := R.sends
  let A := (D.answers R).replay
  obtain ⟨F,P⟩ := D.protocol R A
  have fed := H.fed R D A
  obtain ⟨inv,leak,wait⟩ := H.valid fed
  refine ⟨H.bounded full D A,?_⟩
  rintro ((bad|⟨_,obj,w,l,rf,left⟩|bad|bad|bad|bad)|bad|bad)
  · exact P.race_free bad
  · obtain ⟨_,eq⟩ := fed.source H.ok obj rf
    rw [eq] at left
    cases left.1
  · exact wait bad
  · exact inv bad
  · exact H.no_retry bad
  · exact H.no_fail R D A bad
  · exact H.no_outside bad
  · exact leak bad

theorem safe (hc : Hosted C S) (ha : S.Admits programs) : S.prog.Safe := by
  refine ⟨⟨2^34,?_⟩,progress hc ha⟩
  intro runs issued E G full ok
  obtain ⟨bound,clear⟩ := (History.of hc ha issued full ok).sound_run full
  exact ⟨bound,fun bad => clear (.inl bad),fun _ => clear⟩

end Lachesis.Dispatch
#print axioms Lachesis.Dispatch.safe
