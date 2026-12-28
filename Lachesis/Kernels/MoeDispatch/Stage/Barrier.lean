import Kernels.MoeDispatch.Bar.Rounds
import Kernels.MoeDispatch.Launch.Local
import Kernels.MoeDispatch.Launch.Records

/-! # Stage's single CTA arrival has ordinal zero -/

namespace Lachesis.Dispatch.Stage.Plan
open Front Exec
variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    {P : H.Prefix t (fun _ => True)} {i r x u m : Nat} {d : Bool}
    (p : Plan P r m x u d)
include p

theorem before (cut : i < P.cut) (hi : i < joinAt (entry t.1.val) x u m p.count) :
    ¬ H.barAt t i := by
  rintro ⟨pc,ordinal,z,hz⟩
  have eq := Option.some.inj ((P.agree _ cut).symm.trans hz)
  have bad : interrupts (P.recd i) = true := by rw [eq]; rfl
  rcases (p.walk.path.at_step (Nat.zero_le _) (cut.trans_le (P.upper p.walk))).2 with silent|act
  · rw [silent] at bad
    contradiction
  exact hi.ne (p.only act bad).2.1

theorem arrival (staged : d = false) (cut : joinAt (entry t.1.val) x u m p.count < P.cut) :
    H.barAt t (joinAt (entry t.1.val) x u m p.count) := by
  refine ⟨Site.stageBarrier,0,p.meeting,?_⟩
  rw [P.agree _ cut,p.join staged]
  rfl

end Lachesis.Dispatch.Stage.Plan
