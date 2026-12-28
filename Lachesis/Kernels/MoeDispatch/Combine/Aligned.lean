import Kernels.MoeDispatch.Combine.Value
import Kernels.MoeDispatch.Meet.Local

/-! # Alignment of every combine path -/

namespace Lachesis.Dispatch.Combine
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C} {route : Router}
    (R : Replay H route) {t : S.Thread}

theorem Replay.through (ready : H.Ready) : R.Through := by
  rcases ready with present|accept
  · exact R.through_all present
  exact R.through_accept (fun t => accept t _ _)

theorem Replay.agrees (ready : H.Ready) (hc : t.1.val/8%6 = 5) :
    (R.view t).Agrees := by
  apply R.agrees_by t hc
  intro l v e z hr ev expected shared
  obtain ⟨hn,late,_⟩ := (R.path t hc).shared_after hc hr shared
  have early : R.Through := R.through ready
  have all := early.arrived hc ev hn late late
  exact all.value early hc late expected shared ev

theorem Replay.aligned (ready : H.Ready) (hc : t.1.val/8%6 = 5) : (R.view t).Aligned := by
  apply (R.view t).aligned checks.guard _ (R.agrees ready hc)
  rcases ready with present|accept
  · have done : (R.view t).cut = (H.runs t).length := by
      apply Meet.local_full (sites:=sites) (cap:=fun _ => True) R.view present (fun _ => checks.guard)
        t.1.val (t.2.2.val/32) (fun _ _ _ h => h) _ _ _ t rfl rfl rfl trivial
      · intro u hu _
        exact (R.path u (by rw [hu,hc])).scheduled (by rw [hu,hc])
      · intro u hu _ _
        exact R.agrees (.inl present) (by rw [hu,hc])
    intro l x ins hr
    exact ((List.getElem?_eq_some_iff.mp hr).1.ne done).elim
  exact accept t _ _

include R in
theorem Replay.plans (ready : H.Ready) : Plans H :=
  fun {t} hc => ⟨_,R.view t,_,R.aligned ready hc,⟨R.path t hc⟩⟩

theorem Answers.aligned (ans : Answers H route) (ready : H.Ready)
    (hc : t.1.val/8%6 = 5) (P : H.Prefix t (permit (S:=S) route C t)) : P.Aligned := by
  classical
  let view := Function.update ans.replay.view t P
  have a := (ans.replay view).aligned ready hc
  change (view t).Aligned at a
  simpa only [view,Function.update_self] using a

end Lachesis.Dispatch.Combine
#print axioms Lachesis.Dispatch.Combine.Replay.plans
#print axioms Lachesis.Dispatch.Combine.Answers.aligned
