import Kernels.MoeDispatch.Send.Exit
import Kernels.MoeDispatch.Combine.Pause
import Kernels.MoeDispatch.Combine.Aligned

/-! # Issued failure events

Intersect each thread's actual operations with its aligned path.
The local paths need just their check for interrupting instructions.
Dispatch and combine use the checks at their own meeting sites. -/

namespace Lachesis.Dispatch.History
open Front Exec
variable {S : Launches} {C : Calls} (H : History S C) {route : Combine.Router}

theorem no_fail (ready : H.Ready) (D : H.Sends) (R : Combine.Replay H route) :
    ¬H.X.Failed := by
  rintro ⟨e,t,q,k,ev⟩
  obtain ⟨i,j,rfl,_⟩ := H.own ev
  by_cases hd : t.1.val/8%6 = 1
  · exact D.no_fail hd ev
  by_cases hc : t.1.val/8%6 = 5
  · let p := R.path t hc
    obtain ⟨mem,h⟩ := (R.view t).observed (R.aligned ready hc) ev (p.front.join p.back)
    exact Bool.false_ne_true ((p.clean mem).symm.trans (StepOut.fails_iff.mpr h.mem))
  obtain ⟨P⟩ := H.of_issued t (fun _ => True)
  have align := ready.local_aligned P hd hc
  have observed : AllReduce.Record.Has (P.recd i) k .fail := P.own align ev
  have interrupt : interrupts (P.recd i) = true :=
    Bool.or_eq_true_iff.mpr (.inl (StepOut.fails_iff.mpr observed.mem))
  have stage : t.1.val/8%6 = 0 ∨ t.1.val/8%6 = 2 ∨ t.1.val/8%6 = 3 ∨ t.1.val/8%6 = 4 := by omega
  rcases stage with stage|stage|stage|stage
  · obtain ⟨p⟩ := Prepare.trace P stage
    obtain ⟨mem,h⟩ := P.observed align ev p.walk
    have failed := StepOut.fails_iff.mpr h.mem
    rw [(p.only mem interrupt).2] at failed
    contradiction
  · obtain ⟨p⟩ := Sanitize.trace P stage
    exact Bool.false_ne_true ((p.quiet_at (P.observed align ev p.walk).1).symm.trans interrupt)
  · obtain ⟨p⟩ := Expert.trace P stage
    exact Bool.false_ne_true ((p.quiet_at (P.observed align ev p.walk).1).symm.trans interrupt)
  · obtain ⟨p⟩ := Stage.trace P stage
    obtain ⟨mem,h⟩ := P.observed align ev p.walk
    have failed := StepOut.fails_iff.mpr h.mem
    rw [(p.only mem interrupt).2.2] at failed
    contradiction

end Lachesis.Dispatch.History
#print axioms Lachesis.Dispatch.History.no_fail
