import Kernels.MoeDispatch.Exchange.Record
import Kernels.MoeDispatch.Combine.Aligned
import Kernels.MoeDispatch.Combine.Pause

/-! # Stopped and exited threads -/

namespace Lachesis.Dispatch.Combine
open Front Lachesis.Flow

variable {S : Launches} {C : Calls} {H : History S C} {route : Router}
    {t : S.Thread} {allow : Record → Prop} {P : H.Prefix t allow} {a : Routes}

theorem Answers.exits (ans : Answers H route) (ready : H.Ready)
    (hc : t.1.val/8%6 = 5) : H.Exits t := by
  refine ⟨permit (S:=S) route C t, fun P => ⟨ans.aligned ready hc P,?_⟩⟩
  obtain ⟨p⟩ := plan P (input H (ans.valid _ (H.contract.bound t.1) _
    (Nat.mod_lt _ (by decide)) t.2.1.val)) hc
  exact p.finishes

theorem Replay.end_of_exit (R : Replay H route) (ready : H.Ready)
    (hc : t.1.val/8%6 = 5) {e : H.E} {q k} (ev : H.X.ev e = .own t q k .exit) :
    (R.view t).cut = endStep (S:=S) t C (forThread (S:=S) route t) := by
  obtain ⟨n,rfl,_⟩ := H.exit_pos ev
  have ha := R.aligned ready hc
  let p := R.path t hc
  exact p.last.antisymm ((History.Prefix.exit_lower ha ev (p.front.join p.back)).trans (ha.seen ev))

theorem Plan.ok_record (p : Plan P a) {i : Nat} (cut : i < P.cut) :
    (P.recd i).fails = false := by
  rcases ((p.front.join p.back).path.at_step (Nat.zero_le _) (cut.trans_le p.last)).2 with eq|mem
  · rw [eq]; rfl
  exact p.clean mem

end Lachesis.Dispatch.Combine
#print axioms Lachesis.Dispatch.Combine.Replay.end_of_exit
