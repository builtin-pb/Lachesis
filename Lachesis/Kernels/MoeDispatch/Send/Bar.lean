import Kernels.MoeDispatch.Send.Schedule
import Kernels.MoeDispatch.Meet.Compare
import Kernels.MoeDispatch.Bar.Path

/-! # The two CTA barriers

Warp zero has four ballots before its first CTA barrier. The other
seven warps have none. The publication and copy barriers are at the
same two CTA ordinals for all 256 threads. -/

namespace Lachesis.Dispatch.Send.Plan
open Front Warp
variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    {P : H.Prefix t (Router.PairSupplied (S:=S) t.1)} {j r n z u i m : Nat}
    (p : Plan P j r n z u) (hn : n ≠ 0)
include hn

theorem gate_step :
    p.gate < p.endStep ∧ P.recd p.gate = barrier (S:=S) t (firstMeet u) Site.destinations p.a.destinations :=
  (p.walk.path.record (p.gate_mem hn)).2

theorem sent_step :
    p.sent < p.endStep ∧ P.recd p.sent = barrier (S:=S) t (firstMeet u+1) Site.copied p.a.copied :=
  (p.walk.path.record (p.sent_mem hn)).2

theorem gate_lt : p.gate < p.sent := by
  obtain ⟨a,ha⟩ := p.gate_step hn
  obtain ⟨b,hb⟩ := p.sent_step hn
  have left : MeetR (P.recd p.gate) ((S.prog.env t).meet full (firstMeet u))
      ⟨Site.destinations,0⟩ p.a.destinations.ins := by rw [ha]; exact ⟨0,0,rfl⟩
  have right : MeetR (P.recd p.sent) ((S.prog.env t).meet full (firstMeet u+1))
      ⟨Site.copied,0⟩ p.a.copied.ins := by rw [hb]; exact ⟨0,0,rfl⟩
  exact Meet.ordered p.walk a left b right (by omega)

theorem only (hi : i < p.sent) (seen : i < P.cut) (atB : H.barAt t i) : i = p.gate := by
  obtain ⟨pc,m,v,hr⟩ := atB
  have step := Option.some.inj ((P.agree _ seen).symm.trans hr)
  have me : MeetR (P.recd i) ((S.prog.env t).meet full m) ⟨pc,0⟩ v.ins := by
    rw [step]; exact ⟨0,0,rfl⟩
  obtain ⟨b,hb⟩ := p.sent_step hn
  have right : MeetR (P.recd p.sent) ((S.prog.env t).meet full (firstMeet u+1))
      ⟨Site.copied,0⟩ p.a.copied.ins := by rw [hb]; exact ⟨0,0,rfl⟩
  have bound := Meet.earlier p.walk (hi.trans b) me b right hi
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ bound) with lt|rfl
  · have small : u < 32 := by unfold firstMeet at lt; split at lt <;> omega
    obtain ⟨_,h,eq⟩ := p.walk.path.record (p.offer_mem hn small
      (by simpa [firstMeet,small] using lt : m < 4))
    have off : MeetR (P.recd (p.offerAt m)) ((S.prog.env t).meet full m)
        ⟨voteSite m,voteArg (p.a.lane.expert u) m⟩ (p.a.lane.votes.atVote m).ins := by
      rw [eq]; exact ⟨0,0,rfl⟩
    have bad := step.symm.trans ((congrArg P.recd (Meet.equal p.walk (hi.trans b) me h off)).trans eq)
    have len : 4 = (2 : Nat) := congrArg (fun r : Record => r.own.length) bad
    cases len
  · obtain ⟨a,ha⟩ := p.gate_step hn
    have off : MeetR (P.recd p.gate) ((S.prog.env t).meet full (firstMeet u))
        ⟨Site.destinations,0⟩ p.a.destinations.ins := by rw [ha]; exact ⟨0,0,rfl⟩
    exact Meet.equal p.walk (hi.trans b) me a off

theorem first (le : p.gate ≤ P.cut) : H.barIndex t p.gate = 0 := by
  by_contra! h
  obtain ⟨i,lt,yes,-⟩ := H.barIndex_before t (Nat.pos_of_ne_zero h)
  exact lt.ne (p.only hn (lt.trans (p.gate_lt hn)) (lt.trans_le le) yes)

theorem second (le : p.sent ≤ P.cut) : H.barIndex t p.sent = 1 := by
  have lt := p.gate_lt hn
  have yes : H.barAt t p.gate := ⟨_,_,_,by rw [P.agree _ (lt.trans_le le),(p.gate_step hn).2]; rfl⟩
  have lo := H.barIndex_lt t yes lt
  have eq := p.first hn (lt.le.trans le)
  by_contra ne
  obtain ⟨i,hi,atI,r⟩ := H.barIndex_before t (show 1 < H.barIndex t p.sent by omega)
  rw [p.only hn hi (hi.trans_le le) atI] at r
  omega

theorem after_sent (hi : p.sent < i) (seen : i < P.cut) : 2 ≤ H.barIndex t i := by
  have yes : H.barAt t p.sent := ⟨_,_,_,by rw [P.agree _ (hi.trans seen),(p.sent_step hn).2]; rfl⟩
  have lo := H.barIndex_lt t yes hi
  rw [p.second hn (hi.trans seen).le] at lo
  exact lo

end Lachesis.Dispatch.Send.Plan
#print axioms Lachesis.Dispatch.Send.Plan.after_sent
