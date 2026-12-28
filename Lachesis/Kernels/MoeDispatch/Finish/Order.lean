import Kernels.MoeDispatch.Send.Bar
import Kernels.MoeDispatch.Finish.Pause
import Kernels.MoeDispatch.Finish.Delivery

/-! # Earlier sites in a dispatch walk

The order on wait sites respects instruction and stage order. Only
the two stages of each CTA barrier share an instruction. -/

namespace Lachesis.Dispatch.Send.Plan
open Front Warp Finish

variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    {P : H.Prefix t (Router.PairSupplied (S:=S) t.1)} {j r n z u i k d m f h l : Nat}
    {p : Plan P j r n z u}

private theorem offer_lt (p : Plan P j r n z u) (hn : n ≠ 0) (hu : u < 32) (hm : m < 4) :
    p.offerAt m < p.gate := by
  obtain ⟨_,a,ha⟩ := p.walk.path.record (p.offer_mem hn hu hm)
  obtain ⟨b,hb⟩ := p.gate_step hn
  have left : MeetR (P.recd (p.offerAt m)) ((S.prog.env t).meet full m)
      ⟨voteSite m,voteArg (p.a.lane.expert u) m⟩ (p.a.lane.votes.atVote m).ins := by
    rw [ha]; exact ⟨0,0,rfl⟩
  have right : MeetR (P.recd p.gate) ((S.prog.env t).meet full (firstMeet u))
      ⟨Site.destinations,0⟩ p.a.destinations.ins := by rw [hb]; exact ⟨0,0,rfl⟩
  exact Meet.ordered p.walk a left b right (by simpa [firstMeet,hu] using hm)

private theorem sent_lt (p : Plan P j r n z u) (hn : n ≠ 0) : p.sent < p.triggerAt := by
  rw [triggerAt,Batch.triggerAt,ite_eq_right hn]
  exact Nat.lt_succ_self _

private theorem offer_le (p : Plan P j r n z u) (le : d ≤ f) : p.offerAt d ≤ p.offerAt f := by
  unfold offerAt voteStep
  split_ifs <;> omega

private theorem positions (p : Plan P j r n z u) :
    p.triggerAt < shuffleAt p.triggerAt n u ∧
    shuffleAt p.triggerAt n u < passAt p.triggerAt n u ∧
    passAt p.triggerAt n u < postAt p.triggerAt n u := by
  refine ⟨by unfold shuffleAt; split <;> omega,by unfold passAt; split <;> omega,?_⟩
  exact Nat.lt_trans (Nat.lt_succ_self _) (post_after _ _ _)

namespace Pause

theorem earlier (a : Pause p d i k) (b : Pause p f h l) (le : d ≤ f) :
    i < h ∨ i = h ∧ k ≤ l := by
  have mono := p.offer_le le
  have live : d < 8 → p.gate < p.sent ∧ p.sent < p.triggerAt := by
    intro small
    have hn : n ≠ 0 := by cases a <;> omega
    exact ⟨p.gate_lt hn,p.sent_lt hn⟩
  have votes : d < 4 → p.offerAt d < p.gate := by
    intro small
    cases a
    case vote hn hu hm => exact p.offer_lt hn hu hm
    all_goals omega
  obtain ⟨s,w,g⟩ := p.positions
  cases a <;> cases b <;> omega

theorem before_exit (a : Pause p d i k) : i+1 < p.endStep := by
  have end_ : p.triggerAt+3 < p.endStep := by
    by_cases hw : u < 32
    · have := p.after_shuffle hw
      have := p.positions.1
      omega
    rw [endStep,Data.endStep,Data.last,ite_eq_right hw]
    exact Nat.lt_succ_self _
  have copy (hn : n ≠ 0) := p.sent_lt hn
  have gate (hn : n ≠ 0) := (p.gate_lt hn).trans (copy hn)
  cases a with
  | vote hn hu hm =>
    have := (p.offer_lt hn hu hm).trans (gate hn)
    omega
  | route hn | gate hn => have := gate hn; omega
  | copy hn | sent hn => have := copy hn; omega
  | shuffle hu => have := p.after_shuffle hu; omega
  | poll hu yes => rw [p.after_poll hu yes]; omega
  | pass hu yes =>
    have := p.positions.2.2
    rw [endStep,Data.endStep,Data.last,ite_eq_left hu,ite_eq_left yes]
    change _ < acquireAt (postAt p.triggerAt n u) u+1+1
    unfold acquireAt
    split <;> omega

theorem positive (a : Pause p d i k) : 0 < k := by cases a <;> decide

end Pause
end Lachesis.Dispatch.Send.Plan
#print axioms Lachesis.Dispatch.Send.Plan.Pause.earlier
