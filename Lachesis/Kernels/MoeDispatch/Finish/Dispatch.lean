import Kernels.MoeDispatch.Finish.Answers

/-! # Dispatch cannot be the first unfinished launch group -/

namespace Lachesis.Dispatch.Stall.Round
open Front Exec Exchange Send

variable {S : Launches} {C : Calls} {σ : Stall S C} {n : Nat}

private theorem warp_first {u v : Nat} (warp : u/32 = v/32) :
    firstMeet v = firstMeet u := by unfold firstMeet; split_ifs <;> omega

theorem dispatch (ρ : σ.Round n) (D : σ.H.Sends) (E : D.Election) (K : Clock σ.H)
    (cov : Covered σ.H 0 D.Sent) (A : Exchange.Side σ.H 1) (phase : n%6 = 1) : False := by
  obtain ⟨d,⟨t,kt,b,i,k,x,ht,w,ev,cut,stage⟩,a⟩ := ρ.first_dispatch D phase
  have hu {u : S.Thread} (hk : u.1 = t.1) : u.1.val/8 = n := by rw [hk,ht]
  have ku {u : S.Thread} (hk : u.1 = t.1) : u.1.val/8%6 = 1 := by rw [hk,kt]
  have live {u : S.Thread} (hk : u.1 = t.1) (hn : C.rows (t.1.val/48) (t.1.val%8) ≠ 0) :
      C.rows (u.1.val/48) (u.1.val%8) ≠ 0 := by rw [hk]; exact hn
  let p := D.plan t kt
  have blocked := ρ.blocked t ht b w
  have record := (D.path t).agree i cut
  cases stage with
  | vote hn hw hm =>
    rw [(p.walk.path.record (p.offer_mem hn hw hm)).2.2] at record
    apply σ.meet_answer blocked (σ.vote_wait w.1 record ev).2
    intro u hk _ warp
    have hw' : u.2.2.val < 32 := by omega
    obtain ⟨seen,done⟩ := a.posted (hu hk) (hk:=ku hk) (.vote (live hk hn) hw' hm)
    let q := D.plan u (ku hk)
    have vote := (q.walk.path.record (q.offer_mem (live hk hn) hw' hm)).2.2
    exact done.ballot (((D.path u).agree _ seen).trans (congrArg some vote))
  | route hn =>
    rw [(p.gate_step hn).2] at record
    apply σ.meet_answer blocked ((σ.bar_wait w.1 record ev).resolve_left (by decide)).2
    intro u hk _ warp
    obtain ⟨seen,done⟩ := a.posted (hu hk) (hk:=ku hk) (.route (live hk hn))
    have recd := ((D.plan u (ku hk)).gate_step (live hk hn)).2
    rw [warp_first warp]
    exact done.barrier (((D.path u).agree _ seen).trans (congrArg some recd))
  | gate hn =>
    rw [(p.gate_step hn).2] at record
    apply σ.bar_answer blocked w.1 record ev
    intro u hk _
    obtain ⟨seen,done⟩ := a.posted (hu hk) (hk:=ku hk) (.gate (live hk hn))
    let q := D.plan u (ku hk)
    exact ⟨_,_,_,_,((D.path u).agree _ seen).trans (congrArg some (q.gate_step (live hk hn)).2),
      done,(q.first (live hk hn) seen.le).trans (p.first hn cut.le).symm⟩
  | copy hn =>
    rw [(p.sent_step hn).2] at record
    apply σ.meet_answer blocked ((σ.bar_wait w.1 record ev).resolve_left (by decide)).2
    intro u hk _ warp
    obtain ⟨seen,done⟩ := a.posted (hu hk) (hk:=ku hk) (.copy (live hk hn))
    have recd := ((D.plan u (ku hk)).sent_step (live hk hn)).2
    rw [warp_first warp]
    exact done.barrier (((D.path u).agree _ seen).trans (congrArg some recd))
  | sent hn =>
    rw [(p.sent_step hn).2] at record
    apply σ.bar_answer blocked w.1 record ev
    intro u hk _
    obtain ⟨seen,done⟩ := a.posted (hu hk) (hk:=ku hk) (.sent (live hk hn))
    let q := D.plan u (ku hk)
    exact ⟨_,_,_,_,((D.path u).agree _ seen).trans (congrArg some (q.sent_step (live hk hn)).2),
      done,(q.second (live hk hn) seen.le).trans (p.second hn cut.le).symm⟩
  | shuffle hw => exact a.shuffle_answer (hk:=kt) ht w hw ev
  | pass hw yes => exact a.pass_answer ht w hw yes ev
  | poll hw yes => exact a.poll_answer E K cov A ht w hw yes ev

end Lachesis.Dispatch.Stall.Round
#print axioms Lachesis.Dispatch.Stall.Round.dispatch
