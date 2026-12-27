import Kernels.MoeDispatch.Combine.Stop

/-! # Earliest unfinished combine stage
An unanswered stage would have every participant's arrival already
present. Its wait therefore answers on the done events. -/

namespace Lachesis.Dispatch.Stall.Round
open Front Exec Combine

variable {S : Launches} {C : Calls} {σ : Stall S C} {route : Router}
    {n : Nat} (ρ : σ.Round n)

include ρ in
private theorem earliest (R : Combine.Replay σ.H route) (hc : n%6 = 5) (front : AfterPoll σ n) :
    ∃ m, Halt (σ:=σ) R n m ∧ ∀ (u : S.Thread), u.1.val/8 = n →
      ∀ {j l}, Combine.Stage (S:=S) u C (forThread (S:=S) route u) m j l →
        j < (R.view u).cut ∧ σ.H.Posted u j (l-1) := by
  classical
  have halts : ∃ m, Halt (σ:=σ) R n m := by
    obtain ⟨t,ht,b,wait⟩ := ρ.pending
    obtain ⟨m,i,k,x,ev,hi,st⟩ := combine_stop R hc front ht wait
    exact ⟨m,t,b,i,k,x,ht,wait,ev,hi,st⟩
  refine ⟨_,Nat.find_spec halts,?_⟩
  intro u hu j l stage
  have ku : u.1.val/8%6 = 5 := by rw [hu,hc]
  rcases ρ.peers u hu with done|⟨b,wait⟩
  · obtain ⟨q,k,e,he⟩ := done
    have end_ := R.end_of_exit (.inr (fun _ _ P => σ.accepts P)) ku he
    exact ⟨by rw [end_]; exact stage.inside (R.path u ku),
      fun {_ _} h => (σ.H.exit_last he).1 h⟩
  obtain ⟨m,i,k,x,ev,hi,st⟩ := combine_stop R hc front hu wait
  have le := Nat.find_min' halts (show Halt (σ:=σ) R n m from ⟨u,b,i,k,x,hu,wait,ev,hi,st⟩)
  have lt := stage.before st le
  exact ⟨by omega,σ.before wait.1 ev lt⟩

include ρ in
theorem combine (hc : n%6 = 5) (ans : Answers σ.H route) (front : AfterPoll σ n) : False := by
  let R := ans.replay
  obtain ⟨m,⟨t,b,i,k,x,ht,wait,ev,hi,st⟩,post⟩ := ρ.earliest R hc front
  have kt : t.1.val/8%6 = 5 := by rw [ht,hc]
  have hu {u : S.Thread} (hk : u.1 = t.1) : u.1.val/8 = n := by rw [hk,ht]
  have ku {u : S.Thread} (hk : u.1 = t.1) : u.1.val/8%6 = 5 := by rw [hk,kt]
  have live {u : S.Thread} (hk : u.1 = t.1) (hn : active (S:=S) t C) : active (S:=S) u C := by
    unfold active; rw [hk]; exact hn
  have blocked := ρ.blocked t ht b wait
  let p := R.path t kt
  have record := (R.view t).agree i hi
  cases st with
  | start =>
    rw [p.first.2] at record
    have meet := ((σ.bar_wait wait.1 record ev).resolve_left (by decide)).2
    apply σ.meet_answer blocked meet
    intro u hk _ _
    obtain ⟨cut,posted⟩ := post u (hu hk) .start
    exact posted.barrier (((R.view u).agree _ cut).trans (congrArg some (R.path u (ku hk)).first.2))
  | initial =>
    rw [p.first.2] at record
    apply σ.bar_answer blocked wait.1 record ev
    intro u hk _
    obtain ⟨cut,posted⟩ := post u (hu hk) .initial
    let q := R.path u (ku hk)
    exact ⟨_,_,_,_,((R.view u).agree _ cut).trans (congrArg some q.first.2),posted,
      (q.initial_zero cut).trans (p.initial_zero hi).symm⟩
  | vote hn hw =>
    rw [(p.voted hn hw).2] at record
    apply σ.meet_answer blocked (σ.vote_wait wait.1 record ev).2
    intro u hk _ warp
    have hw' : u.2.2.val < 32 := by omega
    obtain ⟨cut,posted⟩ := post u (hu hk) (.vote (live hk hn) hw')
    have vote := ((R.path u (ku hk)).voted (live hk hn) hw').2
    exact posted.ballot (((R.view u).agree _ cut).trans (congrArg some vote))
  | compact hn =>
    rw [(p.second hn).2] at record
    have meet := ((σ.bar_wait wait.1 record ev).resolve_left (by decide)).2
    apply σ.meet_answer blocked meet
    intro u hk _ warp
    obtain ⟨cut,posted⟩ := post u (hu hk) (.compact (live hk hn))
    have row := ((R.path u (ku hk)).second (live hk hn)).2
    rw [show rowMeet t.2.2.val = rowMeet u.2.2.val by unfold rowMeet; split_ifs <;> omega]
    exact posted.barrier (((R.view u).agree _ cut).trans (congrArg some row))
  | rows hn =>
    rw [(p.second hn).2] at record
    apply σ.bar_answer blocked wait.1 record ev
    intro u hk _
    obtain ⟨cut,posted⟩ := post u (hu hk) (.rows (live hk hn))
    let q := R.path u (ku hk)
    exact ⟨_,_,_,_,((R.view u).agree _ cut).trans (congrArg some (q.second (live hk hn)).2),posted,
      (q.row_ordinal (live hk hn) cut).trans (p.row_ordinal hn hi).symm⟩

end Lachesis.Dispatch.Stall.Round
#print axioms Lachesis.Dispatch.Stall.Round.combine
