import Kernels.MoeDispatch.Combine.Coverage
import Kernels.MoeDispatch.Meet.Index

/-! # The first warp takes the ballot between the two CTA barriers -/

namespace Lachesis.Dispatch.Combine
open Front Lachesis.Flow

variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    {allow : Record → Prop} {P : H.Prefix t allow} {a : Routes}

def sites : Meet.Sites := fun _ warp m =>
  if m = 0 then Site.combineBar
  else if warp = 0 ∧ m = 1 then Site.combineVote
  else Site.combineRows

def voteStep (t : S.Thread) := afterIndex t.2.2.val (barStep (S:=S) t+5+1) + 2

namespace Plan

theorem first (p : Plan P a) :
    barStep (S:=S) t < endStep (S:=S) t C a ∧
    P.recd (barStep (S:=S) t) = barrier (S:=S) t 0 Site.combineBar p.data.initial :=
  (p.back.path.record (by unfold records; split <;> simp)).2

theorem second (p : Plan P a) (hn : active (S:=S) t C) :
    rowsStep (S:=S) t a < endStep (S:=S) t C a ∧
    P.recd (rowsStep (S:=S) t a) = barrier (S:=S) t (rowMeet t.2.2.val) Site.combineRows p.data.rows :=
  (p.back.path.record (by simp [records,hn,compaction,rowsStep])).2

theorem voted (p : Plan P a) (hn : active (S:=S) t C) (warp : t.2.2.val < 32) :
    voteStep (S:=S) t < endStep (S:=S) t C a ∧
    P.recd (voteStep (S:=S) t) =
      ballot (S:=S) t 1 Site.combineVote (ind (a.active t.2.2.val)) p.data.vote :=
  (p.back.path.record (by simp [records,hn,compaction,warp,firstWarp,voteAt,voteStep])).2

theorem scheduled (p : Plan P a) (hc : t.1.val/8%6 = 5) :
    Meet.Scheduled sites (fun _ => True) P := by
  apply Meet.complete (p.front.join p.back)
  intro m hm
  by_cases zero : m = 0
  · subst m
    exact ⟨_,p.first.1,Meet.barrier_slot p.first.2 rfl⟩
  have hn : active (S:=S) t C := by
    by_contra bad
    rw [meetings,ite_eq_right bad] at hm
    omega
  rw [meetings,ite_eq_left hn] at hm
  by_cases last : m = rowMeet t.2.2.val
  · subst m
    obtain ⟨lt,rec⟩ := p.second hn
    refine ⟨_,lt,Meet.barrier_slot rec ?_⟩
    unfold rowMeet sites
    split <;> simp; omega
  have warp : t.2.2.val < 32 := by unfold rowMeet at *; split_ifs at * <;> omega
  rw [rowMeet,ite_eq_left warp] at hm last
  obtain rfl : m = 1 := by omega
  obtain ⟨lt,rec⟩ := p.voted hn warp
  refine ⟨_,lt,Meet.ballot_slot rec (by simp [sites,Nat.div_eq_of_lt warp]) ?_⟩
  intro free
  rw [Meet.IsBar,(H.combine_text t hc).code (pc:=Site.combineVote) rfl] at free
  cases free

end Plan
end Lachesis.Dispatch.Combine
#print axioms Lachesis.Dispatch.Combine.Plan.scheduled
