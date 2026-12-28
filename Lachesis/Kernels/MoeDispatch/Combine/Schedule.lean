import Kernels.MoeDispatch.Combine.Coverage
import Kernels.MoeDispatch.Meet.Index

/-! # Warp one ballots before the CTA barrier -/

namespace Lachesis.Dispatch.Combine
open Front Lachesis.Flow

variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    {allow : Record → Prop} {P : H.Prefix t allow} {a : Routes}

def sites : Meet.Sites := fun _ warp m =>
  if warp = 1 ∧ m = 0 then Site.combineVote else Site.combineRows

def voteStep (t : S.Thread) := afterIndex (t.2.2.val%32) (checkStep (S:=S) t+5+1) + 2

namespace Plan

theorem voted (p : Plan P a) (hn : active (S:=S) t C) (warp : t.2.2.val/32 = 1) :
    voteStep (S:=S) t < endStep (S:=S) t C a ∧
    P.recd (voteStep (S:=S) t) =
      ballot (S:=S) t 0 Site.combineVote (ind (a.active (t.2.2.val%32))) p.data.vote :=
  (p.back.path.record (by simp [records,hn,compaction,warp,gather,voteAt,voteStep])).2

theorem scheduled (p : Plan P a) (hc : t.1.val/8%6 = 5) :
    Meet.Scheduled sites (fun _ => True) P := by
  apply Meet.complete (p.front.join p.back)
  intro m hm
  have hn : active (S:=S) t C := by
    by_contra bad
    rw [meetings,ite_eq_right bad] at hm
    omega
  rw [meetings,ite_eq_left hn] at hm
  by_cases last : m = rowMeet t.2.2.val
  · subst m
    obtain ⟨lt,rec⟩ := p.rows hn
    refine ⟨_,lt,Meet.barrier_slot rec ?_⟩
    by_cases hw : t.2.2.val/32 = 1 <;> simp [sites,rowMeet,hw]
  have warp : t.2.2.val/32 = 1 := by unfold rowMeet at *; split_ifs at * <;> omega
  rw [rowMeet,ite_eq_left warp] at hm last
  obtain rfl : m = 0 := by omega
  obtain ⟨lt,rec⟩ := p.voted hn warp
  refine ⟨_,lt,Meet.ballot_slot rec (by simp [sites,warp]) ?_⟩
  intro free
  rw [Meet.IsBar,(H.combine_text t hc).code (pc:=Site.combineVote) rfl] at free
  cases free

end Plan
end Lachesis.Dispatch.Combine
#print axioms Lachesis.Dispatch.Combine.Plan.scheduled
