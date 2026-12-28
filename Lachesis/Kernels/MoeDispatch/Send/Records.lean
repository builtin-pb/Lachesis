import Kernels.MoeDispatch.Send.Plan

/-! # Finding the records of one block

Positions count instructions, separately for every lane. All four
ballots occur before the first CTA barrier. Only the first eight
lanes also have a publication path. -/

namespace Lachesis.Dispatch.Send.Plan
open Front

variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    {P : H.Prefix t (Router.PairSupplied (S:=S) t.1)} {j r n z u : Nat}
    (p : Plan P j r n z u)

def gate := p.a.gate (rowAt t.1.val n) u (C.slots j)
def sent := p.a.sent (rowAt t.1.val n) u (C.slots j)

theorem row_mem (hn : n ≠ 0) :
    p.a.lane.records (S := S) t C (rowAt t.1.val n) j r z u ⊆ p.records := by
  rw [records,Batch.records,ite_eq_right hn]
  intro y hy
  simp only [List.mem_append]
  exact .inl (.inr (.inl (.inl (.inl (.inl (.inl hy))))))

theorem votes_mem (hn : n ≠ 0) (hu : u < 32) :
    ballots (S := S) t (p.a.lane.voteAt (rowAt t.1.val n) u) (p.a.lane.expert u) p.a.lane.votes ⊆
      p.records := by
  apply List.Subset.trans _ (p.row_mem hn)
  rw [Lane.records,ite_eq_left hu]
  exact fun _ h => List.mem_append_left _ (List.mem_append_right _ h)

theorem publish_mem (hn : n ≠ 0) (hu : u < 8) :
    p.a.lane.publishAt (S := S) t C (rowAt t.1.val n) j r z u ⊆ p.records := by
  apply List.Subset.trans _ (p.row_mem hn)
  rw [Lane.records,ite_eq_left (show u < 32 by omega),ite_eq_left hu]
  exact fun _ h => List.mem_append_right _ h

theorem gate_mem (hn : n ≠ 0) :
    (p.gate,barrier (S := S) t (firstMeet u) Site.destinations p.a.destinations) ∈ p.records := by
  rw [records,Batch.records,ite_eq_right hn]
  simp only [List.mem_append]
  exact .inl (.inr (.inl (.inl (.inr (.head _)))))

theorem sent_mem (hn : n ≠ 0) :
    (p.sent,barrier (S := S) t (firstMeet u+1) Site.copied p.a.copied) ∈ p.records := by
  rw [records,Batch.records,ite_eq_right hn]
  simp only [List.mem_append]
  exact .inl (.inr (.inr (.head _)))

theorem preload_mem (hn : n ≠ 0) :
    preload (S:=S) t.1 C (p.a.sourceAt (rowAt t.1.val n) u (C.slots j)) j r z u p.a.inputs ⊆
      p.records := by
  rw [records,Batch.records,ite_eq_right hn]
  intro y hy
  simp only [List.mem_append]
  exact .inl (.inr (.inl (.inl (.inl (.inr hy)))))

theorem fan_mem (hn : n ≠ 0) :
    fan (S:=S) t p.gate u p.a.inputs p.a.ptr ⊆ p.records := by
  rw [records,Batch.records,ite_eq_right hn]
  intro y hy
  simp only [List.mem_append]
  exact .inl (.inr (.inl (.inr hy)))

theorem post_mem :
    p.last.records (S := S) t C p.triggerAt j r n u (beforeDone n u) ⊆ p.records :=
  fun _ h => List.mem_append_right _ h

end Lachesis.Dispatch.Send.Plan
