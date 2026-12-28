import Kernels.SpeculativeTree.FinePhaseTrace
import Kernels.SpeculativeTree.FineProposals

/-! # Two required events before specific barriers in the plan -/

namespace Lachesis.SpeculativeTree.Fine
open Front Flow
open CoarseStage (crossing)
open FinalShared (dynName)
variable {S : Launches} {x : Batch} {t : S.Thread} {d : Trace} {c j : Nat} {r : Record}

theorem Trace.coarse_mem (d : Trace) (h : (j,r) ∈ d.coarse.events x t) :
    (j,r) ∈ (d.plan x t).events := by
  apply Plan.mem_add.mpr
  left
  unfold beforeExit
  dsimp only
  cases crossing x t.2.1.val
  · exact Plan.mem_add.mpr (.inl h)
  · simp only [fallbackPlan,proposed,Detail.beforeMin,reduced,scanned,compared]
    split <;> repeat' (apply Plan.mem_add.mpr; left)
    all_goals exact h

theorem Trace.proposal_mem (d : Trace) (hc : crossing x t.2.1.val = some c)
    (h : (j,r) ∈ d.detail.proposals.events x t c 0) :
    ((d.detail.beforeMin (coarsePlan d.coarse x t) x t c d.y).count+j,r) ∈
      (d.plan x t).events := by
  apply Plan.mem_add.mpr
  left
  unfold beforeExit
  dsimp only
  rw [hc]
  simp only [fallbackPlan,proposed]
  split
  · exact Plan.mem_add.mpr (.inl (Plan.mem_add.mpr (.inl
      (Plan.mem_add.mpr (.inr ⟨j,h,rfl⟩)))))
  · exact Plan.mem_add.mpr (.inl (Plan.mem_add.mpr (.inr ⟨j,h,rfl⟩)))

theorem Trace.reset_mem (d : Trace) (x : Batch) (ht : t.2.2.val = 0) :
    let b := t.2.1.val
    let v := CoarseStage.best x b (CoarseStage.limit x b)
    (d.coarse.second-4,writeVec (AllReduce.sharedVec t.1.val b dynName 2048 4 2)
      .weak 4 [x.vocab,v]) ∈ (d.plan x t).events := by
  intro b v
  apply Trace.coarse_mem
  unfold CoarseStage.Trace.events
  dsimp only
  rw [ite_eq_left ht]
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self))

theorem Trace.proposes (d : Trace) (hc : crossing x t.2.1.val = some c) (ht : t.2.2.val < 1024)
    {l : Nat} (hl : l < 4) (h : changeAt x t.2.1.val c (Chunk.base c t.2.2.val+l)) :
    let pre := (d.detail.beforeMin (coarsePlan d.coarse x t) x t c d.y).count
    ∃ i < pre + minSteps x t c - 1,
      (i,takeMin t (Chunk.base c t.2.2.val+l) (d.detail.proposals.old l)) ∈ (d.plan x t).events := by
  intro pre
  obtain ⟨k,hk⟩ := d.detail.proposals.sent x t c 0 l hl h
  refine ⟨pre+k,?_,d.proposal_mem hc hk⟩
  rcases Proposals.cases hc ht hk with ⟨_,eq⟩|⟨_,hlt,_⟩
  · cases eq
  · omega

end Lachesis.SpeculativeTree.Fine
