import Kernels.SpeculativeTree.FinePhaseSites
import Kernels.SpeculativeTree.FinePhaseSlot

/-! # Lifting a scheduled response from a prefix to the whole plan -/

namespace Lachesis.SpeculativeTree.Fine
open Front
open CoarseStage (crossing)

variable {S : Launches} {t : S.Thread} {p q : Plan} {x : Batch} {d : Trace}
  {m i pc c : Nat} {f : Option (Nat → Nat)}

def Covered (x : Batch) (t : S.Thread) (p : Plan) (m : Nat) :=
  let b := t.2.1.val
  let w := t.2.2.val/32
  ∃ i, Slot (S:=S) t p i m (meetingPC x b w m) (sends x b w m)

theorem Slot.fromCoarse (h : Slot (S:=S) t (coarsePlan d.coarse x t) i m pc f) :
    Slot (S:=S) t (d.plan x t) i m pc f := by
  apply Slot.earlier
  unfold Trace.beforeExit
  dsimp only
  cases crossing x t.2.1.val
  · exact h.earlier
  · simp only [fallbackPlan,proposed,Detail.beforeMin,compared,scanned,reduced]
    split <;> repeat' apply Slot.earlier
    all_goals exact h

theorem Slot.fromMin (hc : crossing x t.2.1.val = some c)
    (h : Slot (S:=S) t
      (proposed (d.detail.beforeMin (coarsePlan d.coarse x t) x t c d.y) x t c d.detail.proposals)
      i m pc f) : Slot (S:=S) t (d.plan x t) i m pc f := by
  apply Slot.earlier
  simp only [Trace.beforeExit,hc,fallbackPlan]
  split
  · exact h.earlier.earlier
  · exact h.earlier

theorem Covered.afterCoarse (hc : crossing x t.2.1.val = some c)
    (h : Covered x t (reduced (coarsePlan d.coarse x t) x t c d.y d.detail.reduction
      d.detail.sum) m) : Covered x t (d.plan x t) m := by
  obtain ⟨i,s⟩ := h
  refine ⟨i,Slot.fromMin hc ?_⟩
  exact s.earlier.earlier.earlier.earlier.earlier.earlier

theorem Covered.afterReduction (hc : crossing x t.2.1.val = some c)
    (h : Covered x t (scanned (reduced (coarsePlan d.coarse x t) x t c d.y d.detail.reduction
      d.detail.sum) x t c d.detail.lane d.detail.warp) m) : Covered x t (d.plan x t) m := by
  obtain ⟨i,s⟩ := h
  refine ⟨i,Slot.fromMin hc ?_⟩
  exact s.earlier.earlier.earlier

theorem Covered.atFallback (hc : crossing x t.2.1.val = some c)
    (h : Covered x t
      (fallbackPlan (proposed (d.detail.beforeMin (coarsePlan d.coarse x t) x t c d.y)
        x t c d.detail.proposals) x t c d.detail.candidate d.detail.max) m) :
    Covered x t (d.plan x t) m := by
  obtain ⟨i,s⟩ := h
  refine ⟨i,Slot.earlier ?_⟩
  simp only [Trace.beforeExit,hc]
  exact s

end Lachesis.SpeculativeTree.Fine
