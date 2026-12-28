import Kernels.SpeculativeTree.FinePhaseBetween
import Kernels.SpeculativeTree.ChunkSlotWrites

/-! # The only in-phase overwrite is in the first warp

The load precedes the first shuffle. Its lane's store follows the
last shuffle. Determine both indices from the same scan plan. -/

namespace Lachesis.SpeculativeTree.Fine
open Front
open CoarseStage (crossing)

variable {S : Launches} {x : Batch} {t : S.Thread} {d : Trace}
  {r : Record} {i c : Nat}

private theorem before_scan_end (hc : crossing x t.2.1.val = some c)
    (h : (i,r) ∈ (d.plan x t).events)
    (hi : i < (reduced (coarsePlan d.coarse x t) x t c d.y d.detail.reduction
        d.detail.sum).count+57+warpSteps t) :
    let p := reduced (coarsePlan d.coarse x t) x t c d.y d.detail.reduction d.detail.sum
    (i,r) ∈ p.events ∨
    (∃ j, (j,r) ∈ d.detail.lane.events x t c 0 ∧ i = p.count+j) ∨
    (∃ j, (j,r) ∈ d.detail.warp.events x t c 0 ∧ i = p.count+57+j) := by
  have small {p : Plan} {k ok events} (a : (i,r) ∈ (p.add k ok events).events)
      (b : i < p.count) : (i,r) ∈ p.events := by
    rcases Plan.mem_add.mp a with m|⟨_,_,e⟩
    · exact m
    omega
  simp only [Trace.plan,Trace.beforeExit,hc,fallbackPlan,proposed,Detail.beforeMin,
    compared,scanned] at h
  split at h
  · iterate 7 replace h := small h (by simp only [Plan.add]; omega)
    simp only [Plan.mem_add,or_assoc] at h; exact h
  iterate 6 replace h := small h (by simp only [Plan.add]; omega)
  all_goals simp only [Plan.mem_add,or_assoc] at h; exact h

variable {n : Nat} {calls : Nat → Batch} {H : History S programs n calls}

theorem Follow.warpEvent (Q : Follow H t) (hc : crossing (calls (t.1.val/3)) t.2.1.val = some c)
    (hi : i ≤ Q.lane.cut) (tag : H.barIndex t i = 5)
    (h : (i,r) ∈ (Q.d.plan (calls (t.1.val/3)) t).events) :
    let d := Q.d
    let x := calls (t.1.val/3)
    let p := reduced (coarsePlan d.coarse x t) x t c d.y d.detail.reduction d.detail.sum
    p.count+56 < i ∧
    ((i,r) ∈ p.events ∨ ∃ j, (j,r) ∈ d.detail.warp.events x t c 0 ∧ i = p.count+57+j) := by
  intro d x p
  have lo : p.count+56 < i := by
    by_contra! l
    have := Q.bySlot hi l (Slot.fromScanned hc laneBar)
    simp [tag,countBars,hc] at this
  have top : i ≤ p.count+57+(warpSteps t-1) := by
    by_contra! l
    have r := Q.afterSlot hi l (Slot.fromScanned hc warpBar)
    obtain ⟨_,hw,hz⟩|⟨_,hw,hz⟩ := warps_cases t <;> simp [tag,countBars,hc,hw,hz] at r
  refine ⟨lo,?_⟩
  have bound : i < p.count+57+warpSteps t := by
    unfold warpSteps at top ⊢; split_ifs at * <;> omega
  rcases before_scan_end hc h bound with hr|⟨j,hr,hj⟩|hr
  · exact .inl hr
  · change i = p.count+j at hj
    rcases LaneScan.mem.mp hr with ⟨_,_,_,_⟩|⟨_,_⟩|⟨_,_,_,_⟩|⟨_,_⟩|⟨_,_⟩ <;> omega
  exact .inr hr

end Lachesis.SpeculativeTree.Fine
