import Kernels.SpeculativeTree.FinePhaseBetween
import Kernels.SpeculativeTree.FinePhaseCoarseInput
import Kernels.SpeculativeTree.FinePhaseFrontInput
import Kernels.SpeculativeTree.FinePhaseGatherInput
import Kernels.SpeculativeTree.FinePhaseScanInput
import Kernels.SpeculativeTree.FinePhaseExitInput

/-! # Complete input classification of the per-thread action plan -/

namespace Lachesis.SpeculativeTree.Fine.Follow
open Front
open CoarseStage (crossing)
variable {S : Launches} {n : Nat} {calls : Nat → Batch}
  {H : History S programs n calls} {t : S.Thread} {c : Nat}
  (Q : Follow H t) (ht : t.1.val%3 = 2)

set_option maxHeartbeats 750000
include ht

theorem selected (hc : crossing (calls (t.1.val/3)) t.2.1.val = some c) :
    let x := calls (t.1.val/3)
    let d := Q.d
    Indexed x t d.y Q.lane.cut (H.barIndex t)
      (reduced (coarsePlan d.coarse x t) x t c d.y d.detail.reduction d.detail.sum) := by
  dsimp only
  unfold reduced
  dsimp only
  apply Indexed.add _ (sumInput hc)
  · intro i l u h
    apply Q.between h (Slot.fromReduced hc totalBar) (Slot.fromScanned hc laneBar)
    · simp only [Plan.add,reduced,totalSteps] at l u ⊢
      split_ifs at * <;> omega
    · simp [countBars,hc]
  apply Indexed.add _ (totalInput hc)
  · intro i l u h
    apply Q.between h (Slot.fromReduced hc subtotalBar) (Slot.fromReduced hc totalBar)
    · simp only [Plan.add,frontSteps,totalSteps] at l u ⊢
      split_ifs at * <;> omega
    · simp [countBars,hc]
  refine Indexed.add (Q.coarseInput ht) (frontInput H ht hc _) ?_
  intro i l u h
  apply Q.between h (Slot.fromCoarse (publishSlot _)) (Slot.fromReduced hc subtotalBar)
  · simp only [coarsePlan,frontSteps] at l u ⊢
    omega
  · simp [countBars,hc]

theorem prefixInputs (hc : crossing (calls (t.1.val/3)) t.2.1.val = some c) :
    let x := calls (t.1.val/3)
    let d := Q.d
    Indexed x t d.y Q.lane.cut (H.barIndex t)
      (d.detail.beforeMin (coarsePlan d.coarse x t) x t c d.y) := by
  dsimp only
  unfold Detail.beforeMin compared scanned
  dsimp only
  apply Indexed.add _ (edgeInput hc)
  · intro i l u h
    apply Q.between h (Slot.fromMin hc flagBar.earlier) (Slot.fromMin hc edgeBar.earlier)
    · simp only [Plan.add,scanned,edgeSteps] at l u ⊢
      split_ifs at * <;> omega
    · obtain ⟨_,hw,hz⟩|⟨_,hw,hz⟩ := warps_cases t <;> simp [countBars,hc,hw,hz]
  refine Indexed.silent ?_ (fun {_ _} h {_} => flagQuiet h)
  apply Indexed.add _ (carryInput hc)
  · intro i l u h
    apply Q.between h (Slot.fromScanned hc warpBar) (Slot.fromMin hc flagBar.earlier)
    · simp only [Plan.add,scanned,warpSteps] at l u ⊢
      split_ifs at * <;> omega
    · obtain ⟨_,hw,hz⟩|⟨_,hw,hz⟩ := warps_cases t <;> simp [countBars,hc,hw,hz]
  refine Indexed.add ((Q.selected ht hc).silent (fun {_ _} h {_} => laneQuiet h)) (warpInput hc) ?_
  intro i l u h
  apply Q.between h (Slot.fromScanned hc laneBar) (Slot.fromScanned hc warpBar)
  · simp only [Plan.add,warpSteps] at l u ⊢
    split_ifs at * <;> omega
  · obtain ⟨_,hw,hz⟩|⟨_,hw,hz⟩ := warps_cases t <;> simp [countBars,hc,hw,hz]

theorem inputs :
    let x := calls (t.1.val/3)
    Indexed x t Q.d.y Q.lane.cut (H.barIndex t) (Q.d.plan x t) := by
  refine Q.finalInputs ht ?_
  dsimp only [Trace.beforeExit]
  cases hc : crossing (calls (t.1.val/3)) t.2.1.val with
  | none =>
    refine Indexed.add (Q.coarseInput ht) (openingInput selectedOK (by decide)) ?_
    intro i l u h
    apply Q.between h (Slot.fromCoarse (publishSlot _)) exitBar
    · simp only [Trace.beforeExit,coarsePlan,hc,Plan.add] at l u ⊢
      omega
    · simp [countBars,lastMeet,hc]
  | some c =>
    have ⟨_,hu⟩ := (H.thread_lt t).2.2 ht
    have base := (Q.prefixInputs ht hc).silent
      (rs:=Q.d.detail.proposals.events (calls (t.1.val/3)) t c 0)
      (fun {_ _} h {_} => minimumQuiet hc hu h)
      (n:=minSteps (calls (t.1.val/3)) t c) (ok:=fun _ => True)
    simp only [fallbackPlan]
    split
    next miss =>
      apply Indexed.add _ (maximumInput hc miss)
      · intro i l u h
        apply Q.between h (Slot.fromFallback hc (candidateBar miss)) (Slot.fromFallback hc (maxBar miss))
        · simp only [Plan.add,proposed,candidateSteps,totalSteps] at l u ⊢
          split_ifs at * <;> omega
        · obtain ⟨_,hw,hz⟩|⟨_,hw,hz⟩ := warps_cases t <;> simp [countBars,hc,hw,hz,miss]
      refine Indexed.add base candidateInput ?_
      intro i l u h
      apply Q.between h (Slot.fromMin hc proposalBar) (Slot.fromFallback hc (candidateBar miss))
      · simp only [proposed,Plan.add,candidateSteps,minSteps] at l u ⊢
        omega
      · obtain ⟨_,hw,hz⟩|⟨_,hw,hz⟩ := warps_cases t <;> simp [countBars,hc,hw,hz,miss]
    next hit =>
      refine Indexed.add base hitInput ?_
      intro i l u h
      apply Q.between h (Slot.fromMin hc proposalBar) (Slot.fromFallback hc (hitBar hit))
      · simp only [proposed,Plan.add,minSteps] at l u ⊢
        omega
      · obtain ⟨_,hw,hz⟩|⟨_,hw,hz⟩ := warps_cases t <;> simp [countBars,hc,hw,hz]

end Lachesis.SpeculativeTree.Fine.Follow
