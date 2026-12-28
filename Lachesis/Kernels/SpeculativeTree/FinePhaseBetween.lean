import Kernels.SpeculativeTree.FinePhasePrior

/-! # Reading between two consecutive barrier arrivals -/

namespace Lachesis.SpeculativeTree.Fine
open Front
open CoarseStage (crossing)
variable {S : Launches} {t : S.Thread} {x : Batch} {d : Trace}
  {c i j k m a b p q : Nat}

theorem Slot.fromReduced (hc : crossing x t.2.1.val = some c)
    (h : Slot (S:=S) t (reduced (coarsePlan d.coarse x t) x t c d.y d.detail.reduction
      d.detail.sum) i m p none) : Slot (S:=S) t (d.plan x t) i m p none :=
  Slot.fromMin hc h.earlier.earlier.earlier.earlier.earlier.earlier

theorem Slot.fromScanned (hc : crossing x t.2.1.val = some c)
    (h : Slot (S:=S) t (scanned (reduced (coarsePlan d.coarse x t) x t c d.y d.detail.reduction
      d.detail.sum) x t c d.detail.lane d.detail.warp) i m p none) :
    Slot (S:=S) t (d.plan x t) i m p none :=
  Slot.fromMin hc h.earlier.earlier.earlier

theorem Slot.fromFallback (hc : crossing x t.2.1.val = some c)
    (h : Slot (S:=S) t
      (fallbackPlan (proposed (d.detail.beforeMin (coarsePlan d.coarse x t) x t c d.y)
        x t c d.detail.proposals) x t c d.detail.candidate d.detail.max)
      i m p none) : Slot (S:=S) t (d.plan x t) i m p none := by
  apply Slot.earlier
  simp only [Trace.beforeExit,hc]
  exact h

theorem Follow.between {n : Nat} {calls : Nat → Batch} {H : History S programs n calls}
    (Q : Follow H t) (hi : i ≤ Q.lane.cut)
    (left : Slot (S:=S) t (Q.d.plan (calls (t.1.val/3)) t) j a p none)
    (right : Slot (S:=S) t (Q.d.plan (calls (t.1.val/3)) t) k b q none)
    (pos : j < i ∧ i ≤ k)
    (phase : let f := countBars (calls (t.1.val/3)) t.2.1.val (t.2.2.val/32)
      f a + 1 = m ∧ f b = m) :
    H.barIndex t i = m := by
  have lo := Q.afterSlot hi pos.1 left
  have up := Q.bySlot hi pos.2 right
  exact le_antisymm (up.trans_eq phase.2) (phase.1.symm.trans_le lo)

end Lachesis.SpeculativeTree.Fine
