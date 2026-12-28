import Kernels.SpeculativeTree.FinePhaseOrdinal

/-! # The publication and minimum phases in an observed plan -/

namespace Lachesis.SpeculativeTree.Fine.Follow
open Front Warp
open CoarseStage (crossing)
variable {S : Launches} {n : Nat} {calls : Nat → Batch}
  {H : History S programs n calls} {t : S.Thread} {i j m pc k c : Nat}
  (Q : Follow H t)

theorem seen (hi : i < Q.lane.cut)
    (h : Slot (S:=S) t (Q.d.plan (calls (t.1.val/3)) t) i m pc none) :
    H.barAt t i ∧ H.barIndex t i = countBars (calls (t.1.val/3)) t.2.1.val
      (t.2.2.val/32) m := by
  obtain ⟨v,e⟩ := Q.atSlot h
  exact ⟨⟨pc,m,v,by rw [Q.lane.agree i hi,e]; rfl⟩,by rw [Q.phase hi.le,Q.number h]⟩

theorem bySlot (hi : i ≤ Q.lane.cut) (before : i ≤ j)
    (h : Slot (S:=S) t (Q.d.plan (calls (t.1.val/3)) t) j m pc none) :
    H.barIndex t i ≤ countBars (calls (t.1.val/3)) t.2.1.val (t.2.2.val/32) m := by
  rw [Q.phase hi]
  exact count_mono _ _ _ ((Q.increasing before h.lt.le).trans_eq (Q.number h))

theorem sameSlot (hi : i < Q.lane.cut) (hb : H.barAt t i)
    (h : Slot (S:=S) t (Q.d.plan (calls (t.1.val/3)) t) j m pc none)
    (he : H.barIndex t i = countBars (calls (t.1.val/3)) t.2.1.val (t.2.2.val/32) m) :
    i = j := by
  rcases lt_trichotomy i j with hlt|eq|hlt
  · have le := Q.bySlot (i:=i+1) hi hlt h
    exact ((H.barIndex_lt t hb (Nat.lt_succ_self i)).not_ge (le.trans_eq he.symm)).elim
  · exact eq
  obtain ⟨bar,be⟩ := Q.seen (hlt.trans hi) h
  exact (H.barIndex_lt t bar hlt).ne (be.trans he.symm) |>.elim

theorem afterSlot (hi : i ≤ Q.lane.cut) (before : j < i)
    (h : Slot (S:=S) t (Q.d.plan (calls (t.1.val/3)) t) j m pc none) :
    countBars (calls (t.1.val/3)) t.2.1.val (t.2.2.val/32) m < H.barIndex t i := by
  obtain ⟨bar,e⟩ := Q.seen (before.trans_le hi) h
  exact e.symm.trans_lt (H.barIndex_lt t bar before)

theorem fromRecords (hi : i ≤ Q.lane.cut)
    (j : Nat) (r : Record) (hj : j < i) (h : (j,r) ∈ (Q.d.plan (calls (t.1.val/3)) t).events) :
    (H.runs t)[j]? = some r := by
  rw [Q.lane.agree j (hj.trans_le hi),(Q.walk.path.record h).2.2]

theorem prior (_ht : t.1.val%3 = 2) (hi : i < Q.lane.cut) (hb : H.barAt t i) :
    let x := calls (t.1.val/3)
    Q.d.Fits x t ∧
    (∀ j r, j < i → (j,r) ∈ (Q.d.plan x t).events → (H.runs t)[j]? = some r) ∧
    (H.barIndex t i = 1 → i = Q.d.coarse.second) ∧
    (H.barIndex t i = 8 → ∀ c, crossing x t.2.1.val = some c →
      i = (Q.d.detail.beforeMin (coarsePlan Q.d.coarse x t) x t c Q.d.y).count +
        minSteps x t c - 1) := by
  intro x
  refine ⟨Q.fit,Q.fromRecords hi.le,?_,?_⟩
  · intro e
    exact Q.sameSlot hi hb (Slot.fromCoarse (publishSlot _)) (e.trans (by simp [countBars]))
  · intro e c hc
    have hl : 1 ≤ minSteps x t c := by simp only [minSteps]; omega
    rw [Nat.add_sub_assoc hl]
    apply Q.sameSlot hi hb (Slot.fromMin hc proposalBar)
    rw [e]
    obtain ⟨_,hw,hz⟩|⟨_,hw,hz⟩ := warps_cases t <;> simp [countBars,x,hw,hz] at hc ⊢ <;>
      simp [hc]

theorem onProposal (_ht : t.1.val%3 = 2) (hi : i < Q.lane.cut)
    (hc : crossing (calls (t.1.val/3)) t.2.1.val = some c)
    (eq : i = (Q.d.detail.beforeMin (coarsePlan Q.d.coarse (calls (t.1.val/3)) t)
      (calls (t.1.val/3)) t c Q.d.y).count+k)
    (lt : k < minSteps (calls (t.1.val/3)) t c - 1) : H.barIndex t i = 8 := by
  have top := Q.bySlot hi.le (j:=(Q.d.detail.beforeMin (coarsePlan Q.d.coarse
    (calls (t.1.val/3)) t) (calls (t.1.val/3)) t c Q.d.y).count+
      (minSteps (calls (t.1.val/3)) t c-1)) (by omega) (Slot.fromMin hc proposalBar)
  have low := Q.afterSlot hi.le (h:=Slot.fromMin hc edgeBar.earlier) (before:=by
    rw [eq]
    simp only [Detail.beforeMin,compared,Plan.add,edgeSteps]
    split <;> omega)
  obtain ⟨_,hw,hz⟩|⟨_,hw,hz⟩ := warps_cases t <;>
    simp [countBars,hc,hw,hz] at top low <;> omega

end Lachesis.SpeculativeTree.Fine.Follow
