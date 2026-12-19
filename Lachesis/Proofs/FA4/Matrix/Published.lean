import Proofs.FA4.Matrix.Markers

/-!
# Commit to lane transfer

The score commit publishes S. The O commit publishes the last PV of a tile. In between, the score commit for the following block reports that PV, too. The softmax warp forwards the completion through its named barrier to the correction warp.
-/

namespace Lachesis.FA4.Matrix

open Lachesis.Front
open Protocol (At Label)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)} {f : Profile ℓ runs}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t u : Thread ℓ} {c j k row col : Nat} {b b' : Block ℓ c} {i e x q : E} {op : LaneOp} {isO : Bool}

/-- A signal beyond all eight pieces reported to this issue. -/
def Published (f : Profile ℓ runs) (G : Exec (ids (Thread ℓ) Nat Nat Loc) E)
    (u : Thread ℓ) (b : Block ℓ c) (isO : Bool) (i : E) : Prop :=
  ∃ p, f.reached u p ∧ (∀ k, k < 8 → b.mul isO k < p) ∧
    ∀ {r a q x}, At f G u r 0 q → r < p → G.Issued x q a → a.committed → G.obj x = false → G.ReportedTo x i

theorem Published.acc (h : Published f G u b isO i)
    (ha : Acc f G u q x b' isO k) (he : G.obj x = false) (hg : b'.g = b.g) (hp : b'.phase ≤ b.phase) :
    G.ReportedTo x i := by
  obtain ⟨p,_,hc,hr⟩ := h
  obtain ⟨a,hi⟩ := ha.issue
  apply hr ha.point _ hi rfl he
  rcases lt_or_eq_of_le hp with h | h
  · exact Point.trans (Block.mul_before isO h) (hc k ha.piece)
  · have h1 := Block.phase_le h.le
    have h2 := Block.phase_le h.ge
    have ht : b'.tile = b.tile := by omega
    have hz : b'.z = b.z := by omega
    have heq : b' = b := by cases b; cases b'; congr
    rw [heq]
    exact hc k ha.piece

theorem Published.feed {col : Nat} (h : Published f G u b false i)
    (ha : Feed f G u q x b' k col) (he : G.obj x = false) (hg : b'.g = b.g) (hp : b'.phase < b.phase) :
    G.ReportedTo x i := by
  obtain ⟨p,_,hc,hr⟩ := h
  exact hr ha.point (Point.trans (Block.pv_qk ha.piece hg hp) (hc 0 (by decide))) ha.issue rfl he

theorem Move.soft (h : Move f G t i e b j op row col) (hy : op.output = false) : Soft b t := by
  have := h.valid
  cases op <;> simp [LaneOp.output] at hy <;> exact ⟨h.cta,this.2.2.1⟩

theorem Move.correction (h : Move f G t i e b j op row col) (hy : op.output = true) : Correction c t := by
  have := h.valid
  cases op <;> simp [LaneOp.output] at hy <;> exact ⟨h.cta,this.2.2.1⟩

theorem Move.tcgen05 (h : Move f G t i e b j op row col) : G.tcgen05 i = true := by
  rw [Exec.tcgen05_of_asyncOp h.issue.2]
  unfold LaneOp.issue
  split <;> rfl

section

variable (H : Execution d f G)

include H

theorem Execution.score (ht : Soft b t) (hu : Engine f c u) {p : Point} (hr : f.reached t p)
    (hp : b.waitS < p) : Notice f G u b.commitS t b.waitS := by
  have hs := ht.waitS (f := f)
  exact H.notify (hu.commitS b) hs (prior_reached (H.labels.prior hs.role) hr hp)
    (Fin.ext (hu.cta.trans ht.cta.symm)) (Nat.lt_succ_self _)

private theorem Move.readS (h : Move f G t i e b j op row col)
    (hy : op.output = false) (hu : Engine f c u) : Published f G u b false i := by
  have ht := h.soft hy
  obtain ⟨hf,hm⟩ := ht.mark (m := .after) H.matrix 1177 2532 (by decide) (by decide) rfl rfl
  have hl : b.waitS < b.afterS := by
    refine Or.inr ⟨rfl,Or.inr ⟨rfl,?_⟩⟩
    simp only [Block.waitS,Block.afterS,Block.atKey]
    split <;> omega
  have hp : b.afterS < b.lane op j := by
    cases op <;> simp [LaneOp.output] at hy <;>
      refine Or.inr ⟨rfl,Or.inr ⟨rfl,?_⟩⟩ <;>
      simp only [Block.afterS,Block.atKey,Block.lane,Lane.site,Lane.pc] <;> split_ifs <;> omega
  have hn := H.score ht hu h.point.reached (Point.trans hl hp)
  refine ⟨_,hn.sent,fun _ hk => Block.qk_commit hk rfl le_rfl,?_⟩
  intro r a q x hq hlt hi hc he
  exact (hn.report H hi hc he hq hlt).after H h.point hf hm hl hp h.tcgen05

private theorem Move.readO (h : Move f G t i e b j .drain row col)
    (hu : Engine f c u) : Published f G u b true i := by
  have ht := h.correction rfl
  obtain ⟨hf,hm⟩ := ht.mark (m := .after) H.matrix b 4041 (by decide) rfl rfl
  have hl : b.waitO < b.afterO := by
    refine Or.inr ⟨rfl,Or.inr ⟨rfl,?_⟩⟩
    simp only [Block.waitO,Block.afterO,Block.tail]
    omega
  have hp : b.afterO < b.lane .drain j := by
    have hz : b.z+1 = keys ℓ := h.valid.2.2.2.2
    refine Or.inr ⟨rfl,Or.inr ⟨hz.symm,?_⟩⟩
    simp only [Block.afterO,Block.tail,Block.lane,Lane.site,Lane.pc]
    omega
  have hs := ht.waitO (f := f) b
  have hr := prior_reached (H.labels.prior hs.role) h.point.reached (Point.trans hl hp)
  have hn := H.notify (hu.commitO b) hs hr (Fin.ext (hu.cta.trans ht.cta.symm)) (Nat.lt_succ_self _)
  refine ⟨_,hn.sent,fun _ hk => Block.pv_commit hk rfl le_rfl,?_⟩
  intro r a q x hq hlt hi hc he
  exact (hn.report H hi hc he hq hlt).after H h.point hf hm hl hp h.tcgen05

private theorem Move.rescale (h : Move f G t i e b j op row col)
    (ha : op = .rescaleLd ∨ op = .rescaleSt) (hu : Engine f c u) : Published f G u b true i := by
  have ht := h.correction (by rcases ha with rfl | rfl <;> rfl)
  have hz : b.z+1 < keys ℓ := by rcases ha with rfl | rfl <;> exact h.valid.2.2.2.2
  let n := b.next hz
  obtain ⟨v,hv,hv'⟩ := H.of_cta t (128*b.g+32*(t.2.val/32%4)) (by have := b.hg; omega)
  have hs : Soft n v := ⟨by rw [hv]; exact h.cta, by change v.2.val/128 = b.g; omega⟩
  have hb : 3+v.2.val/32 = 3+4*b.g+t.2.val/32%4 := by omega
  have hbar := hs.barS (f := f)
  rw [hb] at hbar
  have hl : b.barO < b.afterRescale := by
    refine Or.inr ⟨rfl,Or.inr ⟨rfl,?_⟩⟩
    simp only [Block.barO,Block.afterRescale,Block.afterKey]
    omega
  have hp : b.afterRescale < b.lane op j := by
    rcases ha with rfl | rfl <;> refine Or.inr ⟨rfl,Or.inr ⟨rfl,?_⟩⟩ <;>
      simp only [Block.afterRescale,Block.afterKey,Block.lane,Lane.site,Lane.pc] <;>
      (try split_ifs) <;> omega
  have hand := H.bar hbar (ht.barO hz) h.point.reached (Point.trans hl hp) hv le_rfl
  have hsw : n.waitS < n.barS := by
    refine Or.inr ⟨rfl,Or.inr ⟨rfl,?_⟩⟩
    simp only [Block.waitS,Block.barS,Block.atKey]
    split <;> omega
  have hn := H.score hs hu hand.sent hsw
  have phase : b.phase < n.phase := by simp [n,Block.next,Block.phase]
  obtain ⟨hf,hm⟩ := h.mark (m := .after) H.matrix ha 3571 (.inl rfl) rfl rfl
  refine ⟨_,hn.sent,fun _ hk => Point.trans (Block.pv_qk (b := b) (b' := n) hk rfl phase)
    (Block.qk_commit (b := n) (b' := n) (j := 0) (by decide) rfl le_rfl),?_⟩
  intro r a q x hq hlt hi hc he
  exact ((hn.report H hi hc he hq hlt).forward H hand hsw).after H h.point hf hm hl hp h.tcgen05

theorem Move.published (h : Move f G t i e b j op row col)
    (hu : Engine f c u) : Published f G u b op.output i := by
  cases op with
  | score | pack => exact h.readS H rfl hu
  | drain => exact h.readO H hu
  | rescaleLd => exact h.rescale H (.inl rfl) hu
  | rescaleSt => exact h.rescale H (.inr rfl) hu

end

end Lachesis.FA4.Matrix
