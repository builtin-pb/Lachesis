import Proofs.FA4Clc.Matrix.Published

/-!
# Releasing P to the engine

The first six PV pieces read the first three P stores from each
lane. The remaining two pieces need the last store, released by
the elected lane after the warp barrier. Both signals precede
the next QK on that half.
-/

namespace Lachesis.FA4Clc.Proof.Matrix

open Front Flow
open FA4 (Point Profile Thread prior_reached)
open FA4.Protocol (At)
open FA4.Matrix (Engine Lane LaneOp Link Received)

variable {ℓ : KLaunch} {d : KDecoded} {w : Work ℓ} {b b' : Block w}
  {runs : Thread ℓ → List (StepOut Loc)} {f : Profile ℓ runs}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t u : Thread ℓ} {i e q x : E} {j k row col : Nat} {op : LaneOp} {p : Point} {last : Bool}
  (H : Execution w f tape G)

include H

theorem Execution.wait_reached (hu : Engine f w.home.val u) (hi : At f G u p 0 q)
    (hp : b.afterP last < p) : f.reached u (b.waitP last) :=
  prior_reached (H.prior (.waitP b last (Fin.ext hu.cta) hu.warp)) hi.reached
    (Point.trans (b.wait_after last) hp)

theorem Execution.take (hu : Engine f w.home.val u) (hi : At f G u p 0 q) (hq : G.tcgen05 q = true)
    (hp : b.afterP last < p) (hr : Received f G e u (b.waitP last)) : G.ReportedTo e q :=
  H.after hr hi (Fin.ext hu.cta) (.pv b last hu.warp) (b.wait_after last) hp hq

theorem Soft.give (ht : Soft b t) (hu : Engine f w.home.val u)
    (hi : At f G u p 0 q) (hg : b.g = b'.g) (hn : b.phase ≤ b'.phase) (hp : b'.afterP false < p) :
    Link f G t b.ready u (b'.waitP false) := by
  have ha := Site.ready (f := f) b ht.home ht.group
  rw [hg] at ha
  exact H.arrive ha (.waitP b' false (Fin.ext hu.cta) hu.warp)
    (H.wait_reached hu hi hp) (Nat.lt_succ_of_le hn)

theorem Soft.giveLate (ht : Soft b t) (hu : Engine f w.home.val u)
    (hi : At f G u p 0 q) (hg : b.g = b'.g) (hn : b.phase ≤ b'.phase) (hp : b'.afterP true < p) :
    ∃ v, Link f G t b.warpP v b.warpP ∧ Link f G v b.late u (b'.waitP true) := by
  obtain ⟨v,⟨hc,hw,hv⟩,-⟩ := f.unique t
  have hs : Soft b v := ⟨hc.trans ht.home,by have := ht.group; omega⟩
  have ha := Site.late (f := f) b hs.home hs.group hv
  rw [hg] at ha
  have hand := H.arrive ha (.waitP b' true (Fin.ext hu.cta) hu.warp)
    (H.wait_reached hu hi hp) (Nat.lt_succ_of_le hn)
  have hr := prior_reached (H.before hs.home (.warpP b hs.group)) hand.sent b.warp_late
  exact ⟨v,H.sync hs.home hr hc.symm hw.symm,hand⟩

theorem Move.early (h : Move f G t i e b j op row col) (he : G.obj e = false)
    (hy : op = .score ∨ op = .pack ∧ j < 3)
    (hr : f.reached t b.ready) : Received f G e t b.done := by
  have ht := h.soft (by rcases hy with rfl | ⟨rfl,-⟩ <;> rfl)
  have hv := h.valid
  rcases hy with rfl | ⟨rfl,hj⟩
  · have hj : j < 4 := hv.2.2.2
    refine H.move (store := false) h.issue he h.point hr ht.home
      (.waitScore b ht.group) (.done b ht.group) ?_ ?_ b.done_ready
    · refine Or.inr ⟨rfl,.inr ⟨rfl,?_⟩⟩
      simp only [Block.atKey,Block.lane,Block.waitScore,Block.softPC]
      split_ifs <;> omega
    · refine Or.inr ⟨rfl,.inr ⟨rfl,?_⟩⟩
      simp only [Block.done,Block.waitScore,Block.atKey,Block.softPC]
      split_ifs <;> omega
  · refine H.move (store := true) h.issue he h.point hr ht.home
      (.waitPack b ht.group) (.done b ht.group) ?_ ?_ b.done_ready
    · refine Or.inr ⟨rfl,.inr ⟨rfl,?_⟩⟩
      simp only [Block.atKey,Block.lane,Block.waitPack,Block.softPC]
      split_ifs <;> omega
    · refine Or.inr ⟨rfl,.inr ⟨rfl,?_⟩⟩
      simp only [Block.done,Block.atKey,Block.waitPack,Block.softPC]
      split_ifs <;> omega

theorem Move.late (h : Move f G t i e b 3 .pack row col) (he : G.obj e = false)
    (hr : f.reached t b.warpP) : Received f G e t b.doneLate := by
  have ht := h.soft rfl
  refine H.move (store := true) h.issue he h.point hr ht.home
    (.waitLate b ht.group) (.doneLate b ht.group) ?_ ?_ b.doneLate_warp
  · refine Or.inr ⟨rfl,.inr ⟨rfl,?_⟩⟩
    simp only [Block.atKey,Block.lane,Block.waitLate,Block.softPC,↓reduceIte]
    split_ifs <;> omega
  · refine Or.inr ⟨rfl,.inr ⟨rfl,?_⟩⟩
    simp only [Block.doneLate,Block.atKey,Block.waitLate,Block.softPC]
    split_ifs <;> omega

private theorem Move.give (h : Move f G t i e b j op row col) (he : G.obj e = false)
    (hy : op.output = false) (hu : Engine f w.home.val u)
    (hi : At f G u p 0 q) (hq : G.tcgen05 q = true) (hg : b.g = b'.g) (hn : b.phase ≤ b'.phase)
    (hp : b'.afterP false < p) (hl : op = .pack → j = 3 → b'.afterP true < p) : G.ReportedTo e q := by
  have ht := h.soft hy
  by_cases hj : op = .pack ∧ j = 3
  · have hp' := hl hj.1 hj.2
    obtain ⟨rfl,rfl⟩ := hj
    obtain ⟨v,hw,ha⟩ := ht.giveLate H hu hi hg hn hp'
    have hx := h.late H he hw.sent
    exact H.take hu hi hq hp' (H.forward (H.forward hx hw b.doneLate_warp) ha b.warp_late)
  · have hj' : op = .score ∨ op = .pack ∧ j < 3 := by
      have hv := h.valid
      cases op <;> simp [LaneOp.output,Lane.valid] at hy hj hv ⊢; omega
    have ha := ht.give H hu hi hg hn hp
    exact H.take hu hi hq hp (H.forward (h.early H he hj' ha.sent) ha b.done_ready)

theorem Move.before_feed (h : Move f G t i e b j .pack row col) (he : G.obj e = false)
    (ha : Feed f G u q x b' k col) (hg : b.g = b'.g) (hn : b.phase ≤ b'.phase) :
    G.ReportedTo e q := by
  apply h.give H he rfl ha.engine ha.point (Exec.tcgen05_of_asyncOp ha.issue.2) hg hn (b'.after_mul (by simp))
  intro _ hj
  have hp : 128*b.g + 64 + 16*j ≤ col := h.cols.1
  apply b'.after_mul
  have := ha.cols
  omega

theorem Move.before_qk (h : Move f G t i e b j op row col) (he : G.obj e = false)
    (hy : op.output = false) (ha : Acc f G u q x b' false k) (hg : b.g = b'.g) (hn : b.phase < b'.phase) :
    G.ReportedTo e q :=
  h.give H he hy ha.engine ha.point (ha.issue.elim fun _ hi => Exec.tcgen05_of_asyncOp hi.2) rfl le_rfl
    (Block.after_qk hg hn false) (fun _ _ => Block.after_qk hg hn true)

theorem Acc.before_feed {idx : Nat} (h : Acc f G t i e b false j) (he : G.obj e = false)
    (ha : Feed f G u q x b' k idx) (hg : b.g = b'.g) (hn : b.phase ≤ b'.phase) :
    G.ReportedTo e q := by
  obtain ⟨v,hv,hw⟩ := H.lane (128*b'.g) (by have := b'.hg; omega)
  have hs : Soft b' v := ⟨hv,by omega⟩
  have hp := b'.after_mul (last := false) (j := k) (by simp)
  have ready := hs.give H ha.engine ha.point rfl le_rfl hp
  have notice := H.score hs h.engine ready.sent b'.wait_ready
  obtain ⟨_,hi⟩ := h.issue
  have hr := H.report notice hi rfl he h.point (Block.qk_commit h.piece hg hn)
  exact H.take ha.engine ha.point (Exec.tcgen05_of_asyncOp ha.issue.2) hp
    (H.forward hr ready b'.wait_ready)

end Lachesis.FA4Clc.Proof.Matrix
