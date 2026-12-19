import Proofs.FA4.Matrix.Published

/-!
# Passing the two parts of P

Each softmax lane releases the first three stores itself. The last store is followed by a warp barrier and a single elected release per warp. The PV's first six A operands lie entirely in the first three stores. The same two paths protect S and P from the next QK.
-/

namespace Lachesis.FA4.Matrix

open Lachesis.Front
open Protocol (At Label)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)} {f : Profile ℓ runs}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t u : Thread ℓ} {c j k row col : Nat} {b b' : Block ℓ c} {i e x q : E} {op : LaneOp}
  {p : Point} {last : Bool}

namespace Block

def done (b : Block ℓ c) : Point := b.atKey (if b.z = 0 then 2375 else 3289)
def doneLate (b : Block ℓ c) : Point := b.atKey (if b.z = 0 then 2388 else 3302)

theorem done_ready (b : Block ℓ c) : b.done < b.ready := by
  refine Or.inr ⟨rfl,Or.inr ⟨rfl,?_⟩⟩
  simp only [done,ready,atKey]
  split <;> omega

theorem doneLate_warp (b : Block ℓ c) : b.doneLate < b.warpP := by
  refine Or.inr ⟨rfl,Or.inr ⟨rfl,?_⟩⟩
  simp only [doneLate,warpP,warpPC,atKey]
  split <;> omega

theorem warp_late (b : Block ℓ c) : b.warpP < b.late := by
  refine Or.inr ⟨rfl,Or.inr ⟨rfl,?_⟩⟩
  simp only [warpP,warpPC,late,atKey]
  split <;> omega

theorem wait_ready (b : Block ℓ c) : b.waitS < b.ready := by
  refine Or.inr ⟨rfl,Or.inr ⟨rfl,?_⟩⟩
  simp only [waitS,ready,atKey]
  split <;> omega

end Block

variable (H : Execution d f G)

include H

theorem Engine.wait_reached (hu : Engine f c u) (hi : At f G u p 0 q)
    (hp : b.afterP last < p) : f.reached u (b.waitP last) :=
  prior_reached (H.labels.prior (hu.waitP b last).role) hi.reached (Point.trans (b.wait_after last) hp)

theorem Engine.take (hu : Engine f c u) (hi : At f G u p 0 q) (hq : G.tcgen05 q = true)
    (hp : b.afterP last < p) (hr : Received f G e u (b.waitP last)) : G.ReportedTo e q := by
  obtain ⟨hf,hm⟩ := hu.afterP H.matrix b last
  exact hr.after H hi hf hm (b.wait_after last) hp hq

theorem Soft.give (ht : Soft b t) (hu : Engine f c u)
    (hi : At f G u p 0 q) (hg : b.g = b'.g) (hn : b.phase ≤ b'.phase) (hp : b'.afterP false < p) :
    Link f G t b.ready u (b'.waitP false) := by
  have ha := ht.ready (f := f)
  rw [hg] at ha
  exact H.arrive ha (hu.waitP b' false) (hu.wait_reached H hi hp)
    (Fin.ext (ht.cta.trans hu.cta.symm)) (Nat.lt_succ_of_le hn)

theorem Soft.giveLate (ht : Soft b t) (hu : Engine f c u)
    (hi : At f G u p 0 q) (hg : b.g = b'.g) (hn : b.phase ≤ b'.phase) (hp : b'.afterP true < p) :
    ∃ v, Link f G t b.warpP v b.warpP ∧ Link f G v b.late u (b'.waitP true) := by
  obtain ⟨v,⟨hc,hw,hv⟩,-⟩ := f.unique t
  have hs : Soft b v := ⟨by rw [hc]; exact ht.cta,by have := ht.group; omega⟩
  have ha := hs.late hv
  rw [hg] at ha
  have hand := H.arrive ha (hu.waitP b' true) (hu.wait_reached H hi hp)
    (Fin.ext (hs.cta.trans hu.cta.symm)) (Nat.lt_succ_of_le hn)
  obtain ⟨hpri,hmark⟩ := hs.sync H.matrix
  have hr : f.reached v b.warpP := prior_reached hpri hand.sent b.warp_late
  exact ⟨v,H.warp hr hmark hc.symm hw.symm,hand⟩

theorem Move.early (h : Move f G t i e b j op row col) (he : G.obj e = false)
    (hy : op = .score ∨ op = .pack ∧ j < 3)
    (hr : f.reached t b.ready) : Received f G e t b.done := by
  have ht := h.soft (by rcases hy with rfl | ⟨rfl,-⟩ <;> rfl)
  obtain ⟨hf,hm⟩ := ht.mark (m := .before) H.matrix 2375 3289 (by decide) (by decide) rfl rfl
  have hv := h.valid
  rcases hy with rfl | ⟨rfl,hj⟩
  · have hj : j < 4 := hv.2.2.2
    obtain ⟨hw,hwm⟩ := ht.mark (m := .wait false) H.matrix 1230 2585 (by decide) (by decide) rfl rfl
    refine move_report H (w := false) h.issue he h.point hr hw hwm hf hm ?_ ?_ b.done_ready
    · refine Or.inr ⟨rfl,Or.inr ⟨rfl,?_⟩⟩
      simp only [Block.atKey,Block.lane,Lane.site,Lane.pc]
      split <;> omega
    · refine Or.inr ⟨rfl,Or.inr ⟨rfl,?_⟩⟩
      simp only [Block.done,Block.atKey]
      split <;> omega
  · obtain ⟨hw,hwm⟩ := ht.mark (m := .wait true) H.matrix 2374 3288 (by decide) (by decide) rfl rfl
    refine move_report H (w := true) h.issue he h.point hr hw hwm hf hm ?_ ?_ b.done_ready
    · refine Or.inr ⟨rfl,Or.inr ⟨rfl,?_⟩⟩
      simp only [Block.atKey,Block.lane,Lane.site,Lane.pc]
      split_ifs <;> omega
    · refine Or.inr ⟨rfl,Or.inr ⟨rfl,?_⟩⟩
      simp only [Block.done,Block.atKey]
      split <;> omega

theorem Move.late (h : Move f G t i e b 3 .pack row col) (he : G.obj e = false)
    (hr : f.reached t b.warpP) : Received f G e t b.doneLate := by
  have ht := h.soft rfl
  obtain ⟨hf,hm⟩ := ht.mark (m := .before) H.matrix 2388 3302 (by decide) (by decide) rfl rfl
  obtain ⟨hw,hwm⟩ := ht.mark (m := .wait true) H.matrix 2387 3301 (by decide) (by decide) rfl rfl
  refine move_report H (w := true) h.issue he h.point hr hw hwm hf hm ?_ ?_ b.doneLate_warp
  · refine Or.inr ⟨rfl,Or.inr ⟨rfl,?_⟩⟩
    simp only [Block.atKey,Block.lane,Lane.site,Lane.pc,↓reduceIte]
    split <;> omega
  · refine Or.inr ⟨rfl,Or.inr ⟨rfl,?_⟩⟩
    simp only [Block.doneLate,Block.atKey]
    split <;> omega

private theorem Move.give (h : Move f G t i e b j op row col) (he : G.obj e = false)
    (hy : op.output = false) (hu : Engine f c u)
    (hi : At f G u p 0 q) (hq : G.tcgen05 q = true) (hg : b.g = b'.g) (hn : b.phase ≤ b'.phase)
    (hp : b'.afterP false < p) (hl : op = .pack → j = 3 → b'.afterP true < p) : G.ReportedTo e q := by
  have ht := h.soft hy
  by_cases hj : op = .pack ∧ j = 3
  · have hp' := hl hj.1 hj.2
    obtain ⟨rfl,rfl⟩ := hj
    obtain ⟨v,hw,ha⟩ := ht.giveLate H hu hi hg hn hp'
    have hx := h.late H he hw.sent
    exact hu.take H hi hq hp' ((hx.forward H hw b.doneLate_warp).forward H ha b.warp_late)
  · have hj' : op = .score ∨ op = .pack ∧ j < 3 := by
      have hv := h.valid
      cases op <;> simp [LaneOp.output, Lane.valid] at hy hj hv ⊢; omega
    have ha := ht.give H hu hi hg hn hp
    exact hu.take H hi hq hp ((h.early H he hj' ha.sent).forward H ha b.done_ready)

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
  obtain ⟨v,hv,hw⟩ := H.of_cta t (128*b'.g) (by have := b'.hg; omega)
  have hs : Soft b' v := ⟨by rw [hv]; exact h.engine.cta,by omega⟩
  have hp := b'.after_mul (last := false) (j := k) (by simp)
  have ready := hs.give H ha.engine ha.point rfl le_rfl hp
  have notice := H.score hs h.engine ready.sent b'.wait_ready
  obtain ⟨_,hi⟩ := h.issue
  have hr := notice.report H hi rfl he h.point (Block.qk_commit h.piece hg hn)
  exact ha.engine.take H ha.point (Exec.tcgen05_of_asyncOp ha.issue.2) hp (hr.forward H ready b'.wait_ready)

end Lachesis.FA4.Matrix
