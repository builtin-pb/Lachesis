import Proofs.FA4Clc.Matrix.Order
import Proofs.FA4Clc.Matrix.Writers

/-!
# Every Tensor Memory read has a prior write

The first piece of an accumulator covers later pieces. For the
first PV piece of a noninitial key, a write of the previous PV
suffices even when a correction intervenes. A P operand is covered
by the store at its own row and pair of pieces.
-/

namespace Lachesis.FA4Clc.Proof.Matrix

open Front Flow
open FA4 (Point Profile Thread prior_reached)
open FA4.Matrix (LaneOp output half)

variable {ℓ : KLaunch} {d : KDecoded} {w : Work ℓ} {b : Block w}
  {runs : Thread ℓ → List (StepOut Loc)} {f : Profile ℓ runs}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t u : Thread ℓ} {p : Point} {i e : E} {j row col : Nat} {op : LaneOp}
  (H : Execution w f tape G)

include H

private theorem Acc.cover (h : Acc f G t i e b (output col) j)
    (hx : Touch f G t p i e) (hr : G.Reads e)
    (hrow : row < 128) (hcol : col < 512) (hg : b.g = half col) :
    (timeline w f G).Cover G e (.cell w.home row col) := by
  obtain ⟨ho,hj⟩ := h.operand.resolve_left (hx.reads_some hr)
  have first : ∃ a : Block w, a.g = b.g ∧ a.mul (output col) 0 < b.mul (output col) j := by
    rcases hj with hj | ⟨-,hz⟩
    · exact ⟨b,rfl,b.mul_zero _ hj⟩
    let a : Block w := { b with z := b.z-1, hz := by have := b.hz; omega }
    have hprev : a.phase < b.phase := by unfold Block.phase a; simp only; omega
    exact ⟨a,rfl,Block.mul_before _ hprev⟩
  obtain ⟨a,hg',hp⟩ := first
  have hv := prior_reached (H.matrix.first a (output col) h.engine) h.point.reached hp
  obtain ⟨q,x,hy,ha,hw,hl⟩ := H.accumulator h.engine hv hrow hcol (hg'.trans hg) rfl
  exact H.handoffs.earlier h ho hy ha hw hl hg' hp

private theorem Move.cover (h : Move f G t i e b j op row col)
    (hx : Touch f G t p i e) (hy : op.output = output col)
    (hrow : row < 128) (hcol : col < 512) (hg : b.g = half col) :
    (timeline w f G).Cover G e (.cell w.home row col) := by
  obtain ⟨u,hu⟩ := H.engine
  have hv := h.published H hu
  obtain ⟨p',hr,hp,-⟩ := h.published H hu
  have hm := prior_reached (H.matrix.first b op.output hu) hr (hp 0 (by decide))
  obtain ⟨q,x,hx',ha,hw,hl⟩ := H.accumulator hu hm hrow hcol hg hy.symm
  exact ⟨_,_,_,_,hx',hw,hl,(hv.acc ha hx'.edge.1 rfl le_rfl).base hx.edge.1 hx.edge.2⟩

private theorem Feed.pack_reached (h : Feed f G t i e b j col) (ht : Soft b u) :
    f.reached u (b.lane .pack (j/2)) := by
  have hj := h.piece
  have hp := H.matrix.pack b ht.home ht.group (by omega : j/2 < 4)
  by_cases hlt : j < 6
  · have hq := b.after_mul (last := false) (j := j) (by simp)
    have ha := ht.give H h.engine h.point rfl le_rfl hq
    apply prior_reached hp ha.sent
    refine Or.inr ⟨rfl,.inr ⟨rfl,?_⟩⟩
    simp only [Block.lane,Block.ready,Block.atKey,Block.softPC]
    split_ifs <;> omega
  · have hq := b.after_mul (last := true) (j := j) (by omega)
    obtain ⟨_,hw,-⟩ := ht.giveLate H h.engine h.point rfl le_rfl hq
    apply prior_reached hp hw.sent
    refine Or.inr ⟨rfl,.inr ⟨rfl,?_⟩⟩
    simp only [Block.lane,Block.warpP,Block.atKey,Block.softPC]
    split_ifs <;> omega

private theorem Feed.cover (h : Feed f G t i e b j col)
    (hx : Touch f G t p i e) (hrow : row < 128) : (timeline w f G).Cover G e (.cell w.home row col) := by
  obtain ⟨u,hu,ht⟩ := H.lane (128*b.g+row) (by have := b.hg; omega)
  have hs : Soft b u := ⟨hu,by omega⟩
  have hp := h.pack_reached H hs
  have hj := h.piece
  have hc := h.cols
  obtain ⟨q,x,hx',ha,hw,hl⟩ :=
    hs.writer H (by omega : j/2 < 4) hp (by omega : u.2.val%128 = row) (col := col) (by omega) (by omega)
  exact ⟨_,_,_,_,hx',hw,hl,(ha.before_feed H hx'.edge.1 h rfl le_rfl).base hx.edge.1 hx.edge.2⟩

theorem Execution.cover (hi : G.issueOf e = some i) (hl : G.In e (.cell w.home row col))
    (hr : G.Reads e) :
    ∃ x q, G.issueOf x = some q ∧ G.Writes x ∧ G.In x (.cell w.home row col) ∧ x ≠ e ∧ G.Cause x e := by
  obtain ⟨t,p,h,cell⟩ := H.cell hi hl
  have hc : (timeline w f G).Cover G e (.cell w.home row col) := by
    obtain ⟨hrow,hcol,b,hg,⟨_,ha⟩ | ⟨-,_,ha⟩ | ⟨_,_,hy,ha⟩⟩ := cell
    · exact ha.cover H h hr hrow hcol hg
    · exact ha.cover H h hrow
    · exact ha.cover H h hy hrow hcol hg
  obtain ⟨_,_,_,_,hw,hwr,hx,ne,hb⟩ := H.handoffs.covered h hl hr hc
  exact ⟨_,_,hw.edge.2,hwr,hx,ne,hb⟩

end Lachesis.FA4Clc.Proof.Matrix
