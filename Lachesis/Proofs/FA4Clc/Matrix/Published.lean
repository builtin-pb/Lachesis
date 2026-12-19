import Proofs.FA4Clc.Matrix.Cell
import Proofs.FA4Clc.Matrix.Sequence
import Proofs.FA4Clc.Matrix.Links

/-!
# Publishing S and O to their readers

The S commit reports a complete QK. The final PV has its own O
commit. An intermediate PV is reported by the following S commit
and the softmax lane passes that report to correction through the
statistics barrier.
-/

namespace Lachesis.FA4Clc.Proof.Matrix

open Front Flow
open FA4 (Point Profile Thread prior_reached)
open FA4.Protocol (At)
open FA4.Matrix (Engine LaneOp Notice)

variable {ℓ : KLaunch} {d : KDecoded} {w : Work ℓ} {b b' : Block w}
  {runs : Thread ℓ → List (StepOut Loc)} {f : Profile ℓ runs}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t u : Thread ℓ} {i e q x : E} {j k row col : Nat} {op : LaneOp} {o : Bool}

def Published (f : Profile ℓ runs) (G : Exec (ids (Thread ℓ) Nat Nat Loc) E)
    (u : Thread ℓ) (b : Block w) (o : Bool) (i : E) : Prop :=
  ∃ p, f.reached u p ∧ (∀ k, k < 8 → b.mul o k < p) ∧
    ∀ {r a q x}, At f G u r 0 q → r < p → G.Issued x q a → a.committed → G.obj x = false →
      G.ReportedTo x i

theorem Published.acc (h : Published f G u b o i)
    (ha : Acc f G u q x b' o k) (he : G.obj x = false) (hg : b'.g = b.g) (hp : b'.phase ≤ b.phase) :
    G.ReportedTo x i := by
  obtain ⟨p,_,hc,hr⟩ := h
  obtain ⟨a,hi⟩ := ha.issue
  apply hr ha.point _ hi rfl he
  rcases lt_or_eq_of_le hp with h | h
  · exact Point.trans (Block.mul_before o h) (hc k ha.piece)
  rw [Block.phase_eq h hg]
  exact hc k ha.piece

theorem Published.feed (h : Published f G u b false i)
    (ha : Feed f G u q x b' k col) (he : G.obj x = false) (hg : b'.g = b.g) (hp : b'.phase < b.phase) :
    G.ReportedTo x i := by
  obtain ⟨p,_,hc,hr⟩ := h
  exact hr ha.point (Point.trans (Block.pv_qk ha.piece hg hp) (hc 0 (by decide))) ha.issue rfl he

variable (H : Execution w f tape G)
include H

theorem Execution.score (ht : Soft b t) (hu : Engine f w.home.val u) {p : Point} (hr : f.reached t p)
    (hp : b.waitS < p) : Notice f G u b.commitS t b.waitS := by
  have hs := Site.waitS (f := f) b ht.home ht.group
  exact H.notify (.commitS b (Fin.ext hu.cta) hu.warp hu.wins) hs
    (prior_reached (H.prior hs) hr hp) (Nat.lt_succ_self _)

private theorem Move.readS (h : Move f G t i e b j op row col)
    (hy : op.output = false) (hu : Engine f w.home.val u) : Published f G u b false i := by
  have ht := h.soft hy
  have hp := b.afterS_lane j hy
  have hn := H.score ht hu h.point.reached (Point.trans b.wait_afterS hp)
  refine ⟨_,hn.sent,fun _ hk => Block.qk_commit hk rfl le_rfl,?_⟩
  intro r a q x hq hlt hi hc he
  exact H.after (H.report hn hi hc he hq hlt) h.point ht.home (.score b ht.group)
    b.wait_afterS hp h.tcgen05

private theorem Move.readO (h : Move f G t i e b j .drain row col)
    (hu : Engine f w.home.val u) : Published f G u b true i := by
  have ht := h.correction rfl
  have hl : b.waitO < b.afterO := by
    refine Or.inr ⟨rfl,.inr ⟨rfl,?_⟩⟩
    simp only [Block.waitO,Block.afterO,Block.tail]
    omega
  have hp := b.afterO_lane j h.valid.2.2.2.2
  have hs := Site.waitO (f := f) b ht.home ht.group
  have hr := prior_reached (H.prior hs) h.point.reached (Point.trans hl hp)
  have hn := H.notify (.commitO b (Fin.ext hu.cta) hu.warp hu.wins) hs hr (Nat.lt_succ_self _)
  refine ⟨_,hn.sent,fun _ hk => Block.pv_commit hk rfl le_rfl,?_⟩
  intro r a q x hq hlt hi hc he
  exact H.after (H.report hn hi hc he hq hlt) h.point ht.home (.drain b h.valid h.point.reached)
    hl hp h.tcgen05

private theorem Move.rescale (h : Move f G t i e b j op row col)
    (ha : op = .rescaleLd ∨ op = .rescaleSt) (hu : Engine f w.home.val u) : Published f G u b true i := by
  have ht := h.correction (by rcases ha with rfl | rfl <;> rfl)
  have hz : b.z+1 < 1+w.extra b.tile := by rcases ha with rfl | rfl <;> exact h.valid.2.2.2.2
  let n := b.next hz
  obtain ⟨v,hv,hv'⟩ := H.lane (128*b.g+32*(t.2.val/32%4)) (by have := b.hg; omega)
  have hs : Soft n v := ⟨hv,by change v.2.val/128 = b.g; omega⟩
  have hb : 3+v.2.val/32 = 3+4*b.g+t.2.val/32%4 := by omega
  have hbar := Site.barS (f := f) n hs.home hs.group
  rw [hb] at hbar
  have hl : b.barO < b.afterRescale := by
    refine Or.inr ⟨rfl,.inr ⟨rfl,?_⟩⟩
    simp only [Block.barO,Block.afterRescale,Block.afterKey]
    omega
  have hp := b.afterRescale_lane j ha
  have hand := H.bar hbar (.barO b ht.home ht.group hz) h.point.reached (Point.trans hl hp) le_rfl
  have hn := H.score hs hu hand.sent n.wait_bar
  have phase : b.phase < n.phase := by simp [n,Block.next,Block.phase]
  refine ⟨_,hn.sent,fun _ hk => Point.trans (Block.pv_qk (b := b) (b' := n) hk rfl phase)
    (Block.qk_commit (b := n) (b' := n) (j := 0) (by decide) rfl le_rfl),?_⟩
  intro r a q x hq hlt hi hc he
  exact H.after (H.forward (H.report hn hi hc he hq hlt) hand n.wait_bar) h.point ht.home
    (.rescale b h.valid ha h.point.reached (by simp)) hl hp h.tcgen05

theorem Move.published (h : Move f G t i e b j op row col)
    (hu : Engine f w.home.val u) : Published f G u b op.output i := by
  cases op with
  | score | pack => exact h.readS H rfl hu
  | drain => exact h.readO H hu
  | rescaleLd => exact h.rescale H (.inl rfl) hu
  | rescaleSt => exact h.rescale H (.inr rfl) hu

end Lachesis.FA4Clc.Proof.Matrix
