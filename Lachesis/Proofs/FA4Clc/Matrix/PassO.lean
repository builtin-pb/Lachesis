import Proofs.FA4Clc.Matrix.PassP

/-!
# Returning O to the engine

An intermediate rescaling waits for loads and stores. The final
loads wait before returning O to the next tile. When the kernel
takes a zero-output branch there are no such loads to release.
-/

namespace Lachesis.FA4Clc.Proof.Matrix

open Front Flow
open FA4 (Profile Thread)
open FA4.Matrix (LaneOp Received)

variable {ℓ : KLaunch} {d : KDecoded} {w : Work ℓ} {b b' : Block w}
  {runs : Thread ℓ → List (StepOut Loc)} {f : Profile ℓ runs}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t u : Thread ℓ} {i e q x : E} {j k row col : Nat} {op : LaneOp}
  (H : Execution w f tape G)

include H

private theorem Move.releaseDrain (h : Move f G t i e b j .drain row col)
    (he : G.obj e = false) (hr : f.reached t b.releaseO) :
    ∃ r, r < b.releaseO ∧ Received f G e t r := by
  have ht := h.correction rfl
  have hj : j < 8 := h.valid.2.2.2.1
  have hz : b.z+1 = 1+w.extra b.tile := h.valid.2.2.2.2
  have hp : b.doneDrain < b.releaseO := by
    refine Or.inr ⟨rfl,.inr ⟨hz.symm,?_⟩⟩
    simp only [Block.doneDrain,Block.tail,Block.releaseO,Block.afterKey,hz,↓reduceIte]
    omega
  refine ⟨_,hp,H.move (store := false) h.issue he h.point hr ht.home
    (.waitDrain b h.valid h.point.reached) (.doneDrain b ht.group) ?_ ?_ hp⟩
  · refine Or.inr ⟨rfl,.inr ⟨hz,?_⟩⟩
    simp only [Block.tail,Block.lane,Block.afterKey,Block.waitDrain]
    omega
  · refine Or.inr ⟨rfl,.inr ⟨rfl,?_⟩⟩
    simp only [Block.tail,Block.waitDrain,Block.doneDrain]
    omega

private theorem Move.releaseRescale (h : Move f G t i e b j op row col)
    (ha : op = .rescaleLd ∨ op = .rescaleSt) (he : G.obj e = false) (hr : f.reached t b.releaseO) :
    ∃ r, r < b.releaseO ∧ Received f G e t r := by
  have hj : j < 8 := by rcases ha with rfl | rfl <;> exact h.valid.2.2.2.1
  have hz : b.z+1 < 1+w.extra b.tile := by rcases ha with rfl | rfl <;> exact h.valid.2.2.2.2
  have hp : b.doneRescale < b.releaseO := by
    refine Or.inr ⟨rfl,.inr ⟨rfl,?_⟩⟩
    simp only [Block.doneRescale,Block.releaseO,Block.afterKey,Nat.ne_of_lt hz,↓reduceIte]
    omega
  have hb : Mark w f t b.doneRescale .before :=
    .rescale b h.valid ha h.point.reached (by simp)
  have hw : Mark w f t (b.waitRescale op.write) (.wait op.write) := by
    refine .rescale b h.valid ha h.point.reached ?_
    cases op.write <;> simp
  refine ⟨_,hp,H.move (store := op.write) h.issue he h.point hr h.cta hw hb ?_ ?_ hp⟩
  · rcases ha with rfl|rfl <;> refine Or.inr ⟨rfl,.inr ⟨rfl,?_⟩⟩ <;>
      simp only [Block.lane,Block.afterKey,Block.waitRescale,LaneOp.write,↓reduceIte,Bool.false_eq_true] <;>
      (try split_ifs) <;> omega
  · refine Or.inr ⟨rfl,.inr ⟨rfl,?_⟩⟩
    simp only [Block.doneRescale,Block.waitRescale,Block.afterKey]
    split <;> omega

theorem Move.release (h : Move f G t i e b j op row col) (he : G.obj e = false)
    (hy : op.output = true) (hr : f.reached t b.releaseO) :
    ∃ r, r < b.releaseO ∧ Received f G e t r := by
  cases op with
  | drain => exact h.releaseDrain H he hr
  | rescaleLd => exact h.releaseRescale H (.inl rfl) he hr
  | rescaleSt => exact h.releaseRescale H (.inr rfl) he hr
  | _ => cases hy

theorem Move.before_pv (h : Move f G t i e b j op row col) (he : G.obj e = false)
    (hy : op.output = true) (ha : Acc f G u q x b' true k) (hg : b.g = b'.g) (hn : b.phase < b'.phase) :
    G.ReportedTo e q := by
  have hu := ha.engine
  have hp := b'.after_mul (last := false) (j := k) (by simp)
  have ht := h.correction hy
  have hs := Site.releaseO (f := f) b ht.home ht.group
  rw [hg] at hs
  have hand := H.arrive hs (.waitP b' false (Fin.ext hu.cta) hu.warp)
    (H.wait_reached hu ha.point hp) (Nat.succ_lt_succ hn)
  obtain ⟨r,hlt,hr⟩ := h.release H he hy hand.sent
  exact H.take hu ha.point (ha.issue.elim fun _ hi => Exec.tcgen05_of_asyncOp hi.2) hp
    (H.forward hr hand hlt)

end Lachesis.FA4Clc.Proof.Matrix
