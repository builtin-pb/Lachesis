import Proofs.FA4.Matrix.PassP

/-!
# Handing O back to PV

If a rescaling occurred both its loads and stores finish before the correction warpgroup's contribution to the next release. The final loads of a tile follow the same rule, with a contribution to the release across tiles.
-/

namespace Lachesis.FA4.Matrix

open Lachesis.Front

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)} {f : Profile ℓ runs}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t u : Thread ℓ} {c j k row col : Nat} {b b' : Block ℓ c} {i e x q : E} {op : LaneOp}
  (H : Execution d f G)

include H

theorem Move.releaseDrain (h : Move f G t i e b j .drain row col)
    (he : G.obj e = false) (hr : f.reached t b.releaseO) :
    ∃ r, r < b.releaseO ∧ Received f G e t r := by
  have ht := h.correction rfl
  have hj : j < 8 := h.valid.2.2.2.1
  have hz : b.z+1 = keys ℓ := h.valid.2.2.2.2
  obtain ⟨hf,hm⟩ := ht.mark (m := .before) H.matrix b 4388 (by decide) rfl rfl
  obtain ⟨hw,hwm⟩ := ht.mark (m := .wait false) H.matrix b 4344 (by decide) rfl rfl
  have hp : b.tail (4388+360*b.g) < b.releaseO := by
    refine Or.inr ⟨rfl,Or.inr ⟨hz.symm,?_⟩⟩
    simp only [Block.tail,Block.releaseO,Block.afterKey,hz,↓reduceIte]
    omega
  refine ⟨_,hp,move_report H (w := false) h.issue he h.point hr hw hwm hf hm ?_ ?_ hp⟩
  · refine Or.inr ⟨rfl,Or.inr ⟨hz,?_⟩⟩
    simp only [Block.tail,Block.lane,Lane.site,Lane.pc]
    omega
  · refine Or.inr ⟨rfl,Or.inr ⟨rfl,?_⟩⟩
    simp only [Block.tail]
    omega

theorem Move.releaseRescale (h : Move f G t i e b j op row col)
    (ha : op = .rescaleLd ∨ op = .rescaleSt) (he : G.obj e = false) (hr : f.reached t b.releaseO) :
    ∃ r, r < b.releaseO ∧ Received f G e t r := by
  have hj : j < 8 := by rcases ha with rfl | rfl <;> exact h.valid.2.2.2.1
  have hz : b.z+1 < keys ℓ := by rcases ha with rfl | rfl <;> exact h.valid.2.2.2.2
  obtain ⟨hf,hm⟩ := h.mark (m := .before) H.matrix ha 3783 (.inr (.inr (.inr rfl))) rfl rfl
  have hp : b.afterKey (3783+229*b.g) < b.releaseO := by
    refine Or.inr ⟨rfl,Or.inr ⟨rfl,?_⟩⟩
    simp only [Block.releaseO,Block.afterKey,Nat.ne_of_lt hz,↓reduceIte]
    omega
  refine ⟨_,hp,?_⟩
  rcases ha with rfl | rfl
  · obtain ⟨hw,hwm⟩ := h.mark (m := .wait false) H.matrix (.inl rfl) 3782 (.inr (.inr (.inl rfl))) rfl rfl
    refine move_report H (w := false) h.issue he h.point hr hw hwm hf hm ?_ ?_ hp
    · refine Or.inr ⟨rfl,Or.inr ⟨rfl,?_⟩⟩
      simp only [Block.afterKey,Block.lane,Lane.site,Lane.pc]
      split <;> omega
    · refine Or.inr ⟨rfl,Or.inr ⟨rfl,?_⟩⟩
      simp only [Block.afterKey]
      omega
  · obtain ⟨hw,hwm⟩ := h.mark (m := .wait true) H.matrix (.inr rfl) 3781 (.inr (.inl rfl)) rfl rfl
    refine move_report H (w := true) h.issue he h.point hr hw hwm hf hm ?_ ?_ hp
    · refine Or.inr ⟨rfl,Or.inr ⟨rfl,?_⟩⟩
      simp only [Block.afterKey,Block.lane,Lane.site,Lane.pc]
      omega
    · refine Or.inr ⟨rfl,Or.inr ⟨rfl,?_⟩⟩
      simp only [Block.afterKey]
      omega

theorem Move.before_pv (h : Move f G t i e b j op row col) (he : G.obj e = false)
    (hy : op.output = true) (ha : Acc f G u q x b' true k) (hg : b.g = b'.g) (hn : b.phase < b'.phase) :
    G.ReportedTo e q := by
  have hu := ha.engine
  have hp := b'.after_mul (last := false) (j := k) (by simp)
  have ht := h.correction hy
  have hs := ht.releaseO (f := f) b
  rw [hg] at hs
  have hand := H.arrive hs (hu.waitP b' false) (hu.wait_reached H ha.point hp)
    (Fin.ext (ht.cta.trans hu.cta.symm)) (Nat.succ_lt_succ hn)
  have hr : ∃ r, r < b.releaseO ∧ Received f G e t r := by
    cases op with
    | drain => exact h.releaseDrain H he hand.sent
    | rescaleLd => exact h.releaseRescale H (.inl rfl) he hand.sent
    | rescaleSt => exact h.releaseRescale H (.inr rfl) he hand.sent
    | _ => cases hy
  obtain ⟨r,hlt,hr⟩ := hr
  exact hu.take H ha.point (ha.issue.elim fun _ hi => Exec.tcgen05_of_asyncOp hi.2) hp (hr.forward H hand hlt)

end Lachesis.FA4.Matrix
