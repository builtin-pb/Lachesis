import Proofs.FA4.Matrix.Order

/-!
# Witnesses for reads of Tensor Memory

A reached multiply has a write of the whole accumulator. A reached P store has one write per column in its lane. Both claims name actual events of the execution, including on prefixes.
-/

namespace Lachesis.FA4.Matrix

open Lachesis.Front
open Protocol (At)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)} {f : Profile ℓ runs}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t : Thread ℓ} {c j k row col : Nat} {b : Block ℓ c} {isO : Bool}

theorem Engine.product (h : Engine f c t) (b : Block ℓ c) (isO : Bool) :
    multiplyAt ℓ t (f.wins t) (b.mul isO 0) :=
  ⟨by rw [h.cta]; exact b.ht, h.warp,h.wins,b.valid_product _ (by decide)⟩

theorem Soft.pack (h : Soft b t) (hj : j < 4) : transferAt ℓ t (b.lane .pack j) :=
  ⟨by rw [h.cta]; exact b.ht,(b.valid_pack h.group hj).1⟩

theorem Block.output_form (b : Block ℓ c) (isO : Bool) :
    let x := product (keys ℓ) (b.mul isO 0)
    x.d = baseCol isO b.g ∧ x.m = 128 ∧ x.n = 128 := by
  rw [b.at_mul isO (by decide : 0 < 8)]
  cases isO <;> exact ⟨rfl,rfl,rfl⟩

variable (H : Execution d f G)

include H

theorem Engine.writer (h : Engine f c t) (hr : f.reached t (b.mul isO 0))
    (hrow : row < 128) (hcol : col < 512) (hg : b.g = half col) (ho : output col = isO) :
    ∃ i e, Touch f G t (b.mul isO 0) i e ∧ Acc f G t i e b isO 0 ∧
      G.Writes e ∧ G.In e (.cell c row col) := by
  let p := b.mul isO 0
  let x := Matrix.product (keys ℓ) p
  have hm := h.product b isO
  obtain ⟨n,hn,hp⟩ := hr
  have hget := List.getElem?_eq_getElem hn
  have hs : Records ℓ t (f.wins t) p (runs t)[n] := by
    have ha := H.matrix.record hget (.inl (hp.symm ▸ hm))
    rw [hp] at ha
    exact ha
  rcases hs with ⟨-,ho',u,hu,-,-,w,hw⟩ | ⟨hlt,-⟩
  · have ub : (((runs t)[n].unit[0]?).bind (·[(reads t.1 x).length]?)) =
        some ⟨dest t.1 x,.write .weak w⟩ := by rw [hu]; exact hw
    have own : ownAt runs t n 0 0 = some (.issue (mmaIssue x)) := by
      rw [ownAt,hget,Option.bind_some,ho']
      rfl
    obtain ⟨e,i,he,hi⟩ := H.events.unit_write hget ub own
    have ha : At f G t p 0 i := ⟨n,_,hn,hp,hi⟩
    have hass : G.asyncOp i = some (mmaIssue x) := by simp [Exec.asyncOp,hi]
    have ht : Touch f G t p i e := ⟨ha,_,he,.inl ⟨hm,hass,.inr ⟨w,rfl⟩⟩⟩
    obtain ⟨hd,hM,hN⟩ := b.output_form isO
    refine ⟨i,e,ht,⟨h,by decide,ha,?_,.inl (by simp [Exec.operand?,Exec.acc?,he,Op.operand?])⟩,?_,?_⟩
    · unfold mmaIssue at hass
      change x.d = _ at hd
      change x.m = _ at hM
      change x.n = _ at hN
      rw [hd,hM,hN] at hass
      exact ⟨_,ht.edge.2,hass⟩
    · simp [Exec.Writes,Exec.acc?,he,Op.writes]
    · have hl := (dest_interval b.hg).mpr ⟨hcol,ho,hg⟩
      simp only [Exec.In,Exec.fp,he,dest,cell_rectangle]
      change x.d = _ at hd
      rw [hd]
      exact ⟨h.cta.symm,hrow,hl⟩
  · exact (hlt.not_multiply hm).elim

theorem Soft.writer (h : Soft b t) (hj : j < 4) (hr : f.reached t (b.lane .pack j))
    (hrow : t.2.val%128 = row)
    (hlo : 128*b.g+64+16*j ≤ col) (hhi : col < 128*b.g+64+16*j+16) :
    ∃ i e, Touch f G t (b.lane .pack j) i e ∧ Move f G t i e b j .pack row col ∧
      G.Writes e ∧ G.In e (.cell c row col) := by
  let p := b.lane .pack j
  obtain ⟨-,-,hc,hn,hw⟩ := b.valid_pack h.group hj
  have hm := h.pack hj
  obtain ⟨n,hbound,hp⟩ := hr
  have hget := List.getElem?_eq_getElem hbound
  have hs : Records ℓ t (f.wins t) p (runs t)[n] := by
    have ha := H.matrix.record hget (.inr (hp.symm ▸ hm))
    rw [hp] at ha
    exact ha
  rcases hs with ⟨ht,-⟩ | ⟨-,⟨d',s,mt,ho'⟩,u,hu,-,hunit⟩
  · exact (hm.not_multiply ht).elim
  · let a := col - (128*b.g+64+16*j)
    have hlt : a < laneN p.pc := by change laneN p.pc = _ at hn; rw [hn]; unfold a; omega
    have hcol : laneCol t.2 p.pc + a = col := by
      change laneCol t.2 p.pc = _ at hc
      rw [hc]; exact Nat.add_sub_of_le hlo
    have huv := hunit _ hlt
    change laneStore p.pc = true at hw
    simp only [hw,↓reduceIte] at huv
    obtain ⟨w,huw⟩ := huv
    have ub : (((runs t)[n].unit[0]?).bind (·[a]?)) =
        some ⟨[Loc.cell t.1 (t.2.val%128) (laneCol t.2 p.pc+a)],.write .weak w⟩ := by rw [hu]; exact huw
    have own : ownAt runs t n 0 0 = some (.issue (laneIssue p.pc)) := by
      rw [ownAt,hget,Option.bind_some,ho']
      rfl
    obtain ⟨e,i,he,hi⟩ := H.events.unit_write hget ub own
    have ha : At f G t p 0 i := ⟨n,_,hbound,hp,hi⟩
    have hass : G.asyncOp i = some (laneIssue p.pc) := by simp [Exec.asyncOp,hi]
    have ht : Touch f G t p i e := by
      refine ⟨ha,_,he,.inr ⟨hm,hass,a,hlt,?_⟩⟩
      simp only [hw,↓reduceIte]
      exact ⟨w,rfl⟩
    refine ⟨i,e,ht,⟨h.cta,hrow,⟨b.hz,b.hg,h.group,hj⟩,hm,ha,⟨ht.edge.2,?_⟩,?_,hlo,hhi⟩,?_,?_⟩
    · rw [hass,laneIssue,hw]
      rfl
    · simp [Exec.operand?,Exec.acc?,he,Op.operand?,LaneOp.write]
    · simp [Exec.Writes,Exec.acc?,he,Op.writes]
    · simp [Exec.In,Exec.fp,he,h.cta,hrow,hcol]

end Lachesis.FA4.Matrix
