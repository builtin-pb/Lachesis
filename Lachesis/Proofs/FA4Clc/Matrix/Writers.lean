import Proofs.FA4Clc.Matrix.Cell

/-!
# Writes of the whole accumulator and the packed P fragments

A reached multiply has a write of its whole destination. Each
reached P store has a separate write of every column in its lane.
-/

namespace Lachesis.FA4Clc.Proof.Matrix

open Front Flow
open FA4 (Profile Thread)
open FA4.Matrix (Engine Lane baseCol half output dest_interval dest reads mmaIssue)

variable {ℓ : KLaunch} {d : KDecoded} {w : Work ℓ} {b : Block w}
  {runs : Thread ℓ → List (StepOut Loc)} {f : Profile ℓ runs}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t : Thread ℓ} {row col j : Nat} {o : Bool}
  (H : Execution w f tape G)

include H

theorem Execution.accumulator (h : Engine f w.home.val t) (hr : f.reached t (b.mul o 0))
    (hrow : row < 128) (hcol : col < 512) (hg : b.g = half col) (ho : output col = o) :
    ∃ i e, Touch f G t (b.mul o 0) i e ∧ Acc f G t i e b o 0 ∧
      G.Writes e ∧ G.In e (.cell w.home row col) := by
  let x := b.product o 0
  obtain ⟨n,hn,hp⟩ := hr
  have hget := List.getElem?_eq_getElem hn
  obtain ⟨stage,u,single,-,-,v,write⟩ := H.matrix.mul_record H.unpaired H.space hget h (by decide) hp
  have ub : (((runs t)[n].unit[0]?).bind (·[(reads t.1 x).length]?)) =
      some ⟨dest t.1 x,.write .weak v⟩ := by rw [single]; exact write
  have own : ownAt runs t n 0 0 = some (.issue (mmaIssue x)) := by
    rw [ownAt,hget,Option.bind_some,stage]
    rfl
  obtain ⟨e,i,he,hi⟩ := H.events.unit_write hget ub own
  have point : Issue f G t (b.mul o 0) i := ⟨n,_,_,hget,hp,by rw [stage]; rfl,hi⟩
  have touch : Touch f G t (b.mul o 0) i e := ⟨point,.inr ⟨_,_,he⟩⟩
  have hd : x.d = baseCol o b.g := by cases o <;> rfl
  refine ⟨i,e,touch,⟨h,by decide,point.point,?_,.inl (by simp [Exec.operand?,Exec.acc?,he,Op.operand?])⟩,
    ?_,?_⟩
  · have issue : G.asyncOp i = some (mmaIssue x) := by simp [Exec.asyncOp,hi]
    have hm : x.m = 128 := by cases o <;> rfl
    have hn : x.n = 128 := by cases o <;> rfl
    rw [mmaIssue,hd,hm,hn] at issue
    exact ⟨_,touch.edge.2,issue⟩
  · simp [Exec.Writes,Exec.acc?,he,Op.writes]
  · have hl := (dest_interval b.hg).mpr ⟨hcol,ho,hg⟩
    simp only [Exec.In,Exec.fp,he,dest,cell_rectangle]
    rw [hd]
    exact ⟨h.cta.symm,hrow,hl⟩

theorem Soft.writer (h : Soft b t) (hj : j < 4) (hr : f.reached t (b.lane .pack j))
    (hrow : t.2.val%128 = row)
    (hlo : 128*b.g+64+16*j ≤ col) (hhi : col < 128*b.g+64+16*j+16) :
    ∃ i e, Touch f G t (b.lane .pack j) i e ∧ Move f G t i e b j .pack row col ∧
      G.Writes e ∧ G.In e (.cell w.home row col) := by
  let a : Lane := ⟨.pack,b.g,j⟩
  have hv : a.valid (1+w.extra b.tile) t.2 b.z := ⟨b.hz,b.hg,h.group,hj⟩
  obtain ⟨n,hn,hp⟩ := hr
  have hget := List.getElem?_eq_getElem hn
  obtain ⟨stage,u,single,-,frag⟩ := H.matrix.lane_record (H.next_live hn) hget h.home hv hp
  let k := col - a.col
  have hlt : k < a.n := by change col - (128*b.g+64+16*j) < 16; omega
  have hcol : a.col + k = col := Nat.add_sub_of_le hlo
  obtain ⟨v,write⟩ : ∃ v, u[k]? = some ⟨[.cell t.1 (t.2.val%128) (a.col+k)],.write .weak v⟩ :=
    frag k hlt
  have ub : (((runs t)[n].unit[0]?).bind (·[k]?)) =
      some ⟨[.cell t.1 (t.2.val%128) (a.col+k)],.write .weak v⟩ := by rw [single]; exact write
  have own : ownAt runs t n 0 0 = some (.issue .tcSt) := by
    rw [ownAt,hget,Option.bind_some,stage]
    rfl
  obtain ⟨e,i,he,hi⟩ := H.events.unit_write hget ub own
  have point : Issue f G t (b.lane .pack j) i := ⟨n,_,_,hget,hp,stage,hi⟩
  have touch : Touch f G t (b.lane .pack j) i e := ⟨point,.inr ⟨_,_,he⟩⟩
  refine ⟨i,e,touch,⟨h.home,hrow,hv,point.point,⟨touch.edge.2,?_⟩,?_,hlo,hhi⟩,?_,?_⟩
  · change G.asyncOp i = some .tcSt
    simp [Exec.asyncOp,hi]
  · change G.operand? e = none
    simp [Exec.operand?,Exec.acc?,he,Op.operand?]
  · simp [Exec.Writes,Exec.acc?,he,Op.writes]
  · simp [Exec.In,Exec.fp,he,h.home,hrow,hcol]

end Lachesis.FA4Clc.Proof.Matrix
