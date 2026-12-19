import Proofs.FA4Clc.Matrix.Cell

/-!
# Inverting an access at a cell

The run locates the issuing thread and the unit in its actual
record. The address then determines the half and excludes the
shared-memory operands of each multiply.
-/

namespace Lachesis.FA4Clc.Proof.Matrix

open Front Flow Flow.Barriers
open FA4 (Point Profile Thread)
open FA4.Protocol (At)
open FA4.Matrix (Engine Lane LaneOp baseCol output half dest_interval left dest tileBytes
  productAccess mmaIssue reads_mem)

variable {ℓ : KLaunch} {d : KDecoded} {w : Work ℓ} {b : Block w}
  {runs : Thread ℓ → List (StepOut Loc)} {f : Profile ℓ runs}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t : Thread ℓ} {i e : E} {o : Bool} {c row col j k : Nat}
  {op : LaneOp} {x : Access Loc E .unit}

theorem cell_cta (unpaired : d.paired = false)
    (supports : ∀ {g z}, (g,z) ∈ d.body → ∃ u, uses z = some u)
    (windows : d.body.all fun l => Cells.byteWindows l.2)
    (tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t))
    (he : (ℓ.prog d).Executes runs G)
    (iss : G.issueOf e = some i) (hl : G.In e (.cell c row col)) : c < ℓ.nctas := by
  have origin := (Cells.unit unpaired supports windows tape he iss hl).1
  obtain ⟨_,ev⟩ := Exec.unitOf_some iss
  obtain ⟨t,_,_,_,_,_,issue⟩ := he.unit_issuer ev
  rw [Exec.originCta,ev] at origin
  have eq : t.1.val = c := (he.own_cta issue).symm.trans origin
  exact eq ▸ t.1.isLt

private theorem no_shared_cell {u v : Nat} {tr : Bool} :
    Loc.cell c row col ∉ tileBytes u v tr := by
  simp [tileBytes,FA4.shared]

private theorem acc_cell (eng : Engine f w.home.val t) (hj : j < 8)
    (hp : At f G t (b.mul o j) 0 i) (hi : G.Issued e i (mmaIssue (b.product o j)))
    (hl : Loc.cell w.home row col ∈ dest t.1 (b.product o j))
    (ho : G.operand? e = none ∨ G.operand? e = some .acc ∧ (b.product o j).accumulate = true) :
    Cell w f G t i e row col := by
  have hd : (b.product o j).d = baseCol o b.g := by cases o <;> rfl
  obtain ⟨_,hr,hlo,hhi⟩ := cell_rectangle.mp hl
  rw [hd] at hlo hhi
  obtain ⟨hc,hy,hh⟩ := (dest_interval b.hg).mp ⟨hlo,hhi⟩
  refine ⟨hr,hc,b,hh,.inl ⟨j,?_⟩⟩
  rw [hy]
  refine ⟨eng,hj,hp,⟨(b.product o j).feeds,?_⟩,?_⟩
  · cases o <;> exact hi
  refine ho.imp_right fun ⟨hop,acc⟩ => ⟨hop,?_⟩
  cases o
  · exact .inl (by simpa [Block.product,Paths.product,FA4.Matrix.qk] using acc)
  · simp [Block.product,Paths.product,FA4.Matrix.pv] at acc
    exact acc.elim (fun h => .inr ⟨rfl,h⟩) .inl

private theorem feed_cell (eng : Engine f w.home.val t) (hj : j < 8)
    (hp : At f G t (b.mul o j) 0 i) (hi : G.Issued e i (mmaIssue (b.product o j)))
    (hl : Loc.cell w.home row col ∈ left t.1 (b.product o j))
    (ho : G.operand? e = some (if (b.product o j).aTmem then .tmem else .src)) :
    Cell w f G t i e row col := by
  cases o
  · exact absurd hl no_shared_cell
  change Loc.cell w.home row col ∈ rectangle t.1 (64+128*b.g+8*j) 128 8 at hl
  obtain ⟨_,hr,hlo,hhi⟩ := cell_rectangle.mp hl
  have := b.hg
  have hy : output col = false := by simp [output]; omega
  refine ⟨hr,by omega,b,?_,.inr (.inl ⟨hy,j,eng,hj,hp,hi,ho,hlo,hhi⟩)⟩
  unfold half
  omega

private theorem product_cell (eng : Engine f w.home.val t) (hj : j < 8)
    (hp : Issue f G t (b.mul o j) i) (hq : G.asyncOp i = some (mmaIssue (b.product o j)))
    (ev : G.ev e = .unit i x) (ha : productAccess t.1 (b.product o j) x)
    (hl : G.In e (.cell w.home row col)) :
    Touch f G t (b.mul o j) i e ∧ Cell w f G t i e row col := by
  have hi : G.Issued e i (mmaIssue (b.product o j)) := ⟨by simp [Exec.issueOf,ev],hq⟩
  simp only [Exec.In,Exec.fp,ev] at hl
  rcases ha with ⟨fp,a,v,hfp,rfl⟩|⟨n,rfl⟩
  · refine ⟨⟨hp,.inl ⟨_,_,_,ev⟩⟩,?_⟩
    rcases reads_mem hfp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨acc,rfl,rfl⟩
    · exact feed_cell eng hj hp.point hi hl (by simp [Exec.operand?,Exec.acc?,ev,Op.operand?])
    · exact absurd hl no_shared_cell
    · exact acc_cell eng hj hp.point hi hl (.inr ⟨by simp [Exec.operand?,Exec.acc?,ev,Op.operand?],acc⟩)
  exact ⟨⟨hp,.inr ⟨_,_,ev⟩⟩,acc_cell eng hj hp.point hi hl
    (.inl (by simp [Exec.operand?,Exec.acc?,ev,Op.operand?]))⟩

private theorem interval {a : Lane} {z B : Nat}
    (hv : a.valid B t.2 z) (hj : j < a.n) :
    baseCol a.op.output a.half ≤ a.col+j ∧ a.col+j < baseCol a.op.output a.half + 128 := by
  obtain ⟨op,g,k⟩ := a
  cases op <;> simp [Lane.valid,Lane.n,Lane.col,LaneOp.output,baseCol] at hv hj ⊢ <;> omega

private theorem lane_cell (home : t.1 = w.home)
    (hv : Lane.valid ⟨op,b.g,j⟩ (1+w.extra b.tile) t.2 b.z)
    (hp : At f G t (b.lane op j) 0 i) (hi : G.Issued e i op.issue)
    (hk : k < (Lane.mk op b.g j).n)
    (hl : Loc.cell w.home row col = .cell t.1 (t.2.val%128) ((Lane.mk op b.g j).col+k))
    (ho : G.operand? e = if op.write then none else some .tmem) :
    Cell w f G t i e row col := by
  obtain ⟨_,rfl,rfl⟩ := Loc.cell.inj hl
  obtain ⟨hc,hy,hh⟩ := (dest_interval hv.2.1).mp (interval (t := t) hv hk)
  refine ⟨Nat.mod_lt _ (by decide),hc,b,hh,.inr (.inr ⟨j,op,hy.symm,home,rfl,hv,hp,hi,ho,?_⟩)⟩
  exact ⟨Nat.le_add_right _ _,Nat.add_lt_add_left hk _⟩

theorem Execution.cell (H : Execution w f tape G)
    (iss : G.issueOf e = some i) (hit : G.In e (.cell w.home row col)) :
    ∃ t p, Touch f G t p i e ∧ Cell w f G t i e row col := by
  obtain ⟨y,ev⟩ := Exec.unitOf_some iss
  obtain ⟨_,_,_,hn,_⟩ := H.events.upTo
  obtain ⟨t,n,u,k,r,x,_,atN,h,tag,eq⟩ := Prog.unit_name hn ev
  obtain ⟨xs,hu,hk⟩ := Warp.bind_getElem_mem h
  have hl : Loc.cell w.home row col ∈ x.fp := by
    rw [←(Access.mk.inj eq).1]
    exact (show Loc.cell w.home row col ∈ y.fp by simpa [Exec.In,Exec.fp,ev] using hit)
  have home : t.1 = w.home := by
    have origin := (Cells.unit H.unpaired H.supports H.windows tape H.events iss hit).1
    obtain ⟨_,_,_,_,_,_,issue⟩ := H.events.unit_issuer ev
    obtain ⟨_,_,_,tag',_⟩ := Prog.own_name hn issue
    cases tag.symm.trans tag'
    rw [Exec.originCta,ev] at origin
    exact Fin.ext ((H.events.own_cta issue).symm.trans origin)
  obtain ⟨_,_,line,active,kind⟩ := Cells.instruction (tape := tape) H.unpaired H.supports H.windows
    atN (List.mem_of_getElem? hu) (List.mem_of_getElem? hk) hl
  have lt := (List.getElem?_eq_some_iff.mp atN).1
  obtain ⟨b,⟨o,j,eng,hj,pos⟩|⟨op,j,hv,pos⟩⟩ := H.matrix.issue home lt line active kind
  · have record := H.matrix.mul_record H.unpaired H.space atN eng hj pos
    obtain ⟨rfl,ha⟩ := record.at_unit hu hk
    have hi := Prog.ev_own hn tag (x := .issue (mmaIssue (b.product o j)))
      (by rw [ownAt,atN,Option.bind_some,record.1]; rfl)
    have point : Issue f G t (b.mul o j) i :=
      ⟨n,r,_,atN,pos,by rw [record.1]; rfl,hi⟩
    refine ⟨t,b.mul o j,product_cell eng hj point (by simp [Exec.asyncOp,hi]) ev ?_ hit⟩
    rcases ha with ⟨fp,a,v,hfp,rfl⟩|⟨-,v,rfl⟩
    · exact .inl ⟨fp,a,v,List.mem_of_getElem? hfp,Access.mapR_read eq⟩
    exact .inr ⟨v,Access.mapR_write eq⟩
  obtain ⟨stage,us,single,len,atK⟩ := H.matrix.lane_record (H.next_live lt) atN home hv pos
  rw [single] at hu
  cases u with
  | succ u => simp at hu
  | zero =>
    obtain rfl : us = xs := Option.some.inj hu
    have hi := Prog.ev_own hn tag (x := .issue op.issue)
      (by rw [ownAt,atN,Option.bind_some,stage]; rfl)
    have point : Issue f G t (b.lane op j) i := ⟨n,r,_,atN,pos,stage,hi⟩
    have issue : G.Issued e i op.issue := ⟨iss,by simp [Exec.asyncOp,hi]⟩
    have lt' : k < (Lane.mk op b.g j).n := len ▸ (List.getElem?_eq_some_iff.mp hk).1
    specialize atK k lt'
    by_cases hw : op.write = true <;> simp only [hw,↓reduceIte] at atK
    · obtain ⟨v,hv'⟩ := atK
      rw [hk] at hv'
      cases hv'
      rw [Access.mapR_write eq] at ev
      simp only [Exec.In,Exec.fp,ev] at hit
      exact ⟨t,_,⟨point,.inr ⟨_,_,ev⟩⟩,lane_cell home hv point.point issue lt'
        (List.mem_singleton.mp hit) (by simp [Exec.operand?,Exec.acc?,ev,Op.operand?,hw])⟩
    · obtain ⟨v,hv'⟩ := atK
      rw [hk] at hv'
      cases hv'
      rw [Access.mapR_read eq] at ev
      simp only [Exec.In,Exec.fp,ev] at hit
      exact ⟨t,_,⟨point,.inl ⟨_,_,_,ev⟩⟩,lane_cell home hv point.point issue lt'
        (List.mem_singleton.mp hit) (by simp [Exec.operand?,Exec.acc?,ev,Op.operand?,hw])⟩

end Lachesis.FA4Clc.Proof.Matrix
