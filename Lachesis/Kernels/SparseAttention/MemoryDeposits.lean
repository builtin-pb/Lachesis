import Kernels.SparseAttention.MemoryBands

/-! # Every contested transfer byte has the announced producer -/

namespace Lachesis.SparseAttention.Memory.Input
open Front Progress Box

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {r p I i j u g c z n s : Nat} {rot : Bool} {e : H.E} {R : Rec}
    {S : Cursor} {tick : Option MbOp}

theorem query (he : (k.prog d).Executes H.runs H.X)
    (a : Actual H e t n R S tick) (hit : H.X.In e (sm c z)) (hz : z < 204800)
    (hw : Issuer t) (v : Visit k t.1 0 0 (tasks k H.runs t.1) r p I)
    (hi : i < (Head.q rot).strips)
    (form : Effect tick R (Tree.qLoad k t.1 r ((I+1)%3) rot i p .done)) :
    Query H c z e t n r p I rot i := by
  obtain ⟨eq,_,_,_,rfl⟩ := form
  have grid := GridBytes.query H.setup (row_lt H.setup v (H.setup.cta t)) hi
  have off := no_bar (a := t.1) (c := c) (b := qbar rot) (by unfold qbar;split <;> omega)
    (show z < 229376 by omega)
  obtain ⟨_,_,mem⟩ := a.occurs.member a.recd hit (a.occurs.issued rfl)
  rcases mem.piece.tile with ⟨src,_⟩|⟨bank,rfl,rfl⟩|bar|⟨pad,_⟩
  · exact (grid.away src).elim
  · obtain ⟨rfl,reg⟩ := strip hi bank
    exact ⟨⟨rfl,v,hit⟩,hw,hi,reg,a.here _ eq.symm,tileFill he a.recd grid
      LocalBytes.map (by simp [LocalBytes]) (by simp) off (mem.fromIssue rfl) hit⟩
  · exact (off bar).elim
  · contradiction

theorem box {q : Nat × Nat × Nat} (hu : u < 4) (hg : g < 4) (hi : i < 8)
    (hq : q ∈ indices 4 64) (eq : sm t.1 (landed ((I+j)%3) u g i q) = sm c z) :
    c = t.1.val ∧ z < 196608 ∧ z/65536 = (I+j)%3 ∧ i = z/8192%8 ∧
      g = z/2048%4 ∧ u = z/512%4 := by
  obtain ⟨ct,_,hl,_,hb,_,hy,h,u',g',i'⟩ := landed_byte hu hg hi hq eq
  obtain ⟨lo,stage,s',v',a',_⟩ := bands (by omega) hl hb hy h
  exact ⟨ct,lo,stage,i'.symm.trans s',g'.symm.trans v',u'.symm.trans a'⟩

theorem gather (he : (k.prog d).Executes H.runs H.X)
    (a : Actual H e t n R S tick) (hit : H.X.In e (sm c z)) (hz : z < 204800)
    (hw : Gatherer t) (v : Visit k t.1 0 0 (tasks k H.runs t.1) r p I)
    (hj : j < tiles k r) (act : skipped k r j (wp t-4) = false)
    (hg : g < 4) (hi : i < 8)
    (form : Effect tick R (Tree.gather k t.1 r j ((I+j)%3) (wp t-4) g i ((I+j)/3) .done)) :
    Gather H c z e t n r p I j g i := by
  obtain ⟨eq,_,_,_,rfl⟩ := form
  have hu : wp t-4 < 4 := by have := hw.2.1; omega
  have grid := GridBytes.gather (r := r) (u := wp t-4) (j := j) (g := g) H.setup hi
  have off := no_bar (a := t.1) (c := c) (b := target ((I+j)%3) i) (by unfold target; omega)
    (show z < 229376 by omega)
  obtain ⟨_,_,mem⟩ := a.occurs.member a.recd hit (a.occurs.issued rfl)
  rcases mem.piece.tile with ⟨src,_⟩|⟨bank,rfl,rfl⟩|bar|⟨bank,rfl,rfl⟩
  · exact (grid.away src).elim
  · obtain ⟨_,hq,addr⟩ := List.mem_map.mp bank
    obtain ⟨rfl,reg⟩ := box hu hg hi (List.mem_filter.mp hq).1 addr
    exact ⟨⟨rfl,v,hit⟩,hw,hj,act,hg,hi,reg,a.here _ eq.symm,tileFill he a.recd grid
      LocalBytes.map LocalBytes.map (gather_apart (by omega) hu hg hi _ _) off (mem.fromIssue rfl) hit⟩
  · exact (off bar).elim
  · obtain ⟨_,hq,addr⟩ := List.mem_map.mp bank
    obtain ⟨rfl,reg⟩ := box hu hg hi (List.mem_filter.mp hq).1 addr
    exact ⟨⟨rfl,v,hit⟩,hw,hj,act,hg,hi,reg,a.here _ eq.symm,tileFill he a.recd grid
      LocalBytes.map LocalBytes.map (gather_apart (by omega) hu hg hi _ _) off (mem.fromIssue rfl) hit⟩

theorem rope (he : (k.prog d).Executes H.runs H.X)
    (a : Actual H e t n R (rotaryBlock p I j g) tick) (hit : H.X.In e (sm c z))
    (hw : 10 ≤ wp t) (hl : t.2.val-320 < 64)
    (v : Visit k t.1 0 0 (tasks k H.runs t.1) r p I) (hj : j < tiles k r)
    (hg : g < 8) (form : Effect none R (Tree.rotaryCopy k t.1 (t.2.val-320) g s .done)) :
    Rope H c z e t n r p I j g := by
  have recd := form
  obtain ⟨_,_,_,_,rfl⟩ := form
  obtain ⟨_,_,mem⟩ := a.occurs.member a.recd hit (a.occurs.issued rfl)
  rcases mem.piece.rotary recd with ⟨hs,⟨q,hq,addr⟩,_⟩|⟨dst,rfl,rfl⟩
  · exact ((GridBytes.rope (l := t.2.val-320) H.setup hs).away
      (List.mem_map.mpr ⟨q,List.mem_range.mpr hq,addr.symm⟩)).elim
  obtain ⟨rfl,lo,_⟩ := rotary_byte hl hg dst
  exact ⟨⟨rfl,v,hit⟩,hw,hj,hl,hg,⟨lo,dst⟩,a.prior,⟨_,a.recd,rfl⟩,
    ropeFill he a.recd recd (mem.fromIssue rfl) hit⟩

end Lachesis.SparseAttention.Memory.Input
#print axioms Lachesis.SparseAttention.Memory.Input.gather
