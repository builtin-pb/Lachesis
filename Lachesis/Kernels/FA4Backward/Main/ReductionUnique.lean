import Kernels.FA4Backward.Main.ReductionLocate

/-! # A main kernel lane, instruction and unit event per cell and label

Compare two occurrences by their physical destination bytes. The
label then fixes the same issuing lane, arguments and word index.
The control path only needs to exclude a repetition of that bulk
instruction in the issuing lane. -/

namespace Lachesis.Backward.Main.Reduction
open Front Setup

set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

variable {S : Launches} {D : Setup S} {H : History S} {t t' : S.Thread}
    {q p a k j p' a' k' j' : Nat} {y : Cell} {e e' : H.E}
    {ls : List Loc} {l l' : Loc}

theorem Strip.unique (b : Strip D t y.x q p a k)
    (b' : Strip D t' y.x q p' a' k')
    (hy : y.Valid {D.c with keys := D.c.padded .k}) (hq : q ∈ labels D.c y)
    (hj : j < k) (hj' : j' < k')
    (addr : accumulator D.c y = a+4*j) (addr' : accumulator D.c y = a'+4*j') :
    t = t' ∧ p = p' ∧ a = a' ∧ k = k' ∧ j = j' := by
  by_cases hx : y.x = .q
  · rw [Strip,ite_eq_left hx] at b b'
    obtain ⟨h,el,hw,lab,rfl,i,s,hi,hs,rfl,rfl⟩ := b
    obtain ⟨h',el',hw',lab',rfl,i',s',hi',hs',rfl,rfl⟩ := b'
    have valid : y.Valid D.c := by
      unfold Cell.Valid at hy ⊢
      rw [hx] at hy ⊢
      exact hy
    obtain ⟨_,_,uniq⟩ := Reduce.sender D valid hx hq
    have same := (uniq (t,i,s,j) ⟨h,hw,el,lab,hi,hs,hj,addr⟩).trans
      (uniq (t',i',s',j') ⟨h',hw',el',lab',hi',hs',hj',addr'⟩).symm
    simp only [Prod.mk.injEq] at same
    obtain ⟨rfl,rfl,rfl,rfl⟩ := same
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  rw [Strip,ite_eq_right hx] at b b'
  obtain ⟨h,el,lo,hi,sel,lab,rfl,s,hs,rfl,rfl⟩ := b
  obtain ⟨h',el',lo',hi',sel',lab',rfl,s',hs',rfl,rfl⟩ := b'
  obtain ⟨_,_,uniq⟩ := Final.sender D hy hx hq
  have same := (uniq (t,s,j) ⟨h,lo,hi,sel,el,lab,hs,hj,addr⟩).trans
    (uniq (t',s',j') ⟨h',lo',hi',sel',el',lab',hs',hj',addr'⟩).symm
  simp only [Prod.mk.injEq] at same
  obtain ⟨rfl,rfl,rfl⟩ := same
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem Issued.identify (b : Issued D H e)
    {name : H.E → Name S.Thread Place}
    (named : ∀ e, S.prog.evAt H.runs (name e) = some ((H.X.ev e).mapE name))
    (hy : y.Valid {D.c with keys := D.c.padded .k})
    (bytes : bytesAt D.A.ℓ (accumulator D.c y) 4 = some ls)
    (hl : l ∈ ls) (hit : H.X.In e (none,l)) (wr : H.X.Writes e) :
    ∃ q ∈ labels D.c y, H.X.ctaOf e = (1,writer D.c y q) ∧
      H.X.fp e = ls.map (none,·) ∧
      (∃ o ld v old j, H.X.ev e = .unit o (Bulk.update ld add v old j) ∧
        H.X.asyncOp o = some .bulkGroup ∧ Bulk.word ld j = ls.map (some 1,·)) ∧
      ∃ t p a k j, ∃ n : Nat, ∃ u,
        Strip D t y.x q p a k ∧ j < k ∧ accumulator D.c y = a+4*j ∧
        (H.runs t)[n]? = some (Reduce.bulk D t p a k u) ∧
        H.Present t n ∧ name e = .unit t n 0 (j+1) := by
  obtain ⟨t,n,x,q,p,a,k,u,o,s,record,own,iss⟩ := b
  obtain ⟨j,hj,pos,ev⟩ := unit_position named record own iss wr
  obtain ⟨hx,hq,owner,addr,raw,fp⟩ := s.pin hj ev hy bytes hl hit
  subst x
  have hg : ∀ l ∈ Bulk.word (D.localBytes t a (4*k)) j, H.X.space l = .global := by
    rw [raw,← s.1.launch]
    intro a ha
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
    obtain ⟨i,b,rfl⟩ := bytesAt.heap bytes hz
    exact H.heap t i b
  have ct := Bulk.cta own ev hg
  obtain ⟨_,_,_,_,_,ctas,_⟩ := H.graph
  rw [ctas] at ct
  refine ⟨q,hq,ct.trans (Prod.ext s.1.launch owner.symm),fp,
    ⟨o,_,_,_,j,ev,?_,raw⟩,t,p,a,k,j,n,u,s,hj,addr,record,⟨o,_,_,own⟩,pos⟩
  rw [Exec.asyncOp,own]

theorem Issued.unique (b : Issued D H e) (b' : Issued D H e') (once : Once D H)
    (hy : y.Valid {D.c with keys := D.c.padded .k})
    (bytes : bytesAt D.A.ℓ (accumulator D.c y) 4 = some ls)
    (hl : l ∈ ls) (hit : H.X.In e (none,l)) (wr : H.X.Writes e)
    (hl' : l' ∈ ls) (hit' : H.X.In e' (none,l')) (wr' : H.X.Writes e')
    (blockEq : H.X.ctaOf e = H.X.ctaOf e') : e = e' := by
  obtain ⟨name,inj,_,named,_⟩ := H.graph
  obtain ⟨q,hq,ct,_,_,t,p,a,k,j,n,u,s,hj,addr,hr,pe,idx⟩ :=
    b.identify named hy bytes hl hit wr
  obtain ⟨q',_,ct',_,_,t',p',a',k',j',n',u',s',hj',addr',hr',pe',idx'⟩ :=
    b'.identify named hy bytes hl' hit' wr'
  rw [ct,ct'] at blockEq
  have eq : q = q' := Collect.writer_injective D.inv.sizes y (Prod.mk.inj blockEq).2
  subst q'
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := s.unique s' hy hq hj hj' addr addr'
  obtain rfl := once s.1 hr hr' pe pe'
  exact inj (idx.trans idx'.symm)

end Lachesis.Backward.Main.Reduction
#print axioms Lachesis.Backward.Main.Reduction.Issued.identify
#print axioms Lachesis.Backward.Main.Reduction.Issued.unique
