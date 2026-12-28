import Kernels.FA4Backward.Main.GlobalEvent
import Kernels.FA4Backward.Main.ReductionCount

/-! # All updates, before and after the last instruction

The overlap test is on one mapped byte. Recover the same four
raw bytes even for a partial run and even on the padding of K and V.
This is what licenses the atomicity argument for any two writers. -/

namespace Lachesis.Backward.Main
open Front Setup Exec

variable {S : Launches} {D : Setup S} {H : History S}
  {l : Place} {e w : H.E}

namespace Reduction

theorem Issued.byte (h : Issued D H e) (wr : H.X.Writes e) (hit : H.X.In e l) :
    ∃ y : Cell, y.Valid {D.c with keys := D.c.padded .k} ∧
      ∃ ls, bytesAt D.A.ℓ (accumulator D.c y) 4 = some ls ∧
      ∃ z ∈ ls, l = (none,z) := by
  obtain ⟨_,_,_,name,_⟩ := H.graph
  obtain ⟨t,n,x,q,p,a,k,u,o,s,r,own,iss⟩ := h
  obtain ⟨j,hj,_,ev⟩ := unit_position name r own iss wr
  obtain ⟨y,_,hy,_,_,addr⟩ := s.cell hj
  obtain ⟨ls,bytes,window⟩ := s.window hj
  rw [In,(Bulk.update_mem ev).2.2,window,← s.1.launch,D.inv.mapped_bytes D.ls bytes] at hit
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hit
  exact ⟨y,hy,ls,by rw [addr]; exact bytes,z,hz,rfl⟩

theorem Issued.physical (h : Issued D H e) (wr : H.X.Writes e) (hit : H.X.In e l) :
    ∃ x : Grad, ∃ b < D.c.bytes (.accum x), ∃ z,
      D.A.ℓ.allocLoc 1 (D.c.base (.accum x)+b) = some z ∧ l = (none,z) := by
  obtain ⟨y,hy,ls,bytes,z,hz,rfl⟩ := h.byte wr hit
  obtain ⟨i,hi,loc⟩ := mapM_mem bytes _ hz
  have bound := List.mem_range.mp hi
  obtain ⟨lo,up⟩ := Layout.accumulator_range D.inv.sizes hy
  refine ⟨y.x,accumulator D.c y+i-D.c.base (.accum y.x),by omega,z,?_,rfl⟩
  rwa [Nat.add_sub_of_le (by omega)]

theorem Issued.shape (h : Issued D H e) (wr : H.X.Writes e) :
    ∃ o ld v old j, H.X.ev e = .unit o (Bulk.update ld add v old j) ∧
    ∀ l, H.X.In e l → H.X.space l = .global := by
  obtain ⟨_,_,_,name,_⟩ := H.graph
  have hh := h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,r,own,iss⟩ := h
  obtain ⟨j,_,_,ev⟩ := unit_position name r own iss wr
  refine ⟨_,_,_,_,_,ev,?_⟩
  intro l inside
  obtain ⟨_,_,_,_,_,_,rfl⟩ := hh.byte wr inside
  exact H.global _

theorem Issued.numeric (h : Issued D H e) (wr : H.X.Writes e)
    (plain : ∀ w l, H.X.rf w l e → H.X.space l = .global → (H.X.wv w).obj = false) :
    (∃ n, H.X.wv e = .num n) ∧ ∀ a ∈ H.X.acc? e, a.2.defined := by
  obtain ⟨o,ld,v,old,j,ev,glob⟩ := h.shape wr
  have rd := (Bulk.update_mem ev).1
  have nums : ∃ n, H.X.rv e = .num n := by
    rcases H.ok.wf.rv_wf e rd with ⟨obj,src,l,rf,eq⟩|⟨⟨n,hn,_⟩,_⟩
    · have no := plain src l rf (glob _ (H.ok.wf.rf_wf _ _ _ rf).2.2.2)
      exact (Bool.false_ne_true (no.symm.trans ((congrArg Val.obj eq.symm).trans obj))).elim
    exact ⟨n,hn⟩
  obtain ⟨n,hn⟩ := nums
  have oldEq : old = .num n := by simpa [rv,acc?,ev,Bulk.update,Op.rv?] using hn
  subst old
  simp [wv,acc?,ev,Bulk.update,Op.defined,Upd.eval]

end Reduction

theorem writer (D : Setup S) (ok : H.Sound) (k : (H.X.ctaOf e).1 = 1)
    (ni : ¬H.X.IsInit e) (hi : H.X.In e l) (sp : H.X.space l = .global)
    (wr : H.X.Writes e) : Reduction.Issued D H e := by
  rcases global_event D ok k ni hi sp with f|b
  · exact (f.plain wr).elim
  exact b.1

theorem no_race (D : Setup S) (ok : H.Sound)
    (ka : (H.X.ctaOf w).1 = 1) (kb : (H.X.ctaOf e).1 = 1)
    (na : ¬H.X.IsInit w) (nb : ¬H.X.IsInit e)
    (ia : H.X.In w l) (ib : H.X.In e l)
    (wa : H.X.Writes w) (sp : H.X.space l = .global) : H.X.AtomicWith w e := by
  have a := Main.writer D ok ka na ia sp wa
  obtain ⟨y,hy,ls,bytes,z,hz,rfl⟩ := a.byte wa ia
  rcases global_event D ok kb nb ib sp with feed|⟨b,wb⟩
  · obtain ⟨_,_,_,_,_,_,_,_,_,x,addr,z',kind,inside,loc,hit⟩ := feed
    obtain rfl := (Prod.mk.inj hit).2
    obtain ⟨grad,offset,size,z',mapped,eq⟩ := a.physical wa ia
    obtain rfl := (Prod.mk.inj eq).2
    have lo := inside.lo
    have hi := inside.hi
    rw [← Nat.add_sub_of_le lo] at loc
    obtain ⟨rfl,_⟩ := D.inv.fresh_byte (x:=.accum grad) (y:=x)
      (p:=addr-D.c.base x) rfl size (by omega) mapped loc
    rcases kind with c|c|c <;> cases c
  obtain ⟨_,_,_,_,_,_,_,ev,iss,raw⟩ := a.rmw hy bytes hz ia wa
  obtain ⟨_,_,_,_,_,_,_,ev',iss',raw'⟩ := b.rmw hy bytes hz ib wb
  exact Bulk.atomic ev iss ev' iss' (raw.trans raw'.symm)

end Lachesis.Backward.Main
#print axioms Lachesis.Backward.Main.no_race
#print axioms Lachesis.Backward.Main.Reduction.Issued.numeric
