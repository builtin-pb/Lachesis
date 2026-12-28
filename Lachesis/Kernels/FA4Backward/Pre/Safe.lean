import Kernels.FA4Backward.Pre.SafeEvents

/-! # Preprocessing cannot race or use uninitialized local data

Only heap inputs and argument bytes are read as numbers. A writer
to scratch cannot overlap an input even when two inputs alias.
The existing physical owner proof gives identity of two writers. -/

namespace Lachesis.Backward.Pre
open Front Setup Exec
set_option maxRecDepth 8192
set_option maxHeartbeats 850000

variable {S : Launches} {H : History S} {a b : H.E} {l : Place}

theorem non_global (D : Setup S) (ok : H.Sound) (k : (H.X.ctaOf b).1 = 0)
    (rf : H.X.rf a l b) (obj : H.X.obj b = false) (sp : H.X.space l ≠ .global) :
    H.X.wv a ≠ .leftover := by
  obtain ⟨_,rd,_,hi⟩ := H.ok.wf.rf_wf _ _ _ rf
  obtain ⟨t,who,atT⟩ := H.issuer rd.not_init
  have h : Active D t := ⟨atT.symm.trans k⟩
  rcases h.events ok who hi with aux|heap
  · exact aux.initialized D rf obj
  exact (sp (heap.space hi)).elim

theorem no_race (D : Setup S) (ok : H.Sound)
    (ka : (H.X.ctaOf a).1 = 0) (kb : (H.X.ctaOf b).1 = 0)
    (na : ¬H.X.IsInit a) (nb : ¬H.X.IsInit b) (ia : H.X.In a l) (ib : H.X.In b l)
    (wa : H.X.Writes a) (mb : H.X.IsMemOp b) : H.X.AtomicWith a b := by
  obtain ⟨t,first,atT⟩ := H.issuer na
  obtain ⟨u,second,atU⟩ := H.issuer nb
  have ht : Active D t := ⟨atT.symm.trans ka⟩
  have hu : Active D u := ⟨atU.symm.trans kb⟩
  rcases ht.events ok first ia with aux|ha
  · rcases hu.events ok second ib with aux'|heap
    · exact aux.atomic aux' wa mb
    exact (aux.not_global (heap.space ib)).elim
  rcases hu.events ok second ib with aux|hb
  · exact (aux.not_global (ha.space ia)).elim
  obtain ⟨x,_,_,_,_,ax,kind,ev⟩ := ha.writer wa
  have fresh : x.input = false := by rcases kind with rfl|rfl|rfl <;> rfl
  obtain ⟨o,ho,z,loc,rfl⟩ := ax.location ev ia
  by_cases wb : H.X.Writes b
  · obtain rfl := ht.unique hu ok first second wa wb ia ib
    exact (MorallyStrong.of_acc ev ev (.inl rfl)).atomic
  obtain ⟨y,_,_,_,_,ay,input,read⟩ := hb.reader wb
  obtain ⟨p,hp,_,loc',eq⟩ := ay.location read ib
  cases eq
  obtain ⟨rfl,_⟩ := D.inv.fresh_byte fresh ho hp loc loc'
  cases fresh.symm.trans input

end Lachesis.Backward.Pre
#print axioms Lachesis.Backward.Pre.no_race
#print axioms Lachesis.Backward.Pre.non_global
