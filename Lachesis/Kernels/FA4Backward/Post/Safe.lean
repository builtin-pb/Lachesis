import Kernels.FA4Backward.Post.SafeSpill

/-! # Intra-launch safety in the converters

At a shared byte, two stores coincide and the CTA handoff orders
every store before every reload. A reload cannot observe the initial
byte. Heap stores have unique owners and never overlap heap loads.
-/

namespace Lachesis.Backward.Post
open Front Setup Exec
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {S : Launches} {D : Setup S} {H : History S} {x : Grad}
    {a b : H.E} {l : Place} {t u : S.Thread}

theorem non_global (D : Setup S) (x : Grad) (ok : H.Sound)
    (k : (H.X.ctaOf b).1 = launchId x)
    (rf : H.X.rf a l b) (obj : H.X.obj b = false) (sp : H.X.space l ≠ .global) :
    H.X.wv a ≠ .leftover := by
  obtain ⟨_,rd,_,hi⟩ := H.ok.wf.rf_wf _ _ _ rf
  obtain ⟨t,who,atT⟩ := H.issuer rd.not_init
  have h : Active D x t := ⟨atT.symm.trans k⟩
  rcases h.events ok who hi with aux|shared|heap
  · exact aux.initialized D rf obj
  · obtain ⟨_,_,_,_,_,_,_,_,he⟩ := shared.source h ok rf
    simp [wv,acc?,he,Op.mapR]
  exact (sp (heap.space hi)).elim

private theorem shared_order (ok : H.Sound) (ht : Active D x t) (hu : Active D x u)
    (sa : SharedEvent H a x t l) (sb : SharedEvent H b x u l)
    (ia : H.X.In a l) (ib : H.X.In b l) (wa : H.X.Writes a) :
    H.X.AtomicWith a b ∨ H.X.Cause a b := by
  cases sa with
  | load _ _ _ _ _ _ read _ => simp [Writes,acc?,read,Op.writes] at wa
  | spill i j k z hj hk write hit =>
    cases sb with
    | load _ _ _ _ hj' hk' read hit' =>
      obtain ⟨launch,cta,_⟩ := ht.shared_match hu hj hj' hk hk' hit hit'
      exact .inr (Barrier.cause hu ok write read launch cta)
    | spill _ _ _ _ _ _ write' _ =>
      have wb : H.X.Writes b := by rw [Writes,acc?,write']; rfl
      obtain ⟨d,_,rfl⟩ := shared_mem.mp hit
      rw [ht.launch] at ia ib
      obtain rfl := shared_unique D ok wa wb (not_init_own write) (not_init_own write')
        (x:=x) ia ib
      exact .inl (MorallyStrong.of_acc write write (.inl rfl)).atomic

private theorem heap_order (ok : H.Sound) (ht : Active D x t) (hu : Active D x u)
    (ha : HeapEvent D H a t (fun b => b = .accum x) (fun b => b = .result x))
    (hb : HeapEvent D H b u (fun b => b = .accum x) (fun b => b = .result x))
    (ia : H.X.In a l) (ib : H.X.In b l) (wa : H.X.Writes a) :
    H.X.AtomicWith a b := by
  obtain ⟨_,_,_,_,_,ax,rfl,ev⟩ := ha.writer wa
  by_cases wb : H.X.Writes b
  · obtain ⟨_,_,_,_,_,_,_,ev'⟩ := hb.writer wb
    obtain ⟨_,_,rfl⟩ := ha.location ia
    obtain rfl := ht.output_unique hu ok ev ev' wa wb ia ib
    exact (MorallyStrong.of_acc ev ev (.inl rfl)).atomic
  obtain ⟨_,_,_,_,_,ay,rfl,read⟩ := hb.reader wb
  obtain ⟨o,ho,z,loc,rfl⟩ := ax.location ev ia
  obtain ⟨p,hp,_,loc',eq⟩ := ay.location read ib
  cases eq
  have same := (D.inv.fresh_byte (x:=.result x) (y:=.accum x) rfl ho hp loc loc').1
  cases same

theorem no_race (D : Setup S) (x : Grad) (ok : H.Sound)
    (ka : (H.X.ctaOf a).1 = launchId x) (kb : (H.X.ctaOf b).1 = launchId x)
    (na : ¬H.X.IsInit a) (nb : ¬H.X.IsInit b) (ia : H.X.In a l) (ib : H.X.In b l)
    (wa : H.X.Writes a) (mb : H.X.IsMemOp b) : H.X.AtomicWith a b ∨ H.X.Cause a b := by
  obtain ⟨t,first,atT⟩ := H.issuer na
  obtain ⟨u,second,atU⟩ := H.issuer nb
  have ht : Active D x t := ⟨atT.symm.trans ka⟩
  have hu : Active D x u := ⟨atU.symm.trans kb⟩
  rcases ht.events ok first ia with aux|sa|ha
  · rcases hu.events ok second ib with aux'|shared|heap
    · exact .inl (aux.atomic aux' wa mb)
    · exact (aux.not_shared shared.space).elim
    exact (aux.not_global (heap.space ib)).elim
  · rcases hu.events ok second ib with aux|sb|heap
    · exact (aux.not_shared sa.space).elim
    · exact shared_order ok ht hu sa sb ia ib wa
    cases sa.space.symm.trans (heap.space ib)
  rcases hu.events ok second ib with aux|shared|hb
  · exact (aux.not_global (ha.space ia)).elim
  · cases shared.space.symm.trans (ha.space ia)
  exact .inl (heap_order ok ht hu ha hb ia ib wa)

end Lachesis.Backward.Post
#print axioms Lachesis.Backward.Post.no_race
#print axioms Lachesis.Backward.Post.non_global
