import Kernels.FA4Backward.Main.ReductionTouch

/-! # Publishing and reading each dQ vector

A bulk read follows the release by every storing lane in this
turn. Earlier releases from the same rotating address precede the
read too, including in a different query turn. -/

namespace Lachesis.Backward.Main.Reduce.Shared
open Front Setup Exec Script
open FA4Causal (sm sm_eq)
open Load (Evidence Book)

set_option maxHeartbeats 800000
set_option maxRecDepth 12000

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {m i j k n h c p s b g : Nat}
  {x y q f : H.E} {a : Act} {v : Val} {r : Record}


theorem Copy.published (r : Copy D H pos t n x) (path : Evidence D H pos)
    (hu : Active D u) (hw : warp u < 4) (cta : block u = block t)
    (hm : m < 8*work D u) (le : m ≤ n)
    (issue : H.X.ev f = .own t (t,pos t (startAt D t n+5)) 0 (.issue .bulkGroup)) :
    ∃ a v, H.X.ev a = .own u (u,pos u (leftAt D u m)) 2
      (Named.arrive (block t) 4 v) ∧ H.X.BasePath a f := by
  have src := left_gate D hw hm
  have role : warp t < 4 := by have := r.role; omega
  have dst := left_gate D role r.turn
  exact path.publishes hu r.active cta (seat hw) (seat role) src.tag dst.tag
    (by rw [src.phase,dst.phase]; omega) issue (by rw [tcgen05,issue]; rfl)
    (by unfold leftAt; omega)

theorem Copy.from_store (r : Copy D H pos t n x) (path : Evidence D H pos)
    (w : Store D H pos u m j y)
    (hx : H.X.In x (some 1,sm c p)) (hy : H.X.In y (some 1,sm c p))
    (le : m ≤ n) : H.X.Cause y x := by
  have same := (w.page hy).1.home.trans (r.page hx).home.symm
  obtain ⟨_,_,issue,read⟩ := r.event
  obtain ⟨_,_,_,spill⟩ := w.event
  obtain ⟨_,_,send,via⟩ := r.published path w.active w.role same w.turn le issue
  have lt : startAt D u m+2 < leftAt D u m := by unfold leftAt; omega
  obtain ⟨q,hq⟩ := path.prior_fixed (z:=.fence (.proxy (.sp .shared))) w.active send
    (release D w.role w.turn) lt
  have reach := (CausalPo.ordinary (H.po hq send (.inl ((path.emb w.active).mono lt)))
    (by simp [tcgen05,hq]) (by simp [tcgen05,send,Named.arrive])).base.trans via
  exact Load.Draining.to_read issue read hx w.active same spill hq
    ((path.emb w.active).mono (by have := w.half; omega)) reach

theorem Copy.cover (r : Copy D H pos t n x) (path : Evidence D H pos)
    (hx : H.X.In x (some 1,sm c p)) :
    ∃ u j y, Store D H pos u n j y ∧ H.X.In y (some 1,sm c p) := by
  obtain ⟨o,_,issue,read⟩ := r.event
  rw [In,Load.source_fp read] at hx
  obtain ⟨l,hl,hp⟩ := mem_sharedBytes.mp hx
  obtain ⟨u,⟨hu,cta,hw,word⟩,_⟩ := Reduce.owner r.active (show l/4 < 1024 by omega)
  have turn : n < 8*work D u := by rw [work_eq D cta]; exact r.turn
  obtain ⟨_,_,sent,_⟩ := r.published path hu hw cta turn le_rfl issue
  have half : l/4/512 < 2 := by omega
  have elem : l/4%4 < 4 := by omega
  have lt : startAt D u n+l/4/512 < leftAt D u n := by unfold leftAt; omega
  have before := (path.emb hu).mono lt
  obtain ⟨_,_,store,form,_⟩ := (path.emb hu).prior (i:=pos u (leftAt D u n))
    ⟨_,_,_,sent⟩ before (stores D hw turn half)
  obtain ⟨ws,rfl⟩ := form.1.1
  obtain ⟨v,hv⟩ := Load.spill_event ws u (offset u (n%8) (l/4/512)) elem
  obtain ⟨y,own⟩ := H.earlier sent (n:=0) (j:=l/4%4)
    (z:=.acc ⟨sharedBytes (block u) (offset u (n%8) (l/4/512)+l/4%4*4) 4,.write .weak v⟩)
    (.inl before) (by rw [ownAt,store]; exact hv)
  refine ⟨u,_,y,⟨hu,hw,turn,half,_,elem,v,own⟩,?_⟩
  rw [In,(fp_own own).trans (Reduction.shared_map S _ _ 4)]
  exact mem_sharedBytes.mpr ⟨l%4,by omega,by rw [cta,offset,show
    tid u*16+(source (n%8)+2048*(l/4/512))+l/4%4*4+l%4 = source (n%8)+l by omega,hp]⟩

end Lachesis.Backward.Main.Reduce.Shared
#print axioms Lachesis.Backward.Main.Reduce.Shared.Copy.cover
