import Kernels.FA4Backward.Main.ComputeValueAcquire
import Kernels.FA4Backward.Main.LifeOpen

/-! # All of the paired issuer's data effects finish before either local free

Use the last dQ commit's observation in the destination CTA. The
closing barrier requires that CTA's warp zero, so even a prefix
containing the deallocation contains this particular acknowledgment. -/

namespace Lachesis.Backward.Main.Tensor
open Front Setup Exec Forward Pulse Issuer

set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

variable {S : Launches} {D : Setup S} {H : History S} {e f : H.E} {t u : S.Thread}
  {c r d n i j k : Nat} {pos : S.Thread → Nat → Nat} {op : AsyncOp}
  {p : Product t} {slot : Option Nat}

theorem reportQ (path : Load.Evidence D H pos) (ht : Selected D t)
    (hu : Active D u) (wu : warp u < 4)
    (rank : block u = block t+j) (hj : j < 2)
    (past : H.Present u (pos u n))
    (hi : i < work D t) (lt : (reduceBook D u).baseAt i < n) :
    Report D H pos t u 144 i ((reduceBook D u).baseAt i) := by
  have up : i < work D u := by
    have eq := (Load.peer_indices D ht.even rank hj).2.2.2
    rw [work,firstTile,eq]
    exact hi
  have s := ticket144 ht.active ⟨ht.role,ht.even⟩ ht.elect hi hj
  simpa only [Nat.add_sub_cancel] using report path ht hu rank hj past s (by decide)
    (ht.query_end hi).2 (reduce_test wu up) (by simpa only [Nat.add_sub_cancel] using lt)

theorem committed_close (path : Load.Evidence D H pos) (ht : Selected D t)
    (kind : Kind D t k p slot) (rank : c = block t+j) (hj : j < 2)
    (work' : Product.Work H t (pos t (site D t k)) p.x.issue e)
    (plain : H.X.obj e = false)
    (memory : ∃ l, H.X.In e l ∧ H.X.space l = .tmem)
    (last : FreeCells D H pos c f) : H.X.BaseCause e f := by
  have even := ht.even
  obtain ⟨u,hu,cu,tidU⟩ := Life.peer (c:=c) ht.active (by omega) (by decide : 0 < 512)
  have wu : warp u < 4 := by rw [warp,tidU]; decide
  have seat : Named.Seat u 5 := ⟨by decide,Nat.zero_le _,show tid u < 416 by omega⟩
  obtain ⟨a,v,stop,late⟩ := before_free (fun _ h => path.emb h) path.proto hu seat
    (cu.symm ▸ last)
  let i := work D t-1
  have hi : i < work D t := by have := ht.active.tiles.1; unfold i; omega
  have up : i < work D u := by
    have eq := (Load.peer_indices D ht.even (cu.trans rank) hj).2.2.2
    rw [work,firstTile,eq]
    exact hi
  have release : (actions D u)[(reduceBook D u).baseAt i+5]? = some (fixed Compute.tcBefore) :=
    (reduce_exact D wu).get (i:=i) (x:=5) up rfl
  have seen := fence_before_close hu (by omega) release
  have past : H.Present u (pos u (atClose D u)) := ⟨_,_,_,stop⟩
  have post := reportQ path ht hu wu (cu.trans rank) hj past hi (by omega)
  have first : (actions D u)[(reduceBook D u).baseAt i+1]? = some Issuer.after :=
    (reduce_exact D wu).get (i:=i) (x:=1) up rfl
  obtain ⟨_,after⟩ := fence path hu past (by omega) first
  obtain ⟨_,before⟩ := fence path hu past seen release
  have done := post.ordered path work' rfl plain (ht.earlier kind) memory after (by omega)
  have via := path_plain (H.po before stop (.inl ((path.emb hu).mono seen)))
    (.inr ⟨_,_,_,before⟩) (by simp [tcgen05,stop,Named.arrive])
  exact done.path ((CausalPo.base (.of
    (H.po after before (.inl ((path.emb hu).mono (by omega))))
    (.inl (by simp [tcgen05,after,before])))).trans (via.trans late))

theorem Data.close (a : Data D H pos c r d e t n op) (path : Load.Evidence D H pos)
    (last : FreeCells D H pos c f) : H.X.BaseCause e f := by
  by_cases no : op.committed = false
  · exact a.local_close path no last
  have hw := a.work
  have plain := a.payload.1.1
  have memory := a.touch.cell D
  have h := a.active
  cases a.label with
  | multiply role even el kind _ owner _ _ =>
    obtain ⟨_,hj,eq⟩ := owner
    exact committed_close path ⟨h,even,role,el⟩ kind eq.symm hj hw plain memory last
  | read | query | final | store => exact (no rfl).elim

theorem FreeCells.grant (a : FreeCells D H pos c f) (path : Load.Evidence D H pos) :
    ∃ g, GrantCells D H pos c g ∧ H.X.BaseCause g f := by
  obtain ⟨t,h,hw,_,rfl,v,ev⟩ := a
  have lt : atGate D t < atFree D t := by
    rw [atGate,atFree,atStop,ite_eq_left hw]; omega
  obtain ⟨g,q,_,_,hg,hq,early⟩ := after_grant (fun _ ht => path.emb ht) (.inl path.runs)
    path.proto h (doorSeat hw) ⟨_,_,_,ev⟩ lt
  have via : H.X.CausalPo q f :=
    ⟨H.po hq ev (.inl ((path.emb h).mono lt)),
      by simp [allocator,tcgen05,hq,Named.waitFor],
      .inr (.inr (.inr (by simp [allocator,tcgen05,ev,acc?])))⟩
  exact ⟨g,hg,early.path via.base⟩

end Lachesis.Backward.Main.Tensor
#print axioms Lachesis.Backward.Main.Tensor.Data.close
#print axioms Lachesis.Backward.Main.Tensor.FreeCells.grant
