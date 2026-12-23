import Proofs.Snapshot.Shared.Project.Fence
import Proofs.Snapshot.Shared.Project.Issue
import Proofs.Snapshot.Fp8Gemm.CLC.Published
import Proofs.Snapshot.Shared.Protocol.Return

/-! # The issuer reclaims a slot through a restricted cluster fence -/
namespace Lachesis.Gemm.CLC
open Front Project Flow Scheduler Reader

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {u : Fin ℓ.nctas} {t : Thread ℓ} {r : Fin 4} {l : Fin 32}
  {n i j k : Nat}
variable {h : Host ℓ program a b c} (v : View h runs G) (u : Fin ℓ.nctas)
  {e f q : E} {m : Nat} {s : Fin 2}
local notation "S" => fun l => place h u (manager l)

theorem refilled (p : deposits v u r (turn s m) e) :
    ∃ q g f a b,
      reclaim v u 0 (turn s m) q ∧
      G.ev q = .own (S 0) (S 0,begin v u 0 (turn s m)+15) 1
        (.acc ⟨location ℓ u (.returns,s),.read (.strong .relaxed .cluster) (.wait (.parity a)) b⟩) ∧
      G.ev g = .own (S 0) (S 0,begin v u 0 (turn s m)+16) 0
        (.fence (.restricted (.sharedCluster true))) ∧
      G.po q g ∧ G.BasePath g f ∧ G.IssueEdge f e ∧ G.proxy e = .async ∧
      G.ctaOf e = ℓ.clusters.cta u r := by
  obtain ⟨f,raw,_,issue,out⟩ := data_event v u p
  have held := v.index.heldUnit (v.run _) p.2
  have live := v.index.record (e := e) (t := S 0) (i := begin v u 0 (turn s m)+26)
    (by rw [p.2]; rfl)
  have req := (v.schedule u 0).1.sends p.1
  obtain ⟨g,_,hg⟩ := v.index.fence held live
    (j := begin v u 0 (turn s m)+16) (by omega) req.fence
  have row := List.getElem?_eq_getElem
    (show begin v u 0 (turn s m)+15 < (runs (S 0)).length by omega)
  have root : ℓ.clusters.rank (S 0).1 = 0 := place_rank h u (manager 0)
  have bar := localWord h root (t := (S 0).2) (tag := 224) (turn s m) (by decide) (by decide)
  obtain ⟨_,b,shape⟩ := req.reuse.wait row bar
  rw [shape] at row
  have one := v.index.prior held (b := begin v u 0 (turn s m)+15) (by omega) row
    (k := 1) (v := .acc ⟨location ℓ u (.returns,s),
      .read (.strong .relaxed .cluster) (.wait (.parity (Phase.parity.odd (Scheduler.credit (turn s m))))) b⟩)
    (by simp only [location,offset,atRank,Scheduler.word,slot_turn]; rfl)
  obtain ⟨q,pos,hq,_⟩ := one
  have reach : G.CausalPo g f :=
    .of (v.index.part.events.order hg issue (.inl (by omega))) (.inl
      (by rw [Exec.tcgen05,Exec.tcgen05,hg,issue]; rfl)) (Exec.allocator_fence hg)
  refine ⟨q,g,f,_,_,⟨by have := p.1; omega,?_⟩,hq,hg,v.index.part.events.order hq hg
    (.inl (by omega)),reach.base,⟨?_,?_⟩,?_,?_⟩
  · simpa only [checkAt,ite_eq_left p.1] using pos
  · rw [Exec.obj,Exec.acc?,out]; rfl
  · rw [Exec.issueOf,out]
  · apply Exec.proxy_async (c := .tryCancel raw) out rfl (by rw [Exec.asyncOp,issue]) rfl
    intro a h
    rw [(v.at_byte h).1]
    decide
  · exact v.cta_unit (n := 15) (off := payload (turn s m)) issue out

end Lachesis.Gemm.CLC
