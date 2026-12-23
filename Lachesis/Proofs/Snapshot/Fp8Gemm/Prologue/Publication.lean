import Proofs.Snapshot.Fp8Gemm.Prologue.Path
import Proofs.Snapshot.Shared.Project.Carry
import Proofs.Snapshot.Shared.Project.Singleton

/-! # Publication to a later ordinary event or its completion -/
namespace Lachesis.Gemm.Prologue
open Front Project Flow Scheduler Reader

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {u : Fin ℓ.nctas} {t : Thread ℓ} {r : Fin 4} {l : Fin 32}
  {x y : Actor} {i j k : Nat}

  {h : Host ℓ program a b c} {v : View h runs G} {m p q r₀ w addr : Nat}
  {win : Nat → Nat → Fin 32}

open Exec

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem one_arrival : program.body.zipIdx.all (fun ((_,a),k) =>
    !(a matches .cluArrive _) || (k == 251)) := by by_reduction

variable {e z : E} {s : Thread ℓ} {ls : List Loc} {cnt : MbCount}

theorem Round.unique (path : Round v t i j m) (live : k < (runs t).length) {g o}
    (hit : program.body[((v.run t).st k).pc]? = some (g,.cluArrive o)) :
    k = i+1 := by
  have site := List.all_eq_true.mp one_arrival _ (List.mk_mem_zipIdx_iff_getElem?.mpr hit)
  have pc : ((v.run t).st k).pc = 251 := by simpa using site
  rcases lt_trichotomy k (i+1) with lt | eq | gt
  · have := path.arrive.before lt live.le
    omega
  · exact eq
  have := path.next.beyond after_arrival gt live
  omega

/-- The issue of a completion can be in a different CTA from the
initialization. It must belong to the same cluster. -/
def Uses (v : View h runs G) (u : Fin ℓ.nctas) (e : E) : Prop :=
  ∃ t : Thread ℓ, ∃ i f k ev, InCluster ℓ u t ∧
    (v.name f).record = some (t,i) ∧ 372 ≤ ((v.run t).st i).pc ∧
    G.ev f = .own t (t,i) k ev ∧
    (G.tcgen05 f = false ∨ ∃ b j l, j < i ∧ 372 ≤ ((v.run t).st j).pc ∧
      G.ev b = .own t (t,j) l (.fence .tcAfter)) ∧
    (f = e ∨ G.issueOf e = some f ∧ ¬G.Writes f)

theorem published (v : View h runs G) (elections : Warp.Elections ℓ program runs (won win))
    (usingWord : Uses v s.1 e) (obj : G.obj e)
    (make : ∀ r, r < (runs s).length → ((v.run s).st r).pc = 250 → i < r ∧
      (runs s)[i]? = some ⟨[[.acc ⟨ls,.fresh cnt⟩]],[]⟩) :
    ∃ z, v.name z = .own s i 0 0 ∧ G.ev z = .own s (s,i) 0 (.acc ⟨ls,.fresh cnt⟩) ∧
      (G.SameFp e z → G.Cause z e) := by
  obtain ⟨t,k,f,l,ev,group,stamp,late,hf,ordinary,kind⟩ := usingWord
  have part := v.index.part
  have hx := part.events
  choose pp jj mm path using round v elections
  have live := v.index.record stamp
  have past : jj t < k := (path t).acquire.passed live.le late
  obtain ⟨w,hw⟩ := (path t).doneAt (past.trans live)
  have covered : (G.obj f ∧ G.Reads f) ∨ ((∃ y, G.issueOf y = some f) ∧ ¬G.Writes f) := by
    rcases kind with rfl | ⟨hi,notwr⟩
    · exact .inl ⟨obj,obj_reads obj⟩
    exact .inr ⟨⟨_,hi⟩,notwr⟩
  obtain ⟨q,hq⟩ := part.prior hf covered (.inl past) hw
  have same : ℓ.clusters.clu s.1 = ℓ.clusters.clu t.1 := Eq.symm group
  change G.ev q = .own t (t,jj t) 2 (.acc ⟨[((ℓ.prog program).env t).round 0],
      .read (.strong .acquire .cluster) (.wait (.reached ((ℓ.prog program).env t).cluSize)) w⟩) at hq
  obtain ⟨a,o,y,ha,len,_,obs⟩ := Project.Cluster.gather (x := v.run) (m := 0) h.admits
    v.index v.issued v.admitted (fun t => pp t + 1)
    (fun u _ lt _ _ _ site => (path u).unique lt site) same hq
  have fit : pp s < (runs s).length := by change pp s+1 < _ at len; omega
  obtain ⟨prior,row⟩ := make _ fit ((path s).published.active fit).1
  have pub := (path s).release fit
  have fresh : ownAt runs s i 0 0 = some (.acc ⟨ls,.fresh cnt⟩) := by rw [ownAt,row]; rfl
  have present : G.obj a ∧ G.Reads a := by
    rw [Exec.obj,Exec.Reads,acc?,ha]
    exact ⟨rfl,rfl⟩
  obtain ⟨p,fp⟩ := part.prior ha (.inl present) (.inl (Nat.lt_succ_self _)) pub
  obtain ⟨z,hz⟩ := part.prior ha (.inl present) (.inl (prior.trans (Nat.lt_succ_self _))) fresh
  refine ⟨z,v.index.stage hz row rfl,hz,fun atWord => ?_⟩
  have init : G.IsMbarInit z := ⟨_,_,_,_,_,hz⟩
  have sync := Project.Cluster.carried hx same ha hq obs init fp
    (hx.order hz fp (.inl prior)) (hx.order fp ha (.inl (Nat.lt_succ_self _)))
  have pathTo : G.BasePath q f := by
    by_cases direct : G.tcgen05 f = false
    · exact (CausalPo.ordinary (hx.order hq hf (.inl past)) (by rw [tcgen05,hq]) direct).base
    obtain ⟨b,j,l,lt,cross,stamp⟩ := ordinary.resolve_left direct
    have before := (path t).acquire.passed (lt.le.trans live.le) cross
    have first : G.CausalPo q b := .of (hx.order hq stamp (.inl before)) (.inr (.inr (.inl (by rw [tcAfterFence,stamp]))))
    have last : G.CausalPo b f := .of (hx.order stamp hf (.inl lt)) (.inl (by
      rw [show G.tcgen05 b = true by rw [tcgen05,stamp]]
      exact (Bool.eq_true_of_not_eq_false direct).symm))
    exact first.base.trans last.base
  have base : G.BaseCause z f := sync.path pathTo
  rcases kind with rfl | ⟨hi,_⟩
  · apply base.cause _ (proxy_own hz) (proxy_own hf)
    rintro rfl
    simp [Exec.obj,acc?,hz,Op.obj,Op.mapR] at obj
  exact .inr (.inr ⟨init,obj,f,hi,base⟩)

end Lachesis.Gemm.Prologue
