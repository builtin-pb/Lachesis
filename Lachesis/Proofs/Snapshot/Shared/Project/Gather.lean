import Proofs.Snapshot.Shared.Project.Reunion
import Proofs.Snapshot.Shared.Project.Index

/-! # A split cluster barrier publishes local initializations -/

namespace Lachesis.Project
open Warp Flow Front

variable {ℓ : KLaunch} {d : KDecoded}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {x : ∀ t, Trace ((ℓ.prog d).env t) (runs t)}
  {t : Fin ℓ.nctas × Fin ℓ.nthreads}
  {n m c i j : Nat}

namespace Cluster
open Exec
variable {E : Type} {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  {name : E → Name (Fin ℓ.nctas × Fin ℓ.nthreads) Loc}
  {s : Fin ℓ.nctas × Fin ℓ.nthreads} {a b : E} {z : Val}

theorem gather (admits : ℓ.Admits d)
    (index : Index (ℓ.prog d) runs G name)
    (issued : ∀ t, Prog.Later ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (runs t))
    (adm : G.Admitted) (pos : Fin ℓ.nctas × Fin ℓ.nthreads → Nat)
    (atSite : ∀ y j, j < (runs y).length → ((x y).st j).clu = 2*m →
      ∀ g o, d.body[((x y).st j).pc]? = some (g,.cluArrive o) → j = pos y)
    (same : ℓ.clusters.clu s.1 = ℓ.clusters.clu t.1)
    (eb : G.ev b = .own t (t,j) 2 (.acc ⟨[((ℓ.prog d).env t).round m],
      .read (.strong .acquire .cluster) (.wait (.reached ((ℓ.prog d).env t).cluSize)) z⟩)) :
    ∃ a o v, G.ev a = .own s (s,pos s) 2 (.acc ⟨[((ℓ.prog d).env t).round m],
      .rmw (.strong (.relaxed,o) .cluster) .rendezvousArrive none v⟩) ∧
      pos s < (runs s).length ∧ G.Before a b ∧ G.Obs a b := by
  let P := ℓ.prog d
  let peers := Finset.univ.filter fun y => P.clu (P.cta y) = P.clu (P.cta t)
  let word := (P.env t).round m
  have hx := index.part.events
  have tag (e) (h : G.Arrival word e) : ∃ y ∈ peers, G.thOf e = some y ∧
      name e = .own y (pos y) 2 0 ∧ pos y < (runs y).length ∧
      ∃ o v, G.ev e = .own y (y,pos y) 2 (.acc ⟨[word],
        .rmw (.strong (.relaxed,o) .cluster) .rendezvousArrive none v⟩) := by
    obtain ⟨y,r,k,sem,v,ev⟩ := h
    obtain ⟨i,n,rfl,na,own⟩ := Prog.own_name index.atName ev
    obtain ⟨r,rec,slot⟩ := Option.bind_eq_some_iff.mp own
    rcases (x y).step rec with step | ⟨_,rfl,_⟩
    swap; · simp at slot
    have atWord := (round_record (m := m) (c := P.clu (P.cta t)) step).1
      (k := k) (j := n) slot (List.mem_singleton_self _)
    rcases atWord.2 with ⟨o,_,eq,rfl,rfl,clu,peer,g,line⟩|⟨_,_,_,bad⟩
    · have live := (List.getElem?_eq_some_iff.mp rec).1
      obtain rfl := atSite y i live clu g o line
      exact ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,peer⟩,by simp [thOf,ev],
        na,live,o,v,by cases eq; exact ev⟩
    cases bad
  have mem : s ∈ peers := Finset.mem_filter.mpr ⟨Finset.mem_univ _,same⟩
  have size : (P.env t).cluSize = peers.card := (ℓ.prog_launch d admits t).2.1
  have count : G.Counted word := counted issued hx _ _
  obtain ⟨a,arr,th,before,obs⟩ := count.reunion adm (Counted.finite hx word) peers size.ge
    (fun a ha => by obtain ⟨y,hy,atY,_⟩ := tag a ha; exact ⟨y,hy,atY⟩)
    (by
      intro e he f hf eq
      obtain ⟨y,_,ty,ny,_⟩ := tag e he
      obtain ⟨y',_,ty',ny',_⟩ := tag f hf
      obtain rfl := Option.some.inj (ty.symm.trans (eq.trans ty'))
      exact index.inj (ny.trans ny'.symm)) eb s mem
  obtain ⟨y,_,ty,_,live,o,v,ea⟩ := tag a arr
  obtain rfl := Option.some.inj (ty.symm.trans th)
  refine ⟨a,o,v,ea,live,before,obs ?_⟩
  have group : G.cluOf a = G.cluOf b := by
    have ⟨_,_,_,_,_,_,clu,_⟩ := hx
    rw [cluOf,cluOf,hx.own_cta ea,hx.own_cta eb,clu]
    exact same
  refine MorallyStrong.of_acc ea eb (.inr ⟨?_,?_⟩)
  all_goals simp [ScopeIncludes,scope?,acc?,ea,eb,Op.scope?,group]

end Cluster
end Lachesis.Project
