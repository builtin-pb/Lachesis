import Kernels.DeepSeekRouter.Sync.Access
import Kernels.DeepSeekRouter.Sync.BarIndex
import Kernels.DeepSeekRouter.Producer.Entry

/-! # A one-CTA cluster cannot reach another CTA's storage

Decode both the generic and cluster windows using the cluster size.
All legal ranks in either window reduce to zero. -/

namespace Lachesis.Router.History
open Front Exec Realizable.Layout

private theorem single_home {V W : Vars} {K : Clusters} {c tid k n : Nat} {l : Loc} {w : Win}
    (single : K.shape = (1,1,1)) (load : V.locateIn K c tid w k n = some l)
    (space : W.spaceOf l = .shared ∨ W.spaceOf l = .tmem) : l.home = c := by
  have own {sp al a} (h : V.locate c tid sp al a = some l) : l.home = c := by
    obtain ⟨v,_,_,_,_,_,_,rfl⟩ := varInfo h
    cases eq : v.space <;> rw [eq] at space <;> first
      | rfl
      | (simp only [Vars.spaceOf] at space; split at space <;> simp at space)
  have one {i} (h : i < PTX.vol K.shape * PTX.ctaSharedWindow) :
      K.cta c (i / PTX.ctaSharedWindow) = c := by
    rw [single] at h
    rw [Nat.div_eq_of_lt (show i < PTX.ctaSharedWindow by simpa [PTX.vol] using h)]
    obtain ⟨g,u⟩ := K
    change u = _ at single
    subst u
    exact Clusters.cta_one _ _
  cases w with
  | generic =>
    rw [Vars.locateIn_generic] at load
    split at load
    · rename_i fit
      rw [one fit.2] at load
      exact own load
    split at load <;> exact own load
  | cluster =>
    simp only [Vars.locateIn] at load
    split at load
    · rename_i fit
      rw [one ((Nat.div_lt_iff_lt_mul (by decide : 0 < PTX.ctaSharedWindow)).mp fit)] at load
      exact own load
    contradiction
  | sp sp =>
    cases sp <;> simp only [Vars.locateIn] at load
    case tmem => split at load <;> cases load; rfl
    all_goals first | exact own load | split at load <;> first | exact own load | contradiction

variable {g : Gate} {S : Launches} {A B : Launched} (H : History g S A B)
    {t : S.Thread} {e : H.E} {i k : Nat} {a : Access Location Empty .thread} {l : Location}

include H in
private theorem located_home {w al n v}
    (ht : t.1.val = 0) (loc : S.launches[t.1].ℓ.locate S.launches[t.1].d t.2.1 t.2.2 w al n = some v)
    (space : S.launches[t.1].d.V.spaceOf v = .shared ∨ S.launches[t.1].d.V.spaceOf v = .tmem) :
    v.home = t.2.1.val := by
  have single : S.launches[t.1].ℓ.clusters.shape = (1,1,1) := (Producer.shape H ht).2.1
  have of_var (h : (S.launches[t.1].d.vars S.launches[t.1].ℓ.dyn).locateIn
      S.launches[t.1].ℓ.clusters t.2.1 t.2.2 w al n = some v) : v.home = t.2.1.val := by
    exact single_home single h space
  simp only [KLaunch.locate] at loc
  split at loc
  all_goals first
    | exact of_var loc
    | (split at loc
       · cases loc; exact of_var ‹_›
       · obtain ⟨_,_,_,_,_,rfl⟩ := allocLoc_byte loc
         rcases space with s|s <;> cases s)

theorem producer_local (ht : t.1.val = 0) (ev : H.X.ev e = .own t (t,i) k (.acc a))
    (hit : H.X.In e l) (space : H.X.space l = .shared ∨ H.X.space l = .tmem) :
    H.X.originCta e = H.X.home l := by
  obtain ⟨_,_,_,_,_,_,_,_,home,_⟩ := H.graph
  rw [originCta,ev,ctaOf_own ev,H.cta_location,home]
  rw [In,fp_own ev,Ev.fp] at hit
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hit
  obtain ⟨j,h⟩ := H.own_at ev
  obtain ⟨r,hr,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp h
  rcases PrivatePlace.record H hr st (List.mem_of_getElem? hs) a (List.mem_of_getElem? hj)
    with ⟨⟨w,_,look⟩,_⟩|⟨_,sync|⟨_,_,sync⟩|⟨_,sync⟩⟩
  · obtain ⟨al,n,hl⟩ := look _ hx
    rw [History.locate] at hl
    obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp hl
    by_cases heap : ∃ m b, v = .heap m b
    · obtain ⟨_,_,rfl⟩ := heap
      rw [Launches.byte_heap (List.getElem?_eq_getElem t.1.isLt),H.graph.space] at space
      rcases space with s|s <;> cases s
    push Not at heap
    rw [Launches.byte_own heap] at space ⊢
    rw [H.own_space t.1 heap] at space
    exact Prod.ext rfl (H.located_home ht hv space).symm
  all_goals
    rw [sync,List.mem_singleton] at hx
    subst x
    simp only [bar,meet,round_loc] at space
    rw [Launches.byte_own (by intros; simp),H.own_space t.1 (by intros; simp)] at space
    rcases space with s|s <;> cases s

end Lachesis.Router.History
