import Kernels.FA4SplitContext.SoftBirth
import Kernels.FA4SplitContext.SoftActors
import Proofs.Kit.Copy

/-! # Publication at a bulk issue or an after-fence before a commit -/
namespace Lachesis.FA4SplitContext.History
open Front Exec
variable {S : Launches} {call : Call} {A B C : Launched} (H : History call S A B C) {a b : H.E} {t u : S.Thread}
    {i j k l : Nat} {x y : Ev (Option Nat × Loc)}

variable {κ : Fin S.launches.length} (G : H.Barriers κ) (ht : u.1.val = κ.val)
include G ht

theorem prior_arrival_relaxed {r : Nat} (hb : H.X.ev b = .own u (u,j) l y)
    (hk : t.1 = u.1) (hc : t.2.1.val = u.2.1.val)
    (lt : r < H.barIndex u j)
    (tb : H.X.tcgen05 b = false ∨ H.X.tcAfterFence b) :
    ∃ c, H.X.Arrives ((S.prog.env u).bar 0) 0 (S.prog.env u).ctaSize
        (Lachesis.weight (S.prog.env t)) t c ∧ H.barOrdinal c = r ∧ H.X.BasePath c b := by
  let lone : (ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host).Lone
      ((S.prog.env u).bar 0) := by rw [bar]; infer_instance
  obtain ⟨p,hp,⟨pc,m,v,hr⟩,eq⟩ := H.barIndex_before u lt
  have wait : ownAt H.runs u p 3 0 = some (.acc ⟨[(S.prog.env u).bar 0],
      .read (.strong .acquire .cta) (.wait (.past (v.own 2).phase)) (v.own 3)⟩) := by
    rw [ownAt,hr]; rfl
  obtain ⟨w,hw⟩ := H.earlier hb (.inl hp) wait
  have ar : ownAt H.runs u p 2 0 = some (.acc ⟨[(S.prog.env u).bar 0],
      .rmw (.strong (.relaxed,.release) .cta) (.bar (0,none) 0 (S.prog.env u).ctaSize
        (Lachesis.weight (S.prog.env u))) none (v.own 2)⟩) := by
    rw [ownAt,hr]; rfl
  obtain ⟨z,hz⟩ := H.earlier hw (.inr ⟨rfl,by decide⟩) ar
  have phase := (H.barWord u G ht).phase H.ok (t := u) (a := z) ⟨_,_,_,hz⟩
  have tag : (v.own 2).phase = H.barIndex u p := by
    simpa [rv,acc?,Op.rv?,barOrdinal,hz] using phase
  have hw' : H.X.WaitsOn ((S.prog.env u).bar 0) (H.barIndex u p) u w := by
    rw [← tag]
    exact ⟨_,_,_,hw⟩
  rw [eq] at hw'
  have B := H.barWord u G ht
  obtain ⟨c,arr,ord⟩ := B.arrived H.ok hw' t (by rw [H.cta_location,hc,hk])
  have sw := B.sync H.ok arr hw' ord.le
  obtain ⟨_,_,_,_,_,he⟩ := H.bar_arrival u G ht arr
  have wb : H.X.CausalPo w b := by
    rcases tb with tb|tb
    · exact CausalPo.ordinary (H.po hw hb (.inl hp)) (by simp [tcgen05,hw]) tb
    exact ⟨H.po hw hb (.inl hp),by simp [allocator,tcgen05,hw],.inr (.inr (.inl tb))⟩
  exact ⟨c,arr,ord,(sw.base (not_restrictedFence_acc he)
    (not_restrictedFence_acc hw)).trans wb.base⟩

end Lachesis.FA4SplitContext.History

namespace Lachesis.FA4SplitContext.Tile.Low
open Front Flow Prepare Exec W15
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t u : S.Thread} {i k x o : Nat} {d b : H.E}
  {y : Ev Location}

private theorem passed (F : Frame H) (ht : t.1.val=1)
    (ev : H.X.ev d = .own t (t,i) k y)
    (mark_ : y=.fence .tcAfter ∨ ∀ r, (H.runs t)[i]?=some r → r.unit ≠ []) :
    1 < H.barIndex t i := by
  obtain ⟨_,⟨P⟩⟩ := setupPath H ht
  refine afterSetup F P ht ev (lt_of_not_ge ?_)
  intro le
  obtain ⟨i',j,eq,hx⟩ := H.own ev
  have hi := (Prod.mk.inj eq).2
  subst i'
  obtain ⟨r,hr,hx⟩ := Option.bind_eq_some_iff.mp hx
  obtain ⟨st,hst,hj⟩ := Option.bind_eq_some_iff.mp hx
  obtain ⟨_,m,_,mem,shape⟩ := mark P hr (by rintro rfl; contradiction) le
  have dry := unit_free mem shape
  rcases mark_ with rfl|ne
  · exact dry.2 (List.mem_flatten.mpr ⟨st,List.mem_of_getElem? hst,List.mem_of_getElem? hj⟩)
  exact ne r hr dry.1

theorem before_issue (F : Frame H) (G : H.Barriers (secondIndex H)) (ok : slot o)
    (ht : t.1.val=1) (ev : H.X.ev d = .own t (t,i) k y)
    (mark_ : y=.fence .tcAfter ∨ ∀ r, (H.runs t)[i]?=some r → r.unit ≠ [])
    (target : H.X.tcgen05 d = false ∨ H.X.tcAfterFence d) :
    ∃ z, Initial H t.2.1.val o z ∧ H.X.BasePath z d := by
  obtain ⟨u,hk,hc,lead⟩ := leader H ht
  have hu : u.1.val = 1 := (congrArg Fin.val hk).trans ht
  have ord := passed F ht ev mark_
  obtain ⟨r,arr,tag,path⟩ := H.prior_arrival_relaxed G ht ev hk hc ord target
  obtain ⟨j,_,bar,num,_,hr⟩ := H.bar_arrival t G ht arr
  obtain ⟨_,⟨P⟩⟩ := setupPath H hu
  have tag' := second_site F P hu hr bar (num.symm.trans tag)
  obtain ⟨mem,early⟩ := mounted c ok lead
  obtain ⟨l,lt,_,_,_,hl,rfl,_⟩ := W15.earlier tag' (startup_order ..)
    (List.mem_append_left _ mem) early
  obtain ⟨b,hb⟩ := H.earlier hr (.inl lt) (k:=2) (m:=l) (n:=0) (j:=0)
    (z:=.acc ⟨shared u.2.1.val o 8,.fresh (site o).2⟩) (by rw [ownAt,hl]; rfl)
  have po := CausalPo.ordinary (H.po hb hr (.inl lt)) (by simp [tcgen05,hb]) (by simp [tcgen05,hr])
  exact ⟨b,⟨u,l,hu,hc,by rw [← hc]; exact hb⟩,po.base.trans path⟩

theorem Emission.ready (F : Frame H) (G : H.Barriers (secondIndex H)) (ok : slot o)
    (sent : Emission H x o d) : ∃ z, Initial H x o z ∧ H.X.Cause z d := by
  obtain ⟨_,t,j,i,n,tx,v,kind,ht,rfl,sig,issue,shape⟩ := sent
  have reach : ∃ z, Initial H t.2.1.val o z ∧ H.X.BasePath z i := by
    rcases shape with rfl|⟨rfl,k,lt,e,fence⟩
    · obtain ⟨_,_,r,_,hr,nonempty,seen⟩ := H.issuer sig
      rw [issue] at seen
      cases seen
      refine before_issue F G ok ht issue (.inr ?_) (.inl (by rw [tcgen05,issue]; rfl))
      intro w hw
      cases Option.some.inj (hr.symm.trans hw)
      exact nonempty
    obtain ⟨z,init,path⟩ := before_issue F G ok ht fence (.inl rfl)
      (.inr (by rw [tcAfterFence,fence]))
    have po : H.X.CausalPo e i := ⟨H.po fence issue (.inl lt),
      by rw [allocator,tcgen05,acc?,fence]; rfl, .inl (by rw [tcgen05,tcgen05,fence,issue]; rfl)⟩
    exact ⟨z,init,path.trans po.base⟩
  obtain ⟨z,init,path⟩ := reach
  refine ⟨z,init,?_⟩
  obtain ⟨_,_,_,_,ev⟩ := init
  classical
  exact Copy.init_signal ev sig rfl path

end Lachesis.FA4SplitContext.Tile.Low
#print axioms Lachesis.FA4SplitContext.Tile.Low.Emission.ready
