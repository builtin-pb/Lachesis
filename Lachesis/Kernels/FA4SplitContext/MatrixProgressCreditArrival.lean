import Kernels.FA4SplitContext.MatrixProgressCreditSource
import Kernels.FA4SplitContext.MatrixProgressCreditCorrection
import Kernels.FA4SplitContext.MatrixProgressBank

/-! # One contribution per correcting warp -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Progress.Credit
open Front Flow Prepare Tile Corr.Fix
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {σ : Stall c S p f a} {t u : S.Thread}
  {i j k m n x d h : Nat} {y : Entry Location} {B : Block c}
  {r : Record} {e w : H.E}
open Corr.Fix.Overlay Exec
open Soft.Link (Lane)

theorem Arrived.point {z} {P : Combine.Path H t (B.itinerary H t) z n}
    (arr : Arrived H t i 256 e) (warp : t.2.2.val/128=2)
    (ok : Combine.Checked P (B.itinerary H t).length) :
    Soft.lead f t=(S.prog.env t).lane ∧
    Combine.Point P i ((prior H B t).length+2) ∧
    ∃ v, Soft.Link.Stage H t i 0 (shared t.2.1.val 256 8) (Soft.Link.update v) e := by
  obtain ⟨n',tx,v,st⟩ := arr
  obtain ⟨r,hr,hit⟩ := W15.Check.occurs st.event
  obtain ⟨j,y,pt,get,shape⟩ := Combine.at_point P (ok.seen st.event) hr (by rintro rfl;simp at hit)
  obtain ⟨won,rfl,rfl⟩ := correction_only warp get shape
    ⟨_,_,_,_,_,le_rfl,by decide,hit⟩
  obtain ⟨v',rfl⟩ := shape
  have near := st.single
  simp [hr] at near
  rcases near with ⟨⟨rfl,rfl⟩,rfl⟩
  exact ⟨won,pt,_,st⟩

theorem Arrived.unique {z} {P : Combine.Path H t (B.itinerary H t) z n}
    (left : Arrived H t i 256 e) (right : Arrived H t j 256 w) (warp : t.2.2.val/128=2)
    (ok : Combine.Checked P (B.itinerary H t).length) : e=w := by
  obtain ⟨_,pi,_,si⟩ := left.point warp ok
  obtain ⟨_,pj,_,sj⟩ := right.point warp ok
  have ij : i=j := by
    rcases lt_trichotomy i j with h|h|h
    · exact (lt_irrefl _ ((pi.order pj).mp h)).elim
    · exact h
    exact (lt_irrefl _ ((pj.order pi).mp h)).elim
  subst j
  exact si.same sj

def Seat (H : History c S p f a) (x d : Nat) :=
  ∃ u : S.Thread, Lane x 2 u ∧ u.2.2.val/32%4=d ∧ ∃ i e, Arrived H u i 256 e

open Classical in
theorem seats (A : Bank σ t B) :
    (traffic σ.H t.2.1.val 256).card ≤ 4 ∧
    ((traffic σ.H t.2.1.val 256).card = 4 ↔ ∀ d < 4, Seat σ.H t.2.1.val d) := by
  let X := traffic σ.H t.2.1.val 256
  let g (e : σ.H.E) := ((σ.H.X.thOf e).map (fun v => v.2.2.val/32%4)).getD 4
  have pull {e} (he : e ∈ X) :
      ∃ v : S.Thread, Lane t.2.1.val 2 v ∧ ∃ i, Arrived σ.H v i 256 e := by
    obtain ⟨v,i,hv,vx,m,role⟩ := origins σ.frame le_rfl (by decide) (traffic_iff.mp he)
    exact ⟨v,⟨hv,vx,(role.resolve_right (by rintro ⟨eq,_⟩;cases eq)).2⟩,i,m⟩
  have eq {v : S.Thread} {i e} (a : Arrived σ.H v i 256 e) :
      g e=v.2.2.val/32%4 := by
    obtain ⟨_,_,_,st⟩ := a
    simp [g,thOf,st.event]
  have inj : Set.InjOn g (↑X) := by
    intro e he w hw same
    obtain ⟨v,L,i,left⟩ := pull he
    obtain ⟨u,R,j,right⟩ := pull hw
    obtain ⟨_,P,ok⟩ := A.corr.active L.launch L.group B (A.owner.trans L.cta.symm)
    obtain ⟨_,Q,good⟩ := A.corr.active R.launch R.group B (A.owner.trans R.cta.symm)
    have g1 := L.group
    have g2 := R.group
    rw [eq left,eq right] at same
    have warp : v.2.2.val/32 = u.2.2.val/32 := by omega
    have won : Soft.lead f v=Soft.lead f u := by rw [Soft.lead,Soft.lead,L.cta,R.cta,warp]
    have equal := congrArg Fin.val ((left.point L.group ok).1.symm.trans
      (won.trans (right.point R.group good).1))
    rw [Tile.lane,Tile.lane] at equal
    have vu := Combine.same_thread (t:=v) (u:=u) (L.launch.trans R.launch.symm)
      (L.cta.trans R.cta.symm) (by omega)
    subst u
    exact left.unique right L.group ok
  have mem (d) : d∈X.image g ↔ Seat σ.H t.2.1.val d := by
    rw [Finset.mem_image]
    constructor
    · rintro ⟨e,he,rfl⟩
      obtain ⟨v,L,i,left⟩ := pull he
      exact ⟨v,L,(eq left).symm,_,_,left⟩
    rintro ⟨v,L,rfl,i,e,m⟩
    refine ⟨e,traffic_iff.mpr ?_,eq m⟩
    obtain ⟨n,tx,w,st⟩ := m
    rw [L.cta] at st
    exact .inl ⟨v,i,n,tx,w,L.launch,L.cta,.inl (.inr (by decide)),st⟩
  rw [←Finset.card_image_of_injOn inj]
  have sub : X.image g ⊆ Finset.range 4 := by
    intro d hd
    obtain ⟨v,_,rfl,_⟩ := (mem d).mp hd
    exact Finset.mem_range.mpr (Nat.mod_lt _ (by decide))
  refine ⟨by simpa using Finset.card_le_card sub,?_⟩
  constructor
  · intro eq d hd
    have same := Finset.eq_of_subset_of_card_le sub (by rw [Finset.card_range];exact eq.ge)
    exact (mem d).mp (by rw [same];exact Finset.mem_range.mpr hd)
  intro all
  have same : X.image g=Finset.range 4 := Finset.Subset.antisymm sub
    (fun d hd => (mem d).mpr (all d (Finset.mem_range.mp hd)))
  rw [same,Finset.card_range]

end Lachesis.FA4SplitContext.Tile.Matrix.Progress.Credit
