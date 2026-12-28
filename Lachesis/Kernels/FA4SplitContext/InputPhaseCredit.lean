import Kernels.FA4SplitContext.InputPhaseCommon
import Kernels.FA4SplitContext.MatrixProgressCreditArrival
import Kernels.FA4SplitContext.SoftRegion

/-! # Only the elected correction lane in each warp returns its handoff credit -/
namespace Lachesis.FA4SplitContext.Tile.Input.Window
open Front Flow Prepare Exec Classical
open Corr.Fix (Block)
open Corr.Fix.Overlay
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t u : S.Thread} {B : Block c}
  {x o j k i n m s d : Nat} {e w z : H.E} {r : Record}
variable (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
  (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t) (U : H.Units)
 (K : Corr.Fix.Certified H)
open Matrix.Progress.Credit
open Soft.Link (Lane)
variable {xs : List (Entry Location)}

theorem no_credit (path : Corr.Fix.FitsRun H t xs n) (clear : Clears xs)
    (lo : 256≤o) (hi : o<272) (h : Arrived H t i o e) : False := by
  obtain ⟨_,P,ok⟩ := path
  obtain ⟨n',tx,v,st⟩ := h
  obtain ⟨r,hr,hit⟩ := W15.Check.occurs st.event
  obtain ⟨j,y,pt,get,shape⟩ := Combine.at_point P (ok.seen st.event) hr (by rintro rfl;simp at hit)
  exact (clear _ (List.mem_of_getElem? get) shape).1 ⟨_,_,_,_,_,lo,hi,hit⟩

private theorem idle (warp : t.2.2.val/128=2) : Clears (Corr.Fix.standby c p f t) := by
  have go : Clears (Corr.Fix.lead c p t) := by
    simp only [Corr.Fix.lead,Corr.Fix.scan,Tile.loads,fetch,requestCount,Tile.rounds]
    split_ifs <;> simp (disch := decide) [Blank.arrive]
  simp [Corr.Fix.standby,Clears.setup warp,go,Corr.Fix.closing]

include F in
private theorem from_lane (h : Low.Sender H x 256 e) :
    ∃ v : S.Thread, Lane x 2 v ∧ ∃ i, Arrived H v i 256 e := by
  obtain ⟨v,i,hv,vx,m,role⟩ := origins F le_rfl (by decide) h
  exact ⟨v,⟨hv,vx,(role.resolve_right (by rintro ⟨eq,_⟩;cases eq)).2⟩,i,m⟩

include F K in
private theorem seats (owner : c.owner B.b (256*B.m) B.h B.s=x) :
    (traffic H x 256).card ≤ 4 := by
  let X := traffic H x 256
  let g (e : H.E) := ((H.X.thOf e).map (fun v => v.2.2.val/32%4)).getD 4
  have eq {v : S.Thread} {i e} (a : Arrived H v i 256 e) :
      g e=v.2.2.val/32%4 := by
    obtain ⟨_,_,_,st⟩ := a
    simp [g,thOf,st.event]
  have inj : Set.InjOn g (↑X) := by
    intro e he w hw same
    obtain ⟨v,L,i,left⟩ := from_lane F (traffic_iff.mp he)
    obtain ⟨u,A,j,right⟩ := from_lane F (traffic_iff.mp hw)
    obtain ⟨_,P,ok⟩ := K.active L.launch L.group B (owner.trans L.cta.symm)
    obtain ⟨_,Q,good⟩ := K.active A.launch A.group B (owner.trans A.cta.symm)
    have g1 := L.group
    have g2 := A.group
    rw [eq left,eq right] at same
    have warp : v.2.2.val/32 = u.2.2.val/32 := by omega
    have won : Soft.lead f v=Soft.lead f u := by rw [Soft.lead,Soft.lead,L.cta,A.cta,warp]
    have equal := congrArg Fin.val ((left.point L.group ok).1.symm.trans
      (won.trans (right.point A.group good).1))
    rw [Tile.lane,Tile.lane] at equal
    have vu := Combine.same_thread (t:=v) (u:=u) (L.launch.trans A.launch.symm)
      (L.cta.trans A.cta.symm) (by omega)
    subst u
    exact left.unique right L.group ok
  have sub : X.image g ⊆ Finset.range 4 := by
    intro d hd
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨v,_,i,a⟩ := from_lane F (traffic_iff.mp he)
    rw [eq a]
    exact Finset.mem_range.mpr (Nat.mod_lt _ (by decide))
  rw [←Finset.card_image_of_injOn inj]
  simpa using Finset.card_le_card sub

include F D G R K in
theorem credit (send : Low.Sender H x 256 e) : Valid H e := by
  obtain ⟨t,⟨ht,rfl,warp⟩,i,h⟩ := from_lane F send
  have live : t.2.1.val < c.tickets c.batch := by
    by_contra! high
    exact no_credit (K.idle ht warp high) (idle warp) le_rfl (by decide) h
  obtain ⟨B,owner⟩ := Soft.live_block H live
  refine once F D G R (by unfold Low.slot;decide) send ?_ (seats F K owner)
  intro w post
  obtain ⟨v,L,j,arr⟩ := from_lane F post
  obtain ⟨_,_,ok⟩ := K.active L.launch L.group B (owner.trans L.cta.symm)
  obtain ⟨_,_,_,st⟩ := arr.point L.group ok
  rw [wv,rv,acc?,st.event]
  rfl

end Lachesis.FA4SplitContext.Tile.Input.Window
#print axioms Lachesis.FA4SplitContext.Tile.Input.Window.credit
