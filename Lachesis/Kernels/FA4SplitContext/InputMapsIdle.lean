import Kernels.FA4SplitContext.InputMapsRest

/-! # Idle slots have one writer for each byte touched
All writes to an idle slot are in its elected lane. The quartet
position and the word index fix the event name, including at a cut. -/
namespace Lachesis.FA4SplitContext.Tile.Input.Maps
open Front Flow Exec Loader
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {t : S.Thread} {H : History c S p f a} {z : State} {w d : H.E}
  {l : Location} {x : Nat}

theorem not_init {r : H.E} (who : H.X.thOf r=some t) : ¬H.X.IsInit r := by
  rintro ⟨_,_,ev⟩
  simp [thOf,ev] at who

theorem slot_mem (H : History c S p f a) {j : Nat}
    (hj : j<c.bytes .maps) (loc : AtByte f.ℓ (c.base .maps+j) l) :
    j/128<c.slots ∧ l ∈ slot c p.ℓ (j/128) 0 128 := by
  obtain ⟨_,eq,rfl⟩ := loc
  have at_ : f.ℓ.allocLoc 1 (c.base .maps+j) = some (arrayLoc c p.ℓ .maps j) := by
    simpa only [KLaunch.allocLoc,H.contract.same.1] using H.array_loc .maps j hj
  cases Option.some.inj (at_.symm.trans eq)
  change j<128*c.slots at hj
  refine ⟨by omega,?_⟩
  have get := slot_get (c:=c) (p:=p) (x:=j/128) (i:=0) (n:=128) (j:=j%128) (by omega)
  rw [show 128*(j/128)+0+j%128=j by omega] at get
  exact List.mem_of_getElem? get

variable (F : Frame H) (D : W15.Domains H)
  (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t)
include F D R

private theorem editor (hx : x<c.slots) (mem : l ∈ slot c p.ℓ x 0 128)
    (idle : c.tickets c.batch ≤ x)
    (wr : H.X.Writes w) (ni : ¬H.X.IsInit w) (hit : H.X.In w l) :
    ∃ t : S.Thread, Editor S f x t ∧ ∃ j k d, H.X.ev w=.own t (t,j) k (.acc d) ∧
      MapProtect.Raw (workspace c p.ℓ x) d := by
  obtain ⟨t,j,k,d,ht,eq,hw,ev,raw⟩ := slot_writer F R hx le_rfl mem wr ni hit
  subst x
  obtain ⟨_,_,ok⟩ := idle_path F D ht hw idle
  exact ⟨t,(idle_point ok ht hw ev raw).1,j,k,d,ev,raw⟩

set_option maxHeartbeats 850000 in
theorem idle (hx : x<c.slots) (mem : l ∈ slot c p.ℓ x 0 128)
    (gone : c.tickets c.batch ≤ x)
    (wr : H.X.Writes w) (ni : ¬H.X.IsInit w) (hit : H.X.In w l) :
    ¬H.X.Reads w ∧ (∃ v, H.X.wv w=.num v) ∧
      ∀ d, H.X.Writes d → ¬H.X.IsInit d → H.X.In d l → w=d := by
  obtain ⟨t,win,_⟩ := editor F D R hx mem gone wr ni hit
  obtain rfl := win.2.1
  obtain ⟨_,P,ok⟩ := idle_path F D win.1 win.2.2.1 gone
  obtain ⟨name,inj,_,hn,_⟩ := H.graph
  have index {r : H.E} (wr : H.X.Writes r) (ni : ¬H.X.IsInit r) (hit : H.X.In r l) :
      ¬H.X.Reads r ∧ (∃ v, H.X.wv r=.num v) ∧ ∃ m<4, ∃ j,
        Combine.Point P j ((before c t).length+placeOf m) ∧ ∃ k<4,
        name r=.own t j 0 k ∧ l ∈ slot c p.ℓ t.2.1.val (8*(4*m+k)) 8 := by
    obtain ⟨u,wins,j,h,y,ev,raw⟩ := editor F D R hx mem gone wr ni hit
    obtain rfl := win.unique wins
    obtain ⟨_,m,hm,pt,hr⟩ := idle_point ok win.1 win.2.2.1 ev raw
    obtain ⟨_,k,eq,tag,at_⟩ := Prog.own_name hn ev
    cases eq
    rw [ownAt,hr,Option.bind_some] at at_
    obtain ⟨rfl,hk,eq⟩ := quartet_member at_
    rw [eq] at ev
    rw [In,fp_own ev] at hit
    simp only [Loader.put,Ev.fp,on_slot H hx (show 8*(4*m+k)+8 ≤ 128 by omega)] at hit
    exact ⟨by simp [Exec.Reads,acc?,ev,Loader.put,Op.reads],⟨_,by rw [wv,acc?,ev];rfl⟩,m,hm,j,pt,k,hk,tag,hit⟩
  obtain ⟨no,num,m,hm,j,pj,k,hk,a,ha⟩ := index wr ni hit
  refine ⟨no,num,?_⟩
  intro d wd nd hd
  obtain ⟨_,_,n,hn,q,pq,v,hv,g,hg⟩ := index wd nd hd
  have same := word_overlap hx (by omega) (by omega) ha hg H
  obtain rfl : m=n := by omega
  obtain rfl : k=v := by omega
  obtain rfl : j=q := by have := pj.order pq; have := pq.order pj; omega
  exact inj (a.trans g.symm)

end Lachesis.FA4SplitContext.Tile.Input.Maps
#print axioms Lachesis.FA4SplitContext.Tile.Input.Maps.idle
