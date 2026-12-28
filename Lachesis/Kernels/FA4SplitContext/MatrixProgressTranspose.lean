import Kernels.FA4SplitContext.MatrixProgressBank

/-! # All 128 transposing lanes join after the shared stores -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Progress
open Front Flow Prepare Exec
open Dispatch (Location Record)
open Soft (Pulse Prefix Missing)
open Soft.Link (Lane)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {σ : Stall c S p f a} {t u : S.Thread}
  {xs : List (Entry Location)} {xs' : S.Thread → List (Entry Location)} {group : S.Thread → Prop}
  {i j k m n x d : Nat} {lo hi : S.Thread → Nat} {y : Entry Location}
open Corr.Fix (Block turns)
open Soft.Link
variable {B : Block c} {h : Nat}
open Corr.Fix Corr.Fix.Transpose

def Posted (H : History c S p f a) (t : S.Thread) (h : Nat) :=
  ∃ e, (Transpose.phases H).arr t.2.1.val h (t.2.2.val%128) e

theorem Bank.transpose (A : Bank σ t B) (hu : h<2)
    (R : Reached σ (Lane t.2.1.val 2) (B.itinerary σ.H) lo)
    (get : ∀ ⦃v⦄, Lane t.2.1.val 2 v →
      (B.itinerary σ.H v)[lo v]?=some (marker v h)) :
    Reached σ (Lane t.2.1.val 2) (B.itinerary σ.H) (fun v => lo v+1) := by
  refine R.bar A.active (pc:=done h+3) (id:=fun _ => 1) (n:=128)
    (post:=fun v => Posted σ.H v h)
    (full_:=(Transpose.phases σ.H).Filled t.2.1.val h) (fun _ hv => get hv) ?_ ?_ ?_
  · intro v j lane lt pre
    obtain ⟨_,_,P,i,r,pt,hr,hs,ok,vis⟩ := pre.entry lt (get lane)
    obtain ⟨s,V,pc,_,rfl⟩ := named_done hs ok
    have site : Transpose.At σ.H v.2.1.val v h i := ⟨lane.launch,lane.group,rfl,hu,s,V,pc,hr⟩
    obtain ⟨e,ev⟩ := vis (k:=2) (j:=0) (x:=inc v.2.1.val (V.own 2))
      (by rw [site.word];rfl)
    exact ⟨e,v,i,_,site,rfl,ev⟩
  · intro v lane pend
    obtain ⟨_,_,_,_,P,i,b,wait,pt,a,g,r,hs,hr,k,l,o,ev,hit,block⟩ := pend
    have eq := Option.some.inj (g.symm.trans (get lane))
    subst a
    obtain ⟨met,miss|⟨arr,no⟩⟩ :=
      transpose_wait A.corr A.round lane.launch lane.group hu wait hr hs ev hit block
    · exact ⟨met,.inl miss⟩
    rw [lane.cta] at no
    exact ⟨met,.inr ⟨arr,no⟩⟩
  intro posted d lt
  change d<128 at lt
  obtain ⟨v,hv,vx,tid⟩ := W15.at_lane σ.H A.launch (l:=256+d) (by omega)
  obtain ⟨e,ev⟩ := posted (t:=v) ⟨hv,vx,by omega⟩
  rw [vx,show v.2.2.val%128=d by omega] at ev
  exact ⟨e,ev⟩

end Lachesis.FA4SplitContext.Tile.Matrix.Progress
