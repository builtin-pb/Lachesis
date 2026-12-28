import Kernels.FA4SplitContext.MatrixProgressNext
import Kernels.FA4SplitContext.SoftPosts
import Kernels.FA4SplitContext.SoftBell
import Kernels.FA4SplitContext.SoftCorrNums

/-! # Entering the two-warp barriers that carry rescale factors -/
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

def Arrival (H : History c S p f a) (t : S.Thread) (j h : Nat) :=
  ∃ e, arrives H t.2.1.val h (sub t) j (seat t) e

theorem arrival (ht : t.1.val=1) (hw : t.2.2.val/128=2)
    (hj : j< turns c B.b B.s+2) (hu : h<2)
    (pre : Prefix H t (B.itinerary H t) i) (lt : B.slotAt H t j h < i) :
    Arrival H t j h := by
  obtain ⟨_,_,P,k,r,pt,hr,hs,ok,vis⟩ := pre.entry lt (B.slot_get H t hj hu)
  obtain ⟨_,V,_,_,rfl⟩ := named_done hs ok
  rw [row_id ht] at hr vis
  obtain ⟨e,ev⟩ := visible_stage (k:=2) (op:=Soft.Link.bar (V.own 2))
    (fp:=[row t.2.1.val h (sub t)]) vis hr rfl
  exact ⟨e,t,k,_,.inr ⟨ht,rfl,hw⟩,rfl,rfl,(slots ht hw hu).number hj pt,ev⟩

theorem gap (C : Soft.Certified σ.H) (K : Corr.Fix.Certified σ.H)
    (rnd : σ.Round 1) (ht : t.1.val=1) (hw : t.2.2.val/128=2)
    (hj : j< turns c B.b B.s+2) (hu : h<2)
    (pend : Pending σ t (B.itinerary σ.H t) (B.slotAt σ.H t j h)) :
    let n := meetings ((B.itinerary σ.H t).take (B.slotAt σ.H t j h))
    W15.Joined σ.H t n ∧ (Missing σ.H t n ∨ Arrival σ.H t j h ∧
      ¬ (plan σ.H t.2.1.val h).Filled (some (sub t)) j) := by
  obtain ⟨_,_,_,_,P,i,b,wait,pt,a,get,r,hs,hr,k,l,o,ev,hit,block⟩ := pend
  have site := Option.some.inj (get.symm.trans (B.slot_get σ.H t hj hu))
  subst a
  obtain ⟨seen,miss|⟨s,v,w,_,rec_,arr,test⟩⟩ := Finish.named_wait rnd ht wait hr hs ev hit block
  · exact ⟨seen,.inl miss⟩
  rw [row_id ht] at arr test rec_
  have ar : (plan σ.H t.2.1.val h).arr (some (sub t)) j (seat t) w :=
    ⟨t,i,v.own 2,.inr ⟨ht,rfl,hw⟩,rfl,rfl,(slots ht hw hu).number hj pt,
      ⟨arr,by rw [rec_];rfl⟩⟩
  refine ⟨seen,.inr ⟨⟨w,ar⟩,?_⟩⟩
  have rule := exchange_rules σ.frame C K t.2.1.val hu
  obtain ⟨z,word⟩ := rule.word _ ⟨w,.inl ⟨_,_,ar⟩⟩
  have same : ∀ l, σ.X.In b l ↔ σ.H.X.In z l := by
    intro l
    refine Iff.trans ?_ (word.arr _ ⟨_,_,ar⟩ l)
    change l ∈ σ.X.fp b ↔ l ∈ σ.H.X.fp w
    rw [fp_own test,fp_own arr]
    rfl
  have phase := ((rule.good σ.H.ok w).arr ar).phase
  have value : (v.own 2).phase=j := by
    rw [Exec.rv,Exec.acc?,arr] at phase
    exact phase
  rw [←value]
  exact rule.token_halt σ.H.ok word (rnd.blocked t ht b wait) same rfl test

end Lachesis.FA4SplitContext.Tile.Matrix.Progress
