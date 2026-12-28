import Kernels.FA4SplitContext.MatrixProgressCreditWord

/-! # When every correction lane concludes, the loader can collect all four releases -/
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
open Corr.Fix.Overlay Classical
variable {v : S.Thread} {b : σ.E}

theorem Bank.handoff (A : Bank σ t B)
    (arrived : ∀ ⦃u⦄, Lane t.2.1.val 2 u → σ.Finished u)
    (ht : v.1.val=1) (same : v.2.1.val=t.2.1.val)
    (wait : σ.Waiting v b) (test : Soft.Testing σ v b i (shared v.2.1.val 256 8) false) :
    False := by
  have fullCount : (traffic σ.H t.2.1.val 256).card=4 := by
    refine (Credit.seats A).2.mpr ?_
    intro d hd
    let l := Fin.ofNat 32 (f.ℓ.leader t.2.1.val (8+d) full)
    obtain ⟨u,hu,hx,tid⟩ := W15.at_lane σ.H A.launch (l:=256+32*d+l.val) (by omega)
    have lane : Lane t.2.1.val 2 u := ⟨hu,hx,by omega⟩
    have won : Soft.lead f u=(S.prog.env u).lane := by
      rw [Soft.lead,hx,show u.2.2.val/32=8+d by omega]
      apply Fin.ext
      change l.val=_
      rw [Tile.lane]
      omega
    have pre := Soft.finished_prefix (A.corr.active hu lane.group B (A.owner.trans hx.symm))
      (arrived lane)
    have get : (B.itinerary σ.H u)[(Credit.prior σ.H B u).length+2]?=
        some (Tile.release 5296 (shared u.2.1.val 256 8)) := by
      rw [Credit.prior_split,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
        Corr.Fix.handoff,if_pos won]
      rfl
    obtain ⟨_,_,_,i,_,_,hr,⟨out,rfl⟩,_,vis⟩ :=
      pre.entry (List.getElem?_eq_some_iff.mp get).1 get
    obtain ⟨e,E⟩ := visible_stage (k:=0) (op:=update out) (fp:=shared u.2.1.val 256 8) vis hr rfl
    exact ⟨u,lane,by omega,i,e,1,0,out,E⟩
  have used := sample wait test
  rw [same] at used
  obtain ⟨z,word,loc⟩ := A.word used
  rw [←same] at loc
  apply answered (A.round.blocked _ ht _ wait) test word loc
  rw [fullCount];rfl

end Lachesis.FA4SplitContext.Tile.Matrix.Progress
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Progress.Bank.handoff
