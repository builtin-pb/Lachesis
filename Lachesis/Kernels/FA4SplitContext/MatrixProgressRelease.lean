import Kernels.FA4SplitContext.MatrixProgressBank
import Kernels.FA4SplitContext.CorrFeedEnd

/-! # Correction arrivals visible at a path boundary -/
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

namespace Bank
variable (A : Bank σ t B)
include A

theorem size : turns c B.b B.s + 1 = Soft.size B := by
  change Soft.size B - 1 + 1 = _
  have pos := (Soft.extent B σ.H.contract).1
  omega

theorem answered (hu : h<2) (hj : j ≤ turns c B.b B.s+2)
    (R : Reached σ (Lane t.2.1.val 2) (B.itinerary σ.H) lo)
    (before : ∀ ⦃v⦄, Lane t.2.1.val 2 v → ∀ i < j, B.ackAt σ.H v i h < lo v) :
    Returned σ.H t.2.1.val h j := by
  intro i hi d hd
  obtain ⟨v,hv,vx,tid⟩ := W15.at_lane σ.H A.launch (l:=256+d) (by omega)
  have lane : Lane t.2.1.val 2 v := ⟨hv,vx,by omega⟩
  have bound := hi.trans_le hj
  obtain ⟨n,le,pre⟩ := R.prefix A.active lane
  obtain ⟨_,_,P,m,r,pt,hr,⟨out,rfl⟩,_,vis⟩ :=
    pre.entry ((before lane i hi).trans_le le) (B.ack_get σ.H v bound hu)
  obtain ⟨e,E⟩ := visible_stage (k:=0) (op:=update out) (fp:=bell v.2.1.val h) vis hr rfl
  have seq := (returns lane.group hu).number bound pt
  rw [vx] at E seq
  exact ⟨e,v,m,_,lane,by omega,seq,E⟩

theorem advance_gate (hu : h<2) (hj : j< turns c B.b B.s+2)
    (scores : ∀ i < Soft.size B, i ≤ j → ∃ e, Soft.Feed.Commit σ.H t.2.1.val h i e)
    (R : Reached σ (Lane t.2.1.val 2) (B.itinerary σ.H) (fun v => B.slotAt σ.H v j h)) :
    Reached σ (Lane t.2.1.val 2) (B.itinerary σ.H) (fun v => B.slotAt σ.H v j h+1) := by
  have len := A.size
  refine gate A.soft A.corr A.launch A.active hj hu (A.sent hu (by omega) scores
    (A.answered hu hj.le R ?_)) R
  intro v _ i lt
  have edge := B.ack_lt_slot σ.H v (j:=i) (by omega) hu
  rcases Nat.eq_or_lt_of_le lt with eq|sm
  · rw [←eq];exact edge
  exact edge.trans (slot_sorted hu sm hj)

theorem lower (hu : h<2) (hj : j< turns c B.b B.s+2)
    (R : Reached σ (Lane t.2.1.val 2) (B.itinerary σ.H) lo)
    (lane : Lane t.2.1.val 2 u) (before : B.lowerAt σ.H u h j < lo u) :
    ∃ e, Soft.Feed.CorrPost σ.H u h j e := by
  obtain ⟨n,le,pre⟩ := R.prefix A.active lane
  obtain ⟨pc,get⟩ := B.lower_get σ.H u hj hu
  obtain ⟨_,_,P,m,r,pt,hr,⟨out,rfl⟩,_,vis⟩ := pre.entry (before.trans_le le) get
  obtain ⟨e,E⟩ := visible_stage (k:=0) (op:=update out)
    (fp:=shared u.2.1.val (112+8*h) 8) vis hr rfl
  exact ⟨e,m,_,(Corr.Fix.Feed.numbers σ.H B u hu).number hj pt,E⟩

end Bank
end Lachesis.FA4SplitContext.Tile.Matrix.Progress
