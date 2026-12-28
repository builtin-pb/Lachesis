import Kernels.FA4SplitContext.CorrOfferTable
import Kernels.FA4SplitContext.W15CountRank

/-! # The last rendezvous of the correction warp

A lane arriving at 5306 has passed the complete sequence of load
instructions for the second half. This uses meeting ordinals and
also holds for a prefix ending on the arrival itself. -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Tensor
open Front Flow Exec Prepare
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {s z : State} {r : Record}
  {x i j k m n q pc row col : Nat} {o : Offer} {ins : Offers}
  {e w d : H.E} {y : Ev Location}

namespace Seat
open Corr.Fix
open W15 (OfferAt)

variable {B : Block c} {u : Nat}

private def Early (u : List OfferAt) : Prop :=
  ∀ o ∈ u, o.1 ≠ 5306

private theorem Early.append {l r : List OfferAt} (a : Early l) (b : Early r) : Early (l ++ r) :=
  List.forall_mem_append.mpr ⟨a,b⟩

private theorem early_cue : Early (cueOffers c x i) := by
  refine .append (.append ?_ ?_) ?_
  · change Early [(3322,_),(3323,_),(3338,_),(3360,_),(3364,_),(3368,_),(3372,_),(3376,_),(3380,_)]
    simp [Early]
  · unfold chooseOffers
    split <;> simp [Early]
  simp [Early,initialOffers]

private theorem early_votes (hu : u<2) (r : Nat) : Early (Block.votesAt H B t r u) := by
  rcases show u=0 ∨ u=1 by omega with rfl|rfl <;>
    unfold Block.votesAt stageOffers <;> split <;> simp [Early,sweepOffers,slabOffers,issuePC]

private theorem early_series : Early (Block.seriesOffers H B t n) := by
  induction n with
  | zero => simp [Early,Block.seriesOffers]
  | succ n ih =>
    rw [Block.seriesOffers]
    exact .append (early_votes (by decide) _) (.append (early_votes (by decide) _) ih)

private theorem early_half (hu : u<2) : Early (Block.halfOffers x u) := by
  refine .append ?_ (.append ?_ ?_)
  · simp only [Early,statOffer,List.forall_mem_cons,List.not_mem_nil,false_implies,
      implies_true,and_true]
    omega
  · intro o ho
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ho
    have := List.mem_range.mp hk
    change vecPC u k ≠ 5306
    unfold vecPC
    split <;> omega
  simp only [Early,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,Corr.Fix.done]
  omega

theorem at_last (id : t.2.2.val=256)
    (at_ : (Block.schedule (t.2.2.val/32) (Block.allOffers H B t)).site m=5306) :
    setupCount (t.2.2.val/32)+(Block.allOffers H B t).length ≤ m+1 := by
  let l := (cueOffers c t.2.2.val B.b ++ Block.seriesOffers H B t (turns c B.b B.s)) ++
    (Block.halfOffers t.2.2.val 0 ++ Block.halfOffers t.2.2.val 1)
  have first : Early l :=
    .append (.append early_cue early_series) (.append (early_half (by decide)) (early_half (by decide)))
  have count : setupCount (t.2.2.val/32) = 5 := by rw [id];rfl
  have eq : Block.allOffers H B t = l ++ handoffOffers := by
    rw [Block.allOffers,← List.append_assoc]
  simp only [Block.schedule,eq,count] at at_ ⊢
  split at at_
  next small =>
    rw [id] at at_
    rcases show m=0 ∨ m=1 ∨ m=2 ∨ m=3 ∨ m=4 by omega with rfl|rfl|rfl|rfl|rfl <;> cases at_
  next other =>
    rcases lt_or_ge (m-5) l.length with lt|ge
    · rw [List.getElem?_append_left lt,List.getElem?_eq_getElem lt,Option.getD_some] at at_
      exact (first _ (List.getElem_mem lt) at_).elim
    rw [List.getElem?_append_right ge] at at_
    rw [List.length_append,show handoffOffers.length=2 from rfl]
    have neq : m-5-l.length≠0 := by
      intro h
      rw [h] at at_
      cases at_
    omega

private theorem covered_count {xs ys : List (Entry Location)} {u : List OfferAt}
    {P : Combine.Path H t xs z n} (tail : Covered P i u ys) : meetings ys = u.length := by
  let K : W15.Table := {
    site := fun i => ((u[i]?).getD (0,fun _ => 0)).1
    value := fun i => ((u[i]?).getD (0,fun _ => 0)).2 }
  exact (tail K 0 trivial (by intro i o get; simp [K,get])).2

theorem length_offers (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
    (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t)
    (ht : t.1.val=1) (live : t.2.1.val<c.tickets c.batch)
    (P : Combine.Path H t (Block.itinerary H B t) z n) (V : Playback H t (Block.itinerary H B t)) :
    meetings (Block.itinerary H B t) = setupCount (t.2.2.val/32)+(Block.allOffers H B t).length := by
  have tail : Covered P (startup c f t (t.2.2.val/32)).length (Block.allOffers H B t)
      (B.script p f t (Block.factors H B t) (Block.finals H B t) (Block.packed H B t)) := by
    refine .append (.append (.script (cue_offers F D R ht B.hb)) (Block.loop_offers V B)) ?_
    rw [← List.length_append]
    exact Block.ending_offers V F D G ht live rfl
  rw [Block.itinerary,Block.trace,W15.meetings_append,covered_count tail]
  have first := (Tile.setup_script H ht (t.2.2.val/32)).total
  simpa using congrArg (·+(Block.allOffers H B t).length) first

end Seat
end Lachesis.FA4SplitContext.Tile.Matrix.Tensor
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Tensor.Seat.length_offers
