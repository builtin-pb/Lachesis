import Kernels.FA4SplitContext.CorrEndingOffers
import Kernels.FA4SplitContext.SoftAgree

/-! # A single offer table for the whole correction warp -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Block
open Front Flow Prepare Tile
open W15 (OfferAt)
open Dispatch (Location)
variable {S : Launches} {t u : S.Thread} {c : FA4SplitContext.Call}
  {p f a : Launched} {H : History c S p f a} {B : Block c}
  {xs : List (Entry Location)} {z : State} {n k r : Nat}
  {P : Combine.Path H t xs z n}


def schedule (w : Nat) (es : List OfferAt) : W15.Table where
  site i := if i<setupCount w then (setupTable w).site i
    else ((es[i-setupCount w]?).getD (0,fun _ => 0)).1
  value i := if i<setupCount w then (setupTable w).value i
    else ((es[i-setupCount w]?).getD (0,fun _ => 0)).2

theorem start_guide (ht : t.1.val=1) {ys : List (Entry Location)} {es : List OfferAt}
    (tail : Covered P (startup c f t (t.2.2.val/32)).length es ys) :
    Guide P (schedule (t.2.2.val/32) es) 0 0 (startup c f t (t.2.2.val/32) ++ ys) := by
  let w := t.2.2.val/32
  change Guide P (schedule w es) 0 0 (startup c f t w ++ ys)
  refine .append (Guide.startup H ht w (fun i hi => by simp only [schedule,if_pos hi,true_and])) ?_
  have first := (Tile.setup_script H ht w).total
  rw [Nat.zero_add,Nat.zero_add,show meetings (startup c f t w) = setupCount w by simpa using first]
  refine (tail _ (setupCount w) trivial ?_).1
  intro i o get
  have index : ¬setupCount w+i<setupCount w := by omega
  simp only [schedule,if_neg index,Nat.add_sub_cancel_left,get,Option.getD_some,true_and]

noncomputable def allOffers (H : History c S p f a) (B : Block c) (t : S.Thread) :=
  (cueOffers c t.2.2.val B.b ++ seriesOffers H B t (turns c B.b B.s)) ++
    ((halfOffers t.2.2.val 0 ++ halfOffers t.2.2.val 1) ++ handoffOffers)

theorem same_offers (H : History c S p f a) (B : Block c)
    (hk : t.1.val=u.1.val) (hx : t.2.1.val=u.2.1.val)
    (hw : t.2.2.val/32=u.2.2.val/32) :
    allOffers H B t = allOffers H B u := by
  simp only [allOffers,cueOffers,initialOffers,slot_eq hw,
    series_common H B hk hx hw,same_half hw]

def idleTable (c : FA4SplitContext.Call) (w : Nat) :=
  schedule w (leadOffers c ++ [(5306,fun _ => 2)])

variable (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
    (R : ∀ v : S.Thread, v.1.val=1 → Corr.Receipt H v)
    (ht : t.1.val=1)
include F D ht
theorem idle_guide :
    Guide P (idleTable c (t.2.2.val/32)) 0 0 (standby c p f t) := by
  exact start_guide ht (.script ((lead_offers F D ht).append closing_offers))

include G R in
theorem offer_table (live : t.2.1.val<c.tickets c.batch) (V : Playback H t xs)
    (eq : xs=itinerary H B t) :
    Guide P (schedule (t.2.2.val/32) (allOffers H B t)) 0 0 (itinerary H B t) := by
  rw [itinerary,trace]
  refine start_guide ht ?_
  refine .append (.append (.script (cue_offers F D R ht B.hb)) (loop_offers V B)) ?_
  rw [← List.length_append]
  exact ending_offers V F D G ht live eq

end Lachesis.FA4SplitContext.Corr.Fix.Block

#print axioms Lachesis.FA4SplitContext.Corr.Fix.Block.offer_table
