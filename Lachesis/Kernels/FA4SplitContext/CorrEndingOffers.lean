import Kernels.FA4SplitContext.CorrPublishOffers
import Kernels.FA4SplitContext.CorrDistributionOffers
import Kernels.FA4SplitContext.CorrDoorOffers
import Kernels.FA4SplitContext.CorrSeriesOffers

/-! # Offers from the loop through publication and exit -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Block
open Front Flow Prepare Tile
open W15 (OfferAt)
open Dispatch (Location)
variable {S : Launches} {t u : S.Thread} {c : FA4SplitContext.Call}
  {p f a : Launched} {H : History c S p f a} {B : Block c}
  {xs : List (Entry Location)} {z : State} {n k r : Nat}
  {P : Combine.Path H t xs z n}


def halfOffers (tid k : Nat) := [statOffer tid k] ++ publishOffers tid k

theorem same_half (hw : t.2.2.val/32=u.2.2.val/32) (k : Nat) :
    halfOffers t.2.2.val k = halfOffers u.2.2.val k := by
  have eq : loadOffer t.2.2.val k = loadOffer u.2.2.val k := by
    funext i
    simp only [loadOffer,tensor_eq hw]
  simp only [halfOffers,publishOffers,statOffer,eq,slot_eq hw]

variable (V : Playback H t xs)
include V in
set_option maxRecDepth 8192 in
theorem half_offers (k : Nat) :
    Covered P (outIndex H B t k) (halfOffers t.2.2.val k)
      (B.stageOut p.ℓ t k (finals H B t k) (packed H B t k)) := by
  unfold stageOut finals packed halfOffers
  exact (stats_offers (P:=P) V k (outIndex H B t k)).append
    ((publish_offers (P:=P) V k (outIndex H B t k)).extra (distribution_offers V))

noncomputable def outputActions (H : History c S p f a) (B : Block c) (t : S.Thread) :=
  B.stageOut p.ℓ t 0 (finals H B t 0) (packed H B t 0) ++
    (B.stageOut p.ℓ t 1 (finals H B t 1) (packed H B t 1) ++
      B.logs p.ℓ t.2.2.val t.2.1.val (finals H B t))

include V in
theorem output_offers :
    Covered P (B.earlyActions p f t (factors H B t)).length
      (halfOffers t.2.2.val 0 ++ halfOffers t.2.2.val 1) (outputActions H B t) := by
  exact (half_offers (P:=P) (B:=B) V 0).append
    ((half_offers (P:=P) (B:=B) V 1).extra logs_offers)

noncomputable def picked (f : Launched) (t : S.Thread) :=
  Fin.ofNat 32 (f.ℓ.leader t.2.1.val (t.2.2.val/32) full)

theorem stop_at (eq : xs = itinerary H B t) :
    xs[(B.earlyActions p f t (factors H B t)).length+(outputActions H B t).length+
       2+(if picked f t=(S.prog.env t).lane then 1 else 0)]? =
      some (observe 5299 (shared t.2.1.val 2368 8) false) := by
  have split : B.ending p f t (finals H B t) (packed H B t) =
      outputActions H B t ++ handoff (S.prog.env t) (shared t.2.1.val) (picked f t) c.batch := by
    simp only [outputActions,ending,picked,List.append_assoc]
  rw [eq,itinerary,separate,split,← List.append_assoc,← List.length_append,Nat.add_assoc,
      ← List.getElem?_drop,List.drop_left]
  unfold handoff
  split <;> rfl

variable (F : Frame H) (D : W15.Domains H) (G : W15.Setup H) (ht : t.1.val=1)
  (live : t.2.1.val<c.tickets c.batch)

include F D G ht V live in
theorem ending_offers (eq : xs = itinerary H B t) :
    Covered P (B.earlyActions p f t (factors H B t)).length
      ((halfOffers t.2.2.val 0 ++ halfOffers t.2.2.val 1) ++ handoffOffers)
      (B.ending p f t (finals H B t) (packed H B t)) := by
  have left := output_offers (P:=P) V (B:=B)
  have right := door_offers (P:=P) F D G ht live (stop_at eq)
  simpa only [ending,outputActions,picked,List.append_assoc] using left.append right

end Lachesis.FA4SplitContext.Corr.Fix.Block

#print axioms Lachesis.FA4SplitContext.Corr.Fix.Block.ending_offers
