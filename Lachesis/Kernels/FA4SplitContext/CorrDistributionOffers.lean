import Kernels.FA4SplitContext.CorrPayload

/-! # The 28 unconditional and four conditional issued load positions -/
namespace Lachesis.FA4SplitContext.Corr.Fix
open Front Flow Prepare Tile
open W15 (OfferAt)
open Dispatch (Location)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {j pc n u k r v : Nat} {z : State}
  {es ys xs : List (Entry Location)} {P : Combine.Path H t xs z n}
  {O : List OfferAt} {B : Block c}

theorem Covered.extra (A : Covered P j O es) (tail : Covered P (j+es.length) [] ys) :
    Covered P j O (es ++ ys) := by
  simpa only [List.append_nil] using A.append tail

variable (D : Playback H t xs)
include D in
theorem Covered.pick (idx : k=j+60+pickIndex r v) (A : Covered P (k+1) [] es) :
    Covered P k [] (pickUp pc t.2.1.val t.2.2.val u r v (readPacked H t j) :: es) := by
  refine .twin D (by unfold pull pad; omega) ?_ ?_ A <;> rw [idx] <;> rfl

include D in
private theorem preload_offers (j u count k : Nat) :
    Covered P (j+60+k) [] ((List.range' k count).map fun i =>
      pickUp (4456+606*u+i) t.2.1.val t.2.2.val u (i%7+1) (i/7) (readPacked H t j)) := by
  induction count generalizing k with
  | zero => exact .nil
  | succ count ih =>
    rw [List.range'_succ,List.map_cons]
    refine .pick D (by unfold pickIndex; split <;> omega) ?_
    rw [Nat.add_assoc (j+60)]
    exact ih _

include D in
theorem eager_offers (j u : Nat) :
    Covered P (j+60) [] (preloads t.2.1.val t.2.2.val u (readPacked H t j)) := by
  unfold preloads
  rw [List.range_eq_range']
  exact preload_offers D _ _ 28 0

namespace Block
variable {q : KLaunch} {words : Packed}

theorem emit_offers : Covered P j [] (B.emit q t.2.2.val u r words) :=
  .store2 (.store2 (.store2 (.store2 .nil)))

theorem later_offers : Covered P j [] (B.later q t.2.2.val u r words) := by
  unfold later
  split
  · exact emit_offers
  exact .nil

include D in
private theorem deferred_offers :
    Covered P (j+60+28) [] (deferred t.2.1.val t.2.2.val u (readPacked H t j)) :=
  .pick D rfl (.pick D rfl (.pick D rfl (.pick D rfl .nil)))

include D in
theorem first_offers :
    Covered P (j+60+28) [] (B.firstRow q t.2.1.val t.2.2.val u (readPacked H t j)) := by
  unfold firstRow
  split
  · exact Covered.extra (deferred_offers D) emit_offers
  exact .nil

include D in
theorem distribution_offers :
    Covered P (j+60) [] (B.distribution q t.2.1.val t.2.2.val u (readPacked H t j)) := by
  unfold distribution
  refine .extra (.extra (.extra (.extra (.extra (.extra (.extra (.extra (eager_offers D j u)
    ?_) later_offers) later_offers) later_offers) later_offers) later_offers) later_offers) later_offers
  rw [preloads,List.length_map,List.length_range]
  exact first_offers D

theorem log_offers {F : Final} : Covered P j [] (B.putLog q t.2.2.val u F) := by
  unfold putLog
  split
  · exact .store1 .nil
  exact .nil

theorem logs_offers {F : Nat → Final} : Covered P j [] (B.logs q t.2.2.val t.2.1.val F) :=
  .arrive (.extra log_offers log_offers)

end Block
end Lachesis.FA4SplitContext.Corr.Fix

#print axioms Lachesis.FA4SplitContext.Corr.Fix.Block.distribution_offers
