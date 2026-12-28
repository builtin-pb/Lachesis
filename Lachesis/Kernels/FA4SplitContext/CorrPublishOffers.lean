import Kernels.FA4SplitContext.CorrPayload
import Kernels.FA4SplitContext.CorrActive

/-! # Final statistics, 16 Tensor Memory loads, and the transpose barrier -/
namespace Lachesis.FA4SplitContext.Corr.Fix
open Front Flow Prepare Tile
open W15 (OfferAt)
open Dispatch (Location)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {j k u n : Nat} {z : State}
  {xs : List (Entry Location)} {P : Combine.Path H t xs z n}

def statOffer (tid u : Nat) : OfferAt := (4036+606*u,fun _ => (slot tid u).val)

def loadOffer (tid u k : Nat) : OfferAt :=
  (vecPC u k,fun _ => tensorAddr tid (cellStart u k))

def publishOffers (tid u : Nat) : List OfferAt :=
  (List.range 16).map (loadOffer tid u) ++ [(done u,fun _ => 0),(done u+3,fun _ => 1)]

variable (D : Playback H t xs)
include D

theorem stats_offers (u j : Nat) :
    Covered P j [statOffer t.2.2.val u]
      (stats (S.prog.env t) t.2.1.val t.2.2.val u (readFinal H t j)) := by
  refine .arrive (.named (id:=slot t.2.2.val u) ?_)
  refine .scalar D (by unfold shift; omega) rfl ?_
  refine .scalar D (by unfold shift; omega) rfl ?_
  exact .arrive (.wait (.fence (.fence .nil)))

private theorem transfer_offers (u j count : Nat) (k : Nat) :
    Covered P (j+8+3*k) ((List.range' k count).map (loadOffer t.2.2.val u))
      ((List.range' k count).flatMap (fun i =>
        transfer (S.prog.env t) t.2.1.val t.2.2.val u i (readFinal H t j))) := by
  induction count generalizing k with
  | zero => exact .nil
  | succ count ih =>
    rw [List.range'_succ,List.flatMap_cons,List.map_cons]
    refine .loadCells D rfl (.store4 (.store4 ?_))
    rw [show j+8+3*k+1+1+1 = j+8+3*(k+1) by omega]
    exact ih (k+1)

set_option maxRecDepth 8192 in
theorem publish_offers (u j : Nat) :
    Covered P (j+8) (publishOffers t.2.2.val u) (publish t u (readFinal H t j)) := by
  have body := transfer_offers (P:=P) D u j 16 0
  rw [← List.range_eq_range',Nat.mul_zero,Nat.add_zero] at body
  refine body.append ?_
  exact .tcWait (.fence (.fence (.named (id:=1) .nil)))

end Lachesis.FA4SplitContext.Corr.Fix

#print axioms Lachesis.FA4SplitContext.Corr.Fix.publish_offers
