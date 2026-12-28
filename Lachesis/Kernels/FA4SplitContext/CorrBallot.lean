import Kernels.FA4SplitContext.CorrPayload
import Kernels.FA4SplitContext.CorrCursor

/-! # One ballot and the conditional read-modify-write of each row
The same argument covers both halves, including the ballot that
elects to skip all Tensor Memory traffic. -/
namespace Lachesis.FA4SplitContext.Corr.Fix
open Front Flow Prepare Tile
open W15 (OfferAt)
open Dispatch (Location)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {j k u n : Nat} {z : State}
  {xs : List (Entry Location)} {P : Combine.Path H t xs z n}

def slabOffers (tid u k : Nat) : List OfferAt :=
  let v := fun _ : Nat => tensorAddr tid (column u k)
  [(issuePC u k,v),(3581+232*u+26*(k+1),v)]

def sweepOffers (tid u : Nat) : List OfferAt :=
  let work := slabOffers tid u
  let wait := 3790+232*u
  work 0 ++ work 1 ++ work 2 ++ work 3 ++ work 4 ++ work 5 ++ work 6 ++ work 7 ++
    [(wait,fun _ => 0),(wait+1,fun _ => 0)]

def stageOffers (tid u : Nat) (F : Factors) : List OfferAt :=
  (3564+232*u,fun _ => (slot tid u).val) :: (3567+232*u,F.need) ::
    (if F.mask u = 0 then [] else sweepOffers tid u)

variable (D : Playback H t xs) (offset : S.Thread → Nat)

include D in
private theorem slab_offers (u k : Nat) (f : Nat) :
    Covered P (offset t+4+2*k) (slabOffers t.2.2.val u k)
      (slab (S.prog.env t) t.2.1.val t.2.2.val u k f ((readFactors H offset t).previous k)) :=
  .loadCells D rfl (.storeCells .nil)

include D in
theorem sweep_offers (u f : Nat) :
    Covered P (offset t+3) (sweepOffers t.2.2.val u)
      (sweep (S.prog.env t) t.2.1.val t.2.2.val u f (readFactors H offset t).previous) := by
  simp only [sweep,sweepOffers,List.append_assoc]
  refine .fence ?_
  refine (slab_offers (P:=P) D offset u 0 f).append ?_
  refine (slab_offers (P:=P) D offset u 1 f).append ?_
  refine (slab_offers (P:=P) D offset u 2 f).append ?_
  refine (slab_offers (P:=P) D offset u 3 f).append ?_
  refine (slab_offers (P:=P) D offset u 4 f).append ?_
  refine (slab_offers (P:=P) D offset u 5 f).append ?_
  refine (slab_offers (P:=P) D offset u 6 f).append ?_
  refine (slab_offers (P:=P) D offset u 7 f).append ?_
  exact .tcWait (.tcWait (.fence .nil))

include D in
theorem stage_offers (u : Nat) :
    Covered P (offset t) (stageOffers t.2.2.val u (readFactors H offset t))
      (stage (S.prog.env t) (shared t.2.1.val) t.2.1.val t.2.2.val u (readFactors H offset t)) := by
  unfold stageOffers stage
  refine .named (.scalar D (by unfold shift; omega) (readFactors_local H offset) (.exchange ?_))
  split
  · exact .nil
  exact sweep_offers D offset u _

include D in
theorem one_offers {F : Nat → Factors} (eq : F u = readFactors H offset t) :
    Covered P (offset t) (stageOffers t.2.2.val u (F u)) (one t F u) := by
  rw [one,eq]
  simpa only [List.append_nil] using
    (stage_offers (P:=P) D offset u).append (v:=[]) (ys:=signal t.2.1.val u)
      (.arrive (.arrive .nil))

end Lachesis.FA4SplitContext.Corr.Fix

#print axioms Lachesis.FA4SplitContext.Corr.Fix.one_offers
