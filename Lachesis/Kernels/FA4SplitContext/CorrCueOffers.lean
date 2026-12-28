import Kernels.FA4SplitContext.W15Send
import Kernels.FA4SplitContext.CorrGuide
import Kernels.FA4SplitContext.CorrCue
import Kernels.FA4SplitContext.MatrixControl

/-! # Offers from entry to the first factor -/
namespace Lachesis.FA4SplitContext.Corr.Fix
open Front Flow Prepare Tile
open W15 (OfferAt)
open Tile.Matrix (Tracks)
open Dispatch (Location)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {pc count b : Nat} {id : BarId} {halt : Bool}
  {u : List OfferAt} {es : List (Entry Location)}

def leadOffers (c : FA4SplitContext.Call) : List OfferAt :=
  (3322,fun _ => 0) :: (3323,fun _ => 2) :: (3338,endpoints c 0) ::
    (List.range 6).map (W15.round 3360 4 (c.contribution 0))

def chooseOffers (c : FA4SplitContext.Call) (b : Nat) : List OfferAt :=
  (3459,fun i => ind (i < b)) :: ((if b = 0 then [] else [(3465,scanned (c.contribution 0))]) ++
    [(3468,Tile.pairs c 0),(3469,counts c 0)])

def initialOffers (tid : Nat) : List OfferAt :=
  [(3554,fun _ => (slot tid 0).val),(3558,fun _ => (slot tid 1).val)]

def cueOffers (c : FA4SplitContext.Call) (tid b : Nat) :=
  leadOffers c ++ chooseOffers c b ++ initialOffers tid

private theorem sync (rest : Tracks H t u es) :
    Tracks H t ((pc,fun _ => id.val)::u)
      (Prepare.named (S.prog.env t) pc id count halt :: es) :=
  .one rfl (fun s a => .named s a) rest

private theorem signalAt {fp} (rest : Tracks H t u es) :
    Tracks H t u (Tile.release pc fp :: es) :=
  fun K m h => .arrive (rest K m h)

theorem closing_offers : Tracks H t [(5306,fun _ => 2)] (closing (S.prog.env t)) :=
  sync (id:=2) (fun _ _ _ => .leave)

variable (F : Frame H) (D : W15.Domains H) (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t)
  (ht : t.1.val=1)

include F D ht in
theorem lead_offers : Tracks H t (leadOffers c) (lead c p t) := by
  refine .load (W15.fixed H ht (.inr (.inl ⟨rfl,rfl⟩))) ?_
  refine .one rfl (fun s a => .adjust s a) ?_
  refine sync (id:=2) (signalAt (signalAt ?_))
  refine Tracks.append (u:=[(3338,endpoints c 0)])
    (v:=(List.range 6).map (W15.round 3360 4 (c.contribution 0))) ?_ ?_
  · intro K m get
    obtain ⟨s,a⟩ := get 0 _ rfl
    exact W15.scans F D ht (.correction t.2.2.val) s a
  exact .load (W15.fixed H ht (.inl ⟨rfl,rfl⟩)) (.swap (.swap (.swap (.swap (.swap (.swap .nil))))))

include ht in
private theorem chosen (H : History c S p f a) :
    Tracks H t (chooseOffers c b) (choices (S.prog.env t) c (params t) b) := by
  refine .swap ?_
  have tail : Tracks H t [(3468,Tile.pairs c 0),(3469,counts c 0)]
      [read 3467 (params t 18) c.splits,exchange (S.prog.env t) 3468 (Tile.pairs c 0),
        exchange (S.prog.env t) 3469 (counts c 0)] :=
    .load (W15.fixed H ht (.inr (.inr ⟨rfl,rfl⟩))) (.swap (.swap .nil))
  cases b
  · exact tail
  exact .swap tail

include F D R ht in
theorem cue_offers (hb : b<c.batch) :
    Tracks H t (cueOffers c t.2.2.val b) (cue c p t b) := by
  refine (Tracks.append (lead_offers F D ht) (chosen ht H)).append ?_
  refine .load (scale_param H ht _) ?_
  refine .load (W15.query F D ht hb.le _) ?_
  refine .load (Matrix.key F R ht hb.le _) ?_
  refine .load (W15.query F D ht hb _) ?_
  refine .load (Matrix.key F R ht hb _) ?_
  exact sync (signalAt (sync .nil))

end Lachesis.FA4SplitContext.Corr.Fix

#print axioms Lachesis.FA4SplitContext.Corr.Fix.cue_offers
