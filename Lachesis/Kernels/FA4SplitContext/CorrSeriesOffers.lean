import Kernels.FA4SplitContext.CorrBallot

/-! # The common warp choices throughout the rescale loop -/
namespace Lachesis.FA4SplitContext.Corr.Fix
open Front Flow Prepare Tile
open W15 (OfferAt)
open Dispatch (Location)
variable {S : Launches} {t u : S.Thread} {c : FA4SplitContext.Call}
  {p f a : Launched} {H : History c S p f a} {B : Block c}
  {xs : List (Entry Location)} {z : State} {n k r : Nat}
  {P : Combine.Path H t xs z n}

theorem slot_eq (hw : t.2.2.val/32=u.2.2.val/32) (k : Nat) :
    slot t.2.2.val k = slot u.2.2.val k := by simp [slot,hw]

theorem tensor_eq (hw : t.2.2.val/32=u.2.2.val/32) (col : Nat) :
    tensorAddr t.2.2.val col = tensorAddr u.2.2.val col := by simp [tensorAddr,hw]

theorem stage_common {F G : Factors} (hw : t.2.2.val/32=u.2.2.val/32)
    (eq : F.factor=G.factor) (k : Nat) :
    stageOffers t.2.2.val k F = stageOffers u.2.2.val k G := by
  have bits : F.need = G.need := by funext i; simp only [Factors.need,eq]
  simp only [stageOffers,slot_eq hw,Factors.mask,bits,sweepOffers,slabOffers,tensor_eq hw] <;> rfl

namespace Block
noncomputable def votesAt (H : History c S p f a) (B : Block c) (t : S.Thread) (r k : Nat) :=
  stageOffers t.2.2.val k (factors H B t r k)

noncomputable def seriesOffers (H : History c S p f a) (B : Block c) (t : S.Thread) :
    Nat → List OfferAt
  | 0 => []
  | r+1 => votesAt H B t r 0 ++ (votesAt H B t r 1 ++ seriesOffers H B t r)

theorem series_common (H : History c S p f a) (B : Block c)
    (hk : t.1.val=u.1.val) (hx : t.2.1.val=u.2.1.val)
    (hw : t.2.2.val/32=u.2.2.val/32) (r : Nat) :
    seriesOffers H B t r = seriesOffers H B u r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [seriesOffers,seriesOffers,ih]
    exact congrArg₂ List.append (stage_common hw (factors_common H B r 0 hk hx hw) 0)
      (congrArg (· ++ _) (stage_common hw (factors_common H B r 1 hk hx hw) 1))

variable (D : Playback H t xs)
include D

theorem series_offers (le : r ≤ turns c B.b B.s) :
    Covered P (cursor H B (2*(turns c B.b B.s-r)) t) (seriesOffers H B t r)
      (series t (factors H B t) r) := by
  induction r with
  | zero => exact .nil
  | succ i ih =>
    have at0 : B.roundIndex i 0 = 2*(turns c B.b B.s-(i+1)) := by unfold roundIndex; omega
    have at1 : B.roundIndex i 1 = B.roundIndex i 0+1 := rfl
    have at2 : 2*(turns c B.b B.s-i) = B.roundIndex i 1+1 := by unfold roundIndex; omega
    have first := one_offers (P:=P) (F:=factors H B t i) (u:=0) D
      (cursor H B (B.roundIndex i 0)) rfl
    have next := one_offers (P:=P) (F:=factors H B t i) (u:=1) D
      (cursor H B (B.roundIndex i 1)) rfl
    have tail := ih (by omega)
    rw [at2,advance H B t _ (by decide)] at tail
    have after := next.append tail
    rw [at1,advance H B t _ (by decide)] at after
    rw [← at0]
    exact first.append after

theorem loop_offers (B : Block c) :
    Covered P ((startup c f t (t.2.2.val/32)).length + (cue c p t B.b).length)
      (seriesOffers H B t (turns c B.b B.s)) (series t (factors H B t) (turns c B.b B.s)) := by
  have full := series_offers (P:=P) (B:=B) D (le_refl _)
  rw [Nat.sub_self,Nat.mul_zero,cursor] at full
  exact full

end Block
end Lachesis.FA4SplitContext.Corr.Fix

#print axioms Lachesis.FA4SplitContext.Corr.Fix.Block.loop_offers
