import Kernels.FA4SplitContext.MatrixProgressRelease

/-! # All matrix probability words through the current score -/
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

theorem ready (hu : h<2) (hj : j < Soft.size B) {w : Soft.Feed.Port} (hw : w≠.score)
    (scores : Scores σ.H t.2.1.val h (j+1))
    (R : Reached σ (Lane t.2.1.val 2) (B.itinerary σ.H)
      (fun v => B.cursor σ.H (2*j) v)) :
    (Soft.Feed.plan σ.H t.2.1.val h).Filled w j := by
  have len := A.size
  obtain ⟨G,D,run⟩ := W15.inputs σ.frame (W15.election_stall σ)
  refine Soft.Feed.ready A.soft A.corr D G A.mailbox run A.round A.launch A.owner hu hw hj
    (allocated A.round A.soft A.corr A.launch) (fun k l => scores k (by omega))
    (A.answered hu (by omega) R ?_) ?_
  · intro v lane i lt
    have step := B.ack_lt_slot σ.H v (j:=i) (by omega) hu
    rw [Block.slotAt,if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel] at step
    exact step.trans_le (B.cursor_mono σ.H v (by omega))
  intro _ v lane
  refine A.lower hu (by omega) R lane ?_
  rw [Block.lowerAt]
  by_cases first : j=0
  · rw [if_pos first,first,Nat.mul_zero]
    exact B.before_loop σ.H v hu
  rw [if_neg first,if_pos (by omega)]
  have mono := B.cursor_mono σ.H v (show 2*(j-1)+h+1 ≤ 2*j by omega)
  dsimp only at mono
  apply lt_of_lt_of_le _ mono
  have gap := B.cursor_step σ.H v (2*(j-1)+h)
  apply Nat.sub_lt _ (by decide)
  omega

end Bank
end Lachesis.FA4SplitContext.Tile.Matrix.Progress
