import Kernels.FA4SplitContext.SoftMarks
import Kernels.FA4SplitContext.CorrNamedOrder
import Kernels.FA4SplitContext.CorrHandshakeOnly

/-! # Dynamic named and acknowledgement indices for a correction lane -/

namespace Lachesis.FA4SplitContext.Soft.Link
open Front Flow Prepare Tile
open Dispatch (Location Record)
open Corr.Fix (Block turns)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {B : Block c} {t : S.Thread} {i j u : Nat}

theorem slot_sorted (hu : u<2) (lt : i<j) (hj : j<turns c B.b B.s+2) :
    B.slotAt H t i u < B.slotAt H t j u := by
  induction j with
  | zero => omega
  | succ j ih =>
    have edge := (B.slot_lt_ack H t (j:=j) (by omega) hu).trans (B.ack_lt_slot H t hj hu)
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with rfl|small
    · exact edge
    exact (ih small (by omega)).trans edge

theorem ack_sorted (hu : u<2) (lt : i<j) (hj : j<turns c B.b B.s+2) :
    B.ackAt H t i u < B.ackAt H t j u := by
  have edge := B.ack_lt_slot H t (j:=i) (by omega) hu
  have final := B.slot_lt_ack H t hj hu
  rcases Nat.eq_or_lt_of_le lt with rfl|small
  · exact edge.trans final
  exact edge.trans ((slot_sorted hu small hj).trans final)

theorem slots (ht : t.1.val=1) (hw : t.2.2.val/128=2) (hu : u<2) :
    Numbers (B.itinerary H t) 2 [row t.2.1.val u (sub t)] (fun j => B.slotAt H t j u)
      (turns c B.b B.s+2) where
  sorted {i j} a b := slot_sorted hu a b
  placed {i} h := ⟨_,B.slot_get H t h hu,fun _ _ s a => counted ht s a⟩
  only {j x m r} h shape use := by
    obtain ⟨v,raw⟩ := bar_mark use
    exact B.handshake_only H t hw hu h shape (.named _ v raw)

theorem returns (hw : t.2.2.val/128=2) (hu : u<2) :
    Numbers (B.itinerary H t) 0 (bell t.2.1.val u) (fun j => B.ackAt H t j u)
      (turns c B.b B.s+2) where
  sorted {i j} a b := ack_sorted hu a b
  placed {i} h := by
    refine ⟨_,B.ack_get H t h hu,?_⟩
    rintro _ _ ⟨v,rfl⟩ _
    exact count_update (v:=v) rfl
  only {j x m r} h shape use := by
    obtain ⟨v,raw⟩ := update_mark use
    exact B.handshake_only H t hw hu h shape (.sent v raw)

end Lachesis.FA4SplitContext.Soft.Link

#print axioms Lachesis.FA4SplitContext.Soft.Link.slots
#print axioms Lachesis.FA4SplitContext.Soft.Link.returns
