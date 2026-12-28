import Kernels.FA4SplitContext.CorrNamedAck

/-! # Numerical order of correction handshakes -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Block
open Front Flow Prepare Tile
open Dispatch (Location)
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  (H : History c S p f a) (B : Block c) (t : S.Thread) {j u : Nat}


theorem cursor_step (i : Nat) :
    cursor H B i t+5 ≤ cursor H B (i+1) t := by
  rw [cursor]
  simp only [one,stage,List.length_append,List.length_cons,signal,List.length_nil]
  omega

theorem out_begin : outIndex H B t 0 = cursor H B (2*turns c B.b B.s) t := by
  change (B.earlyActions p f t (factors H B t)).length = _
  rw [finish H B t (r:=0) (Nat.zero_le _),Nat.sub_zero,series,List.length_nil,Nat.add_zero]

theorem out_step : outIndex H B t 0 + 8 ≤ outIndex H B t 1 := by
  rw [show outIndex H B t 1 = outIndex H B t 0 +
      (B.stageOut p.ℓ t 0 (finals H B t 0) (packed H B t 0)).length from rfl]
  apply Nat.add_le_add_left
  rw [stageOut,List.length_append]
  exact Nat.le_add_right _ _

theorem slot_lt_ack (hj : j<turns c B.b B.s+2) (hu : u<2) :
    slotAt H B t j u < ackAt H B t j u := by
  have ini := first_cursor H B t
  have base := out_begin H B t
  have pair := out_step H B t
  have one := cursor_step H B t (2*(j-1)+u)
  have two := cursor_step H B t (2*(j-1)+u+1)
  have start := cursor_step H B t 0
  change cursor H B 0 t+5 ≤ cursor H B 1 t at start
  by_cases last : j=turns c B.b B.s+1
  · rw [slotAt,if_neg (by omega),if_neg (by omega),ackAt,if_pos last]
    omega
  rw [ackAt,if_neg last,slotAt]
  by_cases init : j=0
  · subst j
    interval_cases u
    · rw [if_pos rfl,if_pos (And.intro rfl rfl)]
      omega
    · rw [if_pos rfl,if_neg (by omega)]
      split
      · rw [show 2*turns c B.b B.s=0 by omega] at base
        omega
      rw [show 2*0+1=1 from rfl]
      omega
  rw [if_neg init,if_pos (by omega),if_neg (by omega)]
  rw [show 2*(j-1)+u+1+1=2*j+u by omega] at two
  split
  · rw [show j = turns c B.b B.s by omega,show u=1 by omega] at one
    rw [show 2*(turns c B.b B.s-1)+1+1=2*turns c B.b B.s by omega] at one
    rw [show j = turns c B.b B.s by omega,show u=1 by omega]
    omega
  omega

theorem ack_lt_slot (hj : j+1<turns c B.b B.s+2) (hu : u<2) :
    ackAt H B t j u < slotAt H B t (j+1) u := by
  have ini := first_cursor H B t
  have base := out_begin H B t
  have pair := out_step H B t
  have start := cursor_step H B t 0
  rw [slotAt,if_neg (by omega),ackAt,if_neg (by omega)]
  by_cases last : j=turns c B.b B.s
  · rw [if_neg (show ¬ j+1 ≤ turns c B.b B.s by omega)]
    interval_cases u
    · rw [if_neg (show ¬(j=turns c B.b B.s ∧ 0=1) by omega)]
      rw [← last] at base
      by_cases ini' : j=0
      · rw [if_pos (by omega)]
        rw [show 2*j=0 by omega] at base
        omega
      have prev := cursor_step H B t (2*j-1)
      rw [show 2*j-1+1=2*j by omega] at prev
      rw [if_neg (by omega),Nat.add_zero]
      omega
    · rw [if_neg (by omega),if_pos (by omega)]
      omega
  rw [if_pos (show j+1 ≤ turns c B.b B.s by omega),Nat.add_sub_cancel,if_neg (show ¬(j=turns c B.b B.s ∧ u=1) by omega)]
  by_cases zero : j=0 ∧ u=0
  · rw [if_pos zero,zero.1,zero.2,show 2*0+0=0 from rfl]
    omega
  rw [if_neg zero]
  have prev := cursor_step H B t (2*j+u-1)
  rw [show 2*j+u-1+1=2*j+u by omega] at prev
  omega

end Lachesis.FA4SplitContext.Corr.Fix.Block

#print axioms Lachesis.FA4SplitContext.Corr.Fix.Block.ack_lt_slot
