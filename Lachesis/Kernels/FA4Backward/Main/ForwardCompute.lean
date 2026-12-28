import Kernels.FA4Backward.Main.ForwardEdges

/-! # The compute warp cannot return a credit before every lane passes its test -/

namespace Lachesis.Backward.Main.Forward
open Front Setup Script Named Load Compute

set_option maxRecDepth 16384
set_option maxHeartbeats 1300000

variable {S : Launches} {D : Setup S} {t u : S.Thread} {i k : Nat}

theorem score_edge (sw : SameWarp t u) (hw : 4 ≤ warp t ∧ warp t < 12)
    (hi : i < work D t) (k : Nat) :
    slot D t (Pulse.sAt D t (i+1)) < slot D u (Pulse.sendAt D u 72 i k) := by
  refine stat_across (j:=1) (k:=4) sw hw hi ?_ Nat.zero_lt_one ?_
  · simp only [Compute.iteration,probabilities,a1723,List.length_append,List.length_cons,List.length_nil]
    omega
  change (statBook D u).baseAt i+4 ≤ (statBook D u).baseAt i + Pulse.send D u 72 i k
  simp only [Pulse.send,a1723,List.length_append,List.length_cons,List.length_nil]
  omega

open private Compute.entry_points Compute.read_points Compute.prior_points Compute.prob_points
  Compute.notify_points from Kernels.FA4Backward.Main.ComputeAgreeTurn in
private theorem equal_prob (D : Setup S) (sw : SameWarp t u) (i : Nat) :
    ((probabilities D t i).filterMap point).length =
      ((probabilities D u i).filterMap point).length := by
  simp only [probabilities,List.filterMap_append,Compute.entry_points,Compute.read_points,
    Compute.prior_points,Compute.prob_points,Compute.notify_points,Reduce.address,readCol,writeCol,
    Final.group,sw.2.2]

theorem grad_edge (sw : SameWarp t u) (hw : 4 ≤ warp t ∧ warp t < 12)
    (hi : i < work D t) (k : Nat) :
    slot D t (Pulse.dpAt D t (i+1)) < slot D u (Pulse.sendAt D u 88 i k) := by
  refine stat_across (j:=(probabilities D t i).length+1)
    (k:=(probabilities D u i).length+4) sw hw hi ?_ ?_ ?_
  · simp only [Nat.add_sub_cancel,Compute.iteration,lowActs,a2375,List.length_append,List.length_cons,List.length_nil]
    omega
  · simp only [Nat.add_sub_cancel,Compute.iteration,List.append_assoc]
    rw [split_meter,split_meter,equal_prob D sw]
    exact Nat.add_lt_add_left (show 0 < 1 from Nat.zero_lt_one) _
  change (statBook D u).baseAt i + (_+4) ≤ (statBook D u).baseAt i + Pulse.send D u 88 i k
  simp only [Pulse.send,lowActs,a2375,List.length_append,List.length_cons,List.length_nil]
  omega

private theorem inside_turn (D : Setup S) (t : S.Thread) (i : Nat) :
    (probabilities D t i ++ lowActs t i ++ highActs t i).length+1 < (Compute.iteration D t i).length := by
  simp only [Compute.iteration,Compute.returned,a2697,List.length_append,List.length_cons,List.length_nil]
  omega

/-- Before its wait a lane has passed the points of both halves; the credit of the next turn follows one more, the wait for the stores. -/
theorem exchange_edge (sw : SameWarp t u) (hw : 4 ≤ warp t ∧ warp t < 12)
    (hi : i < work D t) (k : Nat) :
    slot D t (Pulse.dsAt D t i) < slot D u (Pulse.sendAt D u 96 i k) := by
  have low : ((lowActs t i).filterMap point).length = ((lowActs u i).filterMap point).length := rfl
  have high : ((highActs u i).filterMap point).length = 4 := by
    unfold highActs a2505 a2654 gate
    split_ifs <;> rfl
  refine stat_across (j:=Pulse.dsIndex D t i)
    (k:=(probabilities D u i ++ lowActs u i ++ highActs u i).length+1) sw hw hi ?_ ?_ ?_
  · refine le_trans ?_ (inside_turn D t i).le
    simp only [Pulse.dsIndex,highActs,List.length_append]
    omega
  · simp only [Pulse.dsIndex,Compute.iteration,List.append_assoc,List.length_append,Nat.add_assoc]
    simp only [split_meter,equal_prob D sw,low,high]
    apply Nat.add_lt_add_left
    apply Nat.add_lt_add_left
    exact Nat.lt_succ_self 4
  have lt := (statBook D u).apart (Nat.lt_succ_self i) (inside_turn D u i)
  change (statBook D u).baseAt i + (_+1) ≤ (statBook D u).baseAt (i+1) + Pulse.send D u 96 i k
  simp only [Nat.succ_eq_add_one] at lt
  omega

end Lachesis.Backward.Main.Forward
#print axioms Lachesis.Backward.Main.Forward.exchange_edge
