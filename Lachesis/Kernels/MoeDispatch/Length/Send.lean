import Kernels.MoeDispatch.Send.Plan

/-! # Maximum dispatch path

Each active lane visits eight destinations, issuing at most two
stores per destination. Bound this loop independently of the
pointer values.
-/

namespace Lachesis.Dispatch.Send
open Front

private theorem loop_cap (u i n : Nat) (d : Nat → VectorRead) :
    Loop.pos (nextCol u) i d n ≤ i+n*11 := by
  induction n with
  | zero => simp [Loop.pos]
  | succ n ih =>
    rw [Loop.pos,Nat.succ_mul,nextCol]
    split_ifs <;> omega

private theorem gate_cap (a : Batch) (i u m : Nat) : a.gate i u m ≤ i+215 := by
  have alloc : a.lane.allocAt i u ≤ i+64 := by
    unfold Lane.allocAt Lane.voteAt labelEnd idEnd
    split_ifs <;> omega
  have cells : a.lane.cellsAt i u ≤ i+114 := by
    unfold Lane.cellsAt Lane.mapAt allocEnd
    split_ifs <;> omega
  have route : a.lane.routeEnd i u m ≤ i+167 := by
    unfold Lane.routeEnd cellsEnd
    split_ifs <;> omega
  unfold Batch.gate sourceEnd Batch.sourceAt laneStep
  split_ifs <;> omega

private theorem trigger_cap (a : Batch) (k u n m : Nat) :
    a.triggerAt (rowAt k n) u n m ≤ 328 := by
  have sent : a.sent (rowAt k n) u m ≤ a.gate (rowAt k n) u m+5+8*11 := by
    unfold Batch.sent fanEnd
    split
    · omega
    exact loop_cap ..
  have gate := gate_cap a (rowAt k n) u m
  have start : rowAt k n ≤ 19 := by unfold rowAt gridAt entry; split_ifs <;> omega
  unfold Batch.triggerAt
  split <;> omega

private theorem finish_cap (a : Finish.Data) (i n u : Nat) : a.endStep i n u ≤ i+79 := by
  have pass : Finish.passAt i n u ≤ i+19 := by
    unfold Finish.passAt Finish.shuffleAt
    split_ifs <;> omega
  unfold Finish.Data.endStep Finish.Data.last Finish.acquireAt Finish.flagAt Finish.shuffleAt
  split_ifs <;> omega

theorem Plan.end_bound {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    {P : H.Prefix t (Router.PairSupplied (S:=S) t.1)} {j r n z u : Nat} (p : Plan P j r n z u) :
    p.endStep ≤ 407 :=
  (finish_cap p.last p.triggerAt n u).trans (Nat.add_le_add_right
    (trigger_cap p.a t.1.val u n (C.slots j)) 79)

end Lachesis.Dispatch.Send
#print axioms Lachesis.Dispatch.Send.Plan.end_bound
