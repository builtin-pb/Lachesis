import Kernels.MoeDispatch.Send.Plan

/-! # Maximum dispatch path

Every vector visits eight possible destinations. A thread copies at
most two vectors of each of the four payloads. The three loop
bounds compose independently of the values read on the path.
-/

namespace Lachesis.Dispatch.Send
open Front

private theorem loop_cap {A : Type} {next : Nat → Nat → A → Nat}
    {i n b : Nat} {d : Nat → A} (step : ∀ k < n, ∀ j a, next k j a ≤ j+b) :
    Loop.pos next i d n ≤ i+n*b := by
  induction n with
  | zero => simp [Loop.pos]
  | succ n ih =>
    rw [Loop.pos,Nat.succ_mul,← Nat.add_assoc]
    exact (step n (Nat.lt_succ_self _) _ _).trans
      (Nat.add_le_add_right (ih (fun k h => step k (Nat.lt_succ_of_lt h))) _)

private theorem vector_cap (p u k i : Nat) (c : Copy) : c.endStep p u k i ≤ i+47 := by
  have cols : c.atCol i 8 ≤ i+3+8*5 := by
    apply loop_cap
    intro _ _ _ _
    unfold nextCol after
    split <;> omega
  unfold Copy.endStep
  split <;> omega

private theorem payload_cap (u p : Nat) (hp : p < 4) (i : Nat) (a : Transfers) :
    payloadEnd u p i a ≤ i+116 := by
  have small : width p ≤ 7168 := by rcases width_cases hp with eq|eq|eq <;> omega
  have size : iters p u ≤ 2 := by unfold iters; omega
  have end_ : tailAt u p i a ≤ start i p u + iters p u * 47 :=
    loop_cap (fun k _ j c => vector_cap p u k j c)
  unfold start at end_
  unfold payloadEnd
  split at end_ <;> omega

private theorem gate_cap (a : Batch) (i u m : Nat) : a.gate i u m ≤ i+167 := by
  have alloc : a.lane.allocAt i u ≤ i+64 := by
    unfold Lane.allocAt Lane.voteAt labelEnd idEnd
    split_ifs <;> omega
  have cells : a.lane.cellsAt i u ≤ i+114 := by
    unfold Lane.cellsAt Lane.mapAt allocEnd
    split_ifs <;> omega
  unfold Batch.gate Lane.barAt cellsEnd
  split_ifs <;> omega

private theorem trigger_cap (a : Batch) (k u n m : Nat) :
    a.triggerAt (rowAt k n) u n m ≤ 664 := by
  have sent : a.sent (rowAt k n) u m ≤ a.gate (rowAt k n) u m+1+12+4*116 :=
    loop_cap (payload_cap u)
  have gate := gate_cap a (rowAt k n) u m
  have start : rowAt k n ≤ 19 := by unfold rowAt gridAt entry; split_ifs <;> omega
  unfold Batch.triggerAt
  split <;> omega

private theorem finish_cap (a : Finish.Data) (i n u : Nat) : a.endStep i n u ≤ i+78 := by
  have pass : Finish.passAt i n u ≤ i+19 := by
    unfold Finish.passAt Finish.shuffleAt
    split_ifs <;> omega
  unfold Finish.Data.endStep Finish.Data.last Finish.acquireAt Finish.flagAt Finish.shuffleAt
  split_ifs <;> omega

theorem Plan.end_bound {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    {P : H.Prefix t (fun _ => True)} {j r n z u : Nat} (p : Plan P j r n z u) :
    p.endStep ≤ 742 :=
  (finish_cap p.last p.triggerAt n u).trans (Nat.add_le_add_right
    (trigger_cap p.a t.1.val u n (C.slots j)) 78)

end Lachesis.Dispatch.Send
#print axioms Lachesis.Dispatch.Send.Plan.end_bound
