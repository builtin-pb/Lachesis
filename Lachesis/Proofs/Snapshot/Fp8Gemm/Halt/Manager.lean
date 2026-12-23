import Proofs.Snapshot.Fp8Gemm.Halt.Dispatch
import Proofs.Snapshot.Shared.Project.Stop

/-! # The exact three places a scheduling turn can stop -/
namespace Lachesis.Gemm.Halt
open Front Project Flow Scheduler Reader CLC

variable {ℓ : KLaunch} {a b c : Nat} {h : Host ℓ program a b c}
  {x : Actor} {i m : Nat} {l : Fin 32}
  {C : Stall (ℓ.prog program)}

variable {v : View h C.runs C.H} {u : Fin ℓ.nctas} (f : Halt v u)
local notation "B" => fun x => v.book (place h u x)
local notation "S" => fun l => place h u (manager l)

theorem sites (l m raw b : Nat) :
    Project.positions Request.waits b (Scheduler.request (duty l) l m raw (raw.testBit 64)) =
      [b+6,b+15,b+Journal.delayToWait l] := by
  unfold Journal.delayToWait
  cases duty l <;> cases raw.testBit 64 <;> rfl

theorem inside (hi : i ≤ (B (manager l)).last)
    (lo : begin v u l i ≤ f.stop (manager l)) (upper : f.stop (manager l) < begin v u l (i+1)) :
    C.Waiting (S l) (f.stop (manager l)) ∧
      (f.stop (manager l) = begin v u l i + 6 ∨ f.stop (manager l) = checkAt v u l i ∨
       f.stop (manager l) = (B (manager l)).wake i) := by
  obtain ⟨schedule,eq⟩ := v.schedule u l
  have top : f.stop (manager l) < begin v u l i +
      (Scheduler.round ((ℓ.prog program).env (S l)) l i ((B (manager l)).raw i)).length := by
    rw [Scheduler.length,begin,← pos_succ]
    exact upper
  obtain ⟨p,bad⟩ := (f.cursor _).position (f.actual _) (schedule.visits _ hi) lo top
  refine ⟨p,?_⟩
  simp only [sites,List.mem_cons,List.not_mem_nil,or_false] at bad
  simp only [checkAt,hi,↓reduceIte,begin]
  rw [eq]
  exact bad

theorem start (l : Fin 32) (entered : v.entry (S l) ≤ f.stop (manager l)) :
    begin v u l 0 ≤ f.stop (manager l) := by
  apply le_of_not_gt
  intro earlier
  have event := (f.cursor _).position (f.actual _) (v.schedule u l).1.beginning entered
    (show f.stop (manager l) < v.entry (S l)+8 by simpa [begin,Scheduler.pos] using earlier)
  exact List.not_mem_nil event.2

theorem past_wake (l : Fin 32) (i : Nat) :
    begin v u l i + 26 < (B (manager l)).wake i ∧
      (B (manager l)).ack i < begin v u l (i+1) := by
  refine ⟨?_,ack_earlier v u l (Nat.lt_succ_self _)⟩
  dsimp only
  rw [(v.schedule u l).2]
  simp only [Journal.controller,begin,Journal.delayToWait]
  split <;> omega

/-- No pending event after a completed acknowledgement and before
the next turn. The visits can be indexed through the drain. -/
theorem next (hi : i ≤ (B (manager l)).last)
    (sent : (B (manager l)).ack i < f.stop (manager l)) :
    begin v u l (i+1) ≤ f.stop (manager l) := by
  have wake : (B (manager l)).wake i < (B (manager l)).ack i := by
    unfold Journal.ack Journal.release; omega
  have late := (past_wake (v := v) (u := u) l i).1
  have lo : begin v u l i ≤ f.stop (manager l) := by omega
  by_contra! cut
  obtain ⟨_,eq | eq | eq⟩ := f.inside hi lo cut
  · omega
  · exact (check_before v u l hi).not_ge (by omega)
  · omega

end Lachesis.Gemm.Halt
