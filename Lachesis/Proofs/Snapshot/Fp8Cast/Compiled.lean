import Proofs.Snapshot.Fp8Cast.Script
import Proofs.Snapshot.Shared.Decode.Parse

/-! # The script is the decoded kernel's

Each leg is checked once by reduction, for the few kinds of thread it tells apart. -/

namespace Lachesis.Cast
open Front Flow Pipeline

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

local notation "code" => KDecoded.body program

private theorem opens : ([Noop.absent,.cast,.skip].all fun n => [true,false].all fun s => (openLeg n s).ok code start) = true := by
  by_reduction
private theorem readies : ([true,false].all fun l => [true,false].all fun s => (readyLeg l s).ok code (loaded s)) = true := by
  by_reduction
private theorem cast0 : (castLeg 0).ok code ready = true := by by_reduction
private theorem cast1 : (castLeg 1).ok code (due 0) = true := by by_reduction
private theorem cast2 : (castLeg 2).ok code (due 1) = true := by by_reduction
private theorem cast3 : (castLeg 3).ok code (due 2) = true := by by_reduction
private theorem turns : ([true,false].all fun l => [0,1,2].all fun q => (turnLeg l q).ok code (done q)) = true := by
  by_reduction
private theorem ends : (kinds.all fun k => k.noop != .cast || !k.scale || (endLeg k).ok code (done 3)) = true := by
  by_reduction

theorem lines : program.body.length = 1115 := by by_reduction
theorem goes_forward : forward program.body = true := by by_reduction

private theorem kind_cases : ∀ k ∈ kinds, { k with noop := .cast, scale := true } ∈ kinds := by decide

private theorem endLeg_eq (k : Kind) : endLeg { k with noop := .cast, scale := true } = endLeg k := rfl

/-- **Every thread's path is its script's.** -/
theorem compiled {k : Kind} (h : k ∈ kinds) : Script.route program.body start (legs k) = true := by
  have two (b : Bool) : b ∈ [true,false] := by cases b <;> simp
  have o := List.all_eq_true.mp (List.all_eq_true.mp opens k.noop (by cases k.noop <;> simp)) k.scale (two _)
  have r := List.all_eq_true.mp (List.all_eq_true.mp readies k.lead (two _)) k.scale (two _)
  have t := List.all_eq_true.mp (List.all_eq_true.mp turns k.lead (two _))
  have e : (endLeg k).ok code (done 3) = true := by
    have := List.all_eq_true.mp ends _ (kind_cases k h)
    rw [endLeg_eq] at this
    simpa using this
  unfold legs
  rw [Script.route,o,Bool.true_and]
  split
  · rfl
  rename_i go
  have : (openLeg k.noop k.scale).cut = loaded k.scale := by simp [openLeg,go]
  rw [this]
  simp only [Script.route,Bool.and_true,Bool.and_eq_true]
  exact ⟨r,cast0,t 0 (by simp),cast1,t 1 (by simp),cast2,t 2 (by simp),cast3,e⟩

theorem finishes (k : Kind) : (Script.last start (legs k)).line = program.body.length := by
  rw [lines]
  unfold legs
  split
  · rename_i s; simp [Script.last,openLeg,s,finish]
  · rfl

end Lachesis.Cast
