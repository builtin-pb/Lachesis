import Kernels.FA4Backward.Main.PortUnit
import Kernels.FA4Backward.Main.PortCopy

/-! # Ordinary operations in the role programs -/

namespace Lachesis.Backward.Main.Port
open Front Setup Script
open AllReduce (readVec writeVec)

set_option maxRecDepth 12000
set_option maxHeartbeats 800000

variable {S : Launches} {D : Setup S} {t : S.Thread} {r : Record}
  {pc m p c lo tx : Nat} {ps : Nat → Prop} {u : Told} {sc : Scope} {odd : Bool} {wr : Wr}

theorem signal (hp : ps p) : Good ps lo (signalRecord (sharedBytes c p 8) sc wr tx u) := by
  refine ⟨?_,by simp [signalRecord]⟩
  intro st hs e he
  obtain rfl := List.mem_singleton.mp hs
  obtain rfl := List.mem_singleton.mp he
  exact barrier hp

theorem poll {rd : Rd} (hp : ps p) : Good ps lo (pollRecord (sharedBytes c p 8) sc odd u rd) := by
  refine ⟨?_,by simp [pollRecord]⟩
  intro st hs
  simp only [pollRecord,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl
  all_goals
    intro e he
    obtain rfl := List.mem_singleton.mp he
    exact barrier hp

theorem report (hp : ps p) : Good ps lo (reported t p u) := by
  refine ⟨by simp [reported,own,Ev.fp,check],?_⟩
  intro st hs
  simp only [reported,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl
  all_goals
    intro e he
    obtain rfl := List.mem_singleton.mp he
    exact barrier hp

theorem store4 {ws} (low : lo ≤ p) : Good ps lo (Reduce.spill t p ws) := by
  refine ⟨?_,by simp [Reduce.spill,writeVec]⟩
  intro st ht
  obtain rfl := List.mem_singleton.mp ht
  intro e he
  obtain ⟨⟨fp,v⟩,hv,rfl⟩ := List.mem_map.mp he
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp (List.of_mem_zip hv).1
  exact shared (by omega)

theorem stats {dot g j} (low : lo ≤ 1024) :
    Good ps lo (readVec (Compute.Stats.elements t dot g j) .weak u) := by
  refine ⟨?_,by simp [readVec]⟩
  intro st ht
  obtain rfl := List.mem_singleton.mp ht
  intro e he
  obtain ⟨⟨fp,i⟩,hi,rfl⟩ := List.mem_map.mp he
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hi))
  have lb : 1024 ≤ Compute.Stats.start dot := by cases dot <;> decide
  exact shared (by unfold Compute.Stats.loc; omega)

theorem readHandle {v} : Good ps lo (handleRead t v) := by
  refine ⟨?_,by simp [handleRead]⟩
  intro st hs e he
  obtain rfl := List.mem_singleton.mp hs
  obtain rfl := List.mem_singleton.mp he
  exact handle

theorem off {a : Act} {xs : List Nat} (b : Off xs t a) (hs : shape t a m r) :
    Good (· ∉ xs) 0 r := by
  cases b with
  | exit | fence | commit | wait =>
    obtain ⟨rfl,_⟩ := hs
    simp [Good,exitRecord,Reduce.commit,Reduce.wait,Ev.fp,own,check]
  | elect | warpBarrier | tcWait =>
    obtain ⟨⟨_,rfl⟩,_⟩ := hs
    exact synced (by simp [Ev.fp,own,check])
  | broadcast =>
    obtain ⟨_,rfl⟩ := hs
    exact shuffled
  | bar => exact counted_bar hs
  | poll h =>
    obtain ⟨⟨_,rfl⟩,_⟩ := hs
    exact poll h
  | signal h =>
    obtain ⟨⟨_,rfl⟩,_⟩ := hs
    exact signal h
  | report h =>
    obtain ⟨⟨_,rfl⟩,_⟩ := hs
    exact report h
  | tcLoad =>
    obtain ⟨⟨_,rfl⟩,_⟩ := hs
    exact read
  | tcStore =>
    obtain ⟨⟨_,_,rfl⟩,_⟩ := hs
    exact write
  | stats =>
    obtain ⟨⟨_,rfl⟩,_⟩ := hs
    exact stats (by decide)
  | handle =>
    obtain ⟨_,rfl⟩ := hs
    exact readHandle
  | alloc => exact take hs
  | relinquish => exact stop hs
  | dealloc => exact give hs
  | store4 =>
    obtain ⟨⟨_,rfl⟩,_⟩ := hs
    exact store4 (Nat.zero_le _)
  | peer h =>
    obtain ⟨⟨_,rfl⟩,_⟩ := hs
    unfold Compute.copyRecord
    exact tile (fun _ _ => free) (fun _ _ => free) h (fun _ _ => free)
  | mma =>
    obtain ⟨⟨_,_,rfl⟩,_⟩ := hs
    exact product (fun _ _ _ => free) (fun _ _ _ => free)
  | reduce =>
    obtain ⟨⟨_,rfl⟩,_⟩ := hs
    exact reduce (Nat.zero_le _)
  | tile h =>
    obtain ⟨⟨_,rfl⟩,_⟩ := hs
    unfold Tile.record
    exact tile (fun _ _ => free) (fun _ _ => free) h (fun _ _ => free)
  | bulk h =>
    obtain ⟨⟨_,rfl⟩,_⟩ := hs
    unfold Load.record
    exact tile (fun _ _ => free) (fun _ _ => free) h (fun _ _ => free)

end Lachesis.Backward.Main.Port
#print axioms Lachesis.Backward.Main.Port.off
