import Kernels.FA4SplitContext.SoftTurn

/-! # Alignment across the two loop edges

Only the record count depends on the election. The warp ordinal
increments by ten for every lane and for both loop bodies. -/

namespace Lachesis.FA4SplitContext.Soft
set_option maxRecDepth 16384
open Front Flow Prepare Tile
open Dispatch (Location)
open Corr.Fix (Block)

variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {t : S.Thread} {H : History c S p f a} {B : Block c} {D : Transcript} {z : State}
  {n j k : Nat} {xs : List (Entry Location)}
  {P : Combine.Path H t (trace p f t B (actual H t B)) z n}

set_option maxHeartbeats 900000 in
theorem turn_count : meetings (turn f t D j) = 10 := by
  cases j <;> by_cases yes : lead f t = (S.prog.env t).lane <;>
    simp [turn,openBlock,moreBlock,stores,give,ready,again,yes,meetings,readFlag,
      Tile.observe,fenceAt,retrieve,tcRead,tensor,arrive64,named,tensorWait,place,part,
      Tile.release,warpSync,exchange,Prepare.offered,correction,scalar]

theorem next_ordinal : ordinal t B j + 10 = ordinal t B (j+1) := by
  unfold ordinal; omega

theorem next_block : atBlock p f t B j + width f t = atBlock p f t B (j+1) := by
  rw [atBlock,atBlock,Nat.succ_mul,Nat.add_assoc]

variable (N : Numeric H) (U : H.Units)
include N U

theorem cycle (hj : j < size B)
    (rest : Guide P (timetable t B) (ordinal t B (j+1)) (atBlock p f t B (j+1)) xs) :
    Guide P (timetable t B) (ordinal t B j) (atBlock p f t B j)
      (turn f t (actual H t B) j ++ xs) := by
  refine (turn_guide N U hj).append ?_
  rw [turn_count,turn_size,next_ordinal,next_block]
  exact rest

theorem continuation (count : j+1+k = size B)
    (rest : Guide P (timetable t B) (ordinal t B (size B)) (atBlock p f t B (size B)) xs) :
    Guide P (timetable t B) (ordinal t B (j+1)) (atBlock p f t B (j+1))
      (more f t (actual H t B) 0 0 j k ++ xs) := by
  induction k generalizing j with
  | zero =>
    rw [more,List.nil_append,show j+1 = size B by omega]
    exact rest
  | succ k ih =>
    rw [more,List.append_assoc]
    exact cycle N U (show j+1 < size B by omega) (ih (j:=j+1) (by omega))

theorem all_turns (pos : 0 < size B)
    (rest : Guide P (timetable t B) (ordinal t B (size B)) (atBlock p f t B (size B))
      (report t B (actual H t B) ++ xs)) :
    Guide P (timetable t B) (ordinal t B 0) (atBlock p f t B 0)
      (blocks f t B (actual H t B) 0 0 ++ xs) := by
  rw [blocks,List.append_assoc,List.append_assoc]
  exact cycle N U pos (continuation N U (by omega) rest)

end Lachesis.FA4SplitContext.Soft
