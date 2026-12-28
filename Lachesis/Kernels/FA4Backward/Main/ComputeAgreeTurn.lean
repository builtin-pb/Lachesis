import Kernels.FA4Backward.Main.ComputeTurn

/-! # Rendezvous in one compute iteration

On the first iteration the warp skips the three meetings for release
of the previous dS. Lane-zero signals and the copy to the other rank
do not add meetings. The transfer addresses depend only on the warp.
-/

namespace Lachesis.Backward.Main.Compute
open Front Setup Script

set_option maxHeartbeats 500000
set_option maxRecDepth 16000

variable {S : Launches} {t u : S.Thread}

private theorem entry_points (t : S.Thread) (i : Nat) :
    (a1723 t i).filterMap point = [] := rfl

private theorem read_points (t : S.Thread) :
    (a1735 t).filterMap point =
      [.check 1713 (Reduce.address t (readCol t 0 0)),
       .check 1730 (Reduce.address t (readCol t 0 1))] := rfl

private theorem prior_points (D : Setup S) (t : S.Thread) (i : Nat) :
    (a1769 D t i).filterMap point =
      if i ≠ 0 then [.check 1749 0,.check 1751 0,.check 1754 0] else [] := by
  have path : (prior D t).filterMap point = [.check 1749 0,.check 1751 0,.check 1754 0] := by
    unfold prior picked gate
    split <;> rfl
  rw [a1769,gate_points,path]

private theorem prob_points (t : S.Thread) :
    (probActs t).filterMap point =
      [.check 2196 0,.check 2198 3,.check 2200 (Reduce.address t (writeCol t 0 0)),
       .check 2337 (Reduce.address t (writeCol t 0 1))] := rfl

private theorem notify_points (D : Setup S) (t : S.Thread) :
    (notify D t).filterMap point = [.check 2338 0,.check 2340 3,.check 2343 0] := by
  unfold notify signalPair picked releaseRow gate
  split_ifs <;> rfl

theorem low_points (t : S.Thread) (i : Nat) :
    (lowActs t i).filterMap point =
      [.check 2371 (Reduce.address t (readCol t 1 0)),.check 2388 0,.check 2390 3,
       .check 2480 (Reduce.address t (writeCol t 1 0))] := by
  rfl

theorem high_points (t : S.Thread) (i : Nat) :
    (highActs t i).filterMap point =
      [.check 2493 (Reduce.address t (readCol t 1 1)),.check 2510 0,.check 2511 3,
       .check 2600 (Reduce.address t (writeCol t 1 1))] := by
  unfold highActs a2505 a2654 gate
  split_ifs <;> rfl

private theorem returned_points (D : Setup S) (t : S.Thread) :
    (returned D t).filterMap point = [.check 2674 0,.check 2676 0,.check 2679 0] := by
  unfold returned signalPair picked gate
  split <;> rfl

private theorem write_points (t : S.Thread) (o : Nat) :
    (writes t o).filterMap point = [] := rfl

private theorem send_points (t : S.Thread) :
    (send t).filterMap point = [.check 2712 3] := by
  unfold send a2735 releaseRow a2740 gate
  split_ifs <;> rfl

theorem iteration_agree (D : Setup S) (e : SameWarp t u) (i : Nat) :
    (iteration D t i).filterMap point = (iteration D u i).filterMap point := by
  simp only [iteration,probabilities,List.filterMap_append,entry_points,read_points,
    prior_points,prob_points,notify_points,low_points,high_points,returned_points,
    write_points,send_points,Reduce.address,readCol,writeCol,Final.group,e.2.2]

end Lachesis.Backward.Main.Compute
#print axioms Lachesis.Backward.Main.Compute.iteration_agree
