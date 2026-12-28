import Kernels.FA4Backward.Main.LoadStep

/-! # Meetings of the loader prologue and drain -/

namespace Lachesis.Backward.Main.Load
open Front Setup Script Lachesis.Flow

set_option maxHeartbeats 460000
set_option maxRecDepth 4096

variable {S : Launches} {D : Setup S} {t : S.Thread}
  {n m i k : Nat} {f : List Act} {done : List Record → Prop} {log : List Record}

variable {u : S.Thread}

theorem start_agree (D : Setup S) (e : SameWarp t u) :
    (start D t).filterMap point = (start D u).filterMap point := by
  dsimp only [start]
  refine both (both (both (both (both (both ?_ ?_) ?_) ?_) ?_) ?_) ?_
  refine both (both (both (both (both (both ?_ ?_) ?_) ?_) ?_) ?_) ?_
  refine both (both (both (both (both ?_ ?_) ?_) ?_) ?_) ?_
  · rw [e.2.1]
  · rw [skip_poll,skip_poll,expect_points,expect_points]
  · rw [tensor_points,tensor_points]
  · rw [tensor_points,tensor_points]
  · rw [tensor_points,tensor_points]
  · rw [tensor_points,tensor_points]
  · rw [skip_poll,skip_poll,expect_points,expect_points]
  · rw [stats_points,stats_points]
  · rw [skip_poll,skip_poll,expect_points,expect_points]
  · rw [tensor_points,tensor_points]
  · rw [tensor_points,tensor_points]
  · rw [tensor_points,tensor_points]
  · rw [tensor_points,tensor_points]
  · rw [tensor_points,tensor_points]
  · rw [skip_poll,skip_poll,expect_points,expect_points]
  · rw [stats_points,stats_points]
  · rw [expect_points,expect_points]
  · rw [tensor_points,tensor_points]

theorem waits_points (t : S.Thread) (i : Nat) : (waits t i).filterMap point = [] := by
  unfold waits
  rw [skip_poll,skip_poll,skip_poll,skip_poll,skip_poll]
  rfl

theorem drain_agree (D : Setup S) (_e : SameWarp t u) (i j : Nat) :
    (drain D t i).filterMap point = (drain D u j).filterMap point := by
  unfold drain
  refine both (both (both ?_ ?_) ?_) ?_
  · rw [skip_poll,skip_poll,skip_poll,skip_poll,expect_points,expect_points]
  · rw [tensor_points,tensor_points]
  · unfold wake
    rw [skip_poll,skip_poll,skip_poll,skip_poll,wake_points,wake_points]
  · exact (waits_points t i).trans (waits_points u j).symm

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.start_agree
#print axioms Lachesis.Backward.Main.Load.drain_agree
