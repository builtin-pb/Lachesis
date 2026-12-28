import Kernels.FA4Backward.Main.LoadRoutes

/-! # Meeting points of a single pass through the loader -/

namespace Lachesis.Backward.Main.Load
open Front Setup Script Lachesis.Flow

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

variable {S : Launches} {D : Setup S} {t : S.Thread}
  {n m i k : Nat} {f : List Act} {done : List Record → Prop} {log : List Record}

variable {u : S.Thread}

theorem one (D : Setup S) (t : S.Thread) (pc : Nat) (P : Record → Prop) :
    (picked D t pc [.localStep P]).filterMap point = [.check pc 0] := by
  unfold picked gate
  split <;> rfl

theorem tensor_points (D : Setup S) (t : S.Thread) (pc : Nat) (z : Tile.Plane) (i j : Nat) :
    (tensor D t pc z i j).filterMap point = [.check pc 0] :=
  one D t pc _

theorem stats_points (D : Setup S) (t : S.Thread) (pc : Nat) (x : Buffer) (i p r : Nat) :
    (stats D t pc x i p r).filterMap point = [.check pc 0] :=
  one D t pc _

theorem expect_points (D : Setup S) (t : S.Thread) (pc p tx : Nat) :
    (expect D t pc p tx).filterMap point = [.check pc 0] :=
  one D t pc _

theorem wake_points (D : Setup S) (t : S.Thread) :
    (picked D t 746 [witness t]).filterMap point = [.check 746 0] :=
  one D t 746 _

theorem skip_fixed (r : Record) (g : List Act) :
    (fixed r :: g).filterMap point = g.filterMap point := by
  rw [List.filterMap_cons]
  rfl

theorem skip_poll (t : S.Thread) (p : Nat) (sc : Scope) (q : Nat) (g : List Act) :
    (wait t p sc q :: g).filterMap point = g.filterMap point := by
  rw [List.filterMap_cons]
  rfl

theorem both {a b c d : List Act}
    (h : a.filterMap point = b.filterMap point) (g : c.filterMap point = d.filterMap point) :
    (a ++ c).filterMap point = (b ++ d).filterMap point := by
  rw [List.filterMap_append,List.filterMap_append,h,g]

theorem step_agree (D : Setup S) (_e : SameWarp t u) (i : Nat) :
    (step D t i).filterMap point = (step D u i).filterMap point := by
  dsimp only [step]
  refine both (both (both (both (both (both (both (both (both (both (both (both ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · rw [skip_poll,skip_poll,skip_poll,skip_poll,expect_points,expect_points]
  · rw [tensor_points,tensor_points]
  · rw [skip_poll,skip_poll,skip_poll,skip_poll,expect_points,expect_points]
  · rw [tensor_points,tensor_points]
  · rw [tensor_points,tensor_points]
  · rw [skip_poll,skip_fixed,skip_poll,skip_fixed,expect_points,expect_points]
  · rw [stats_points,stats_points]
  · rw [skip_poll,skip_poll,skip_poll,skip_poll,expect_points,expect_points]
  · rw [tensor_points,tensor_points]
  · rw [tensor_points,tensor_points]
  · rw [tensor_points,tensor_points]
  · rw [skip_poll,skip_fixed,skip_poll,skip_fixed,expect_points,expect_points]
  · rw [stats_points,stats_points]


end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.step_agree
