import Kernels.FA4Backward.Main.LoadReadFull

/-! # Inverting the extent of a TMA destination

Membership of a *single* byte in a fill determines the map and
split. There are two additional writers of these bytes, namely
the dK and dV spills. Restrict these to the K and V intervals. -/

namespace Lachesis.Backward.Main.Load
open Front Setup Exec

set_option maxHeartbeats 480000
set_option maxRecDepth 8192

variable {f g : Tile.Plane} {j k p : Nat}

def TileByte (p : Nat) := 1024 ≤ p ∧ p < 132096 ∨ 148480 ≤ p ∧ p < 181248

def Contains (f : Tile.Plane) (j p : Nat) : Prop :=
  f.start j ≤ p ∧ p < f.start j + 128*f.rows

private def mapOf (p : Nat) : Tile.Plane :=
  if p < 17408 then .q else if p < 50176 then .k else
  if p < 82944 then .v else if p < 99328 then .g else
  if p < 115712 then .qt else if p < 132096 then .gt else .kt

private theorem widths (f : Tile.Plane) :
    128*f.rows = (match f with
      | .q | .gt => 8192
      | .kt => 32768
      | _ => 16384) := by
  cases f <;> rfl

theorem Contains.region (hit : Contains f j p) (hj : j < 2) : TileByte p := by
  unfold Contains at hit
  rw [widths] at hit
  cases f <;> simp only [Tile.Plane.start] at hit <;> unfold TileByte <;> omega

private theorem identified (hit : Contains f j p) (hj : j < 2) : mapOf p = f := by
  unfold Contains at hit
  rw [widths] at hit
  cases f <;> simp only [Tile.Plane.start] at hit <;> unfold mapOf <;>
    split_ifs <;> first | rfl | omega

theorem Contains.unique (x : Contains f j p) (y : Contains g k p) (hj : j < 2) (hk : k < 2) :
    f = g ∧ Feed.splitNo f j = Feed.splitNo g k := by
  have eq := (identified x hj).symm.trans (identified y hk)
  subst g
  refine ⟨rfl,?_⟩
  unfold Contains at x y
  rw [widths] at x y
  cases f <;> simp only [Tile.Plane.start,Feed.splitNo] at x y ⊢ <;> omega

theorem Contains.key (x : Contains f j p) (hj : j < 2) (l : 17408 ≤ p) (r : p < 50176) :
    f = .k := by
  rw [← identified x hj,mapOf]
  split_ifs <;> first | rfl | omega

theorem Contains.value (x : Contains f j p) (hj : j < 2) (l : 50176 ≤ p) (r : p < 82944) :
    f = .v := by
  rw [← identified x hj,mapOf]
  split_ifs <;> first | rfl | omega

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.Contains.unique
