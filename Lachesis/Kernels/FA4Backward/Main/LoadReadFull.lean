import Kernels.FA4Backward.Main.LoadReadBuildTicket
import Kernels.FA4Backward.Main.LoadReadIssue

/-! # Phase and seat of a particular tensor instruction

An instruction using the K, V or Kᵗ map appears in phase zero
independently of the query tile which will consume the result.
The copy index is zero on planes already split by rank. -/

namespace Lachesis.Backward.Main.Load.Feed
open Front Setup Exec

set_option maxHeartbeats 1350000
set_option maxRecDepth 16384

variable {S : Launches} {D : Setup S} {H : History S} {pos : S.Thread → Nat → Nat}
  {z : Feed} {t : S.Thread} {a o : H.E} {v : Val} {u : Told}
  {n i j k r : Nat}

theorem split_credit (f : Tile.Plane) (i : Nat) (hj : j < 2) (hr : r < 2) :
    let x := tileNo f i
    let k := copySeat f x (splitNo f j) r
    2-r ≤ k ∧ (parts f.barrier x)[k-(2-r)]? = some (128*f.rows) := by
  cases f <;> cases i <;> interval_cases j <;> interval_cases r <;>
    exact ⟨of_decide_eq_true rfl,rfl⟩

theorem split_channel (f : Tile.Plane) (D : Setup S) (t : S.Thread) (i j : Nat) :
    f.load D t (firstTile D t+i) j =
      f.load D t (firstTile D t + tileNo f i) (splitNo f j) ∧
    f.start j = f.start (splitNo f j) := by
  cases f <;> exact ⟨rfl,rfl⟩

theorem tile_arrival (h : Active D t) (role : warp t = 13) (chosen : lane t = leader D t)
    (turn : i < work D t) (hj : j < 2) (f : Tile.Plane)
    (ord : n = pos t ((channel f).sendAt true D t (tileNo f i)
      (copySeat f (tileNo f i) (splitNo f j) (block t%2))))
    (hr : (H.runs t)[n]? = some
      (Tile.record D t (f.load D t (firstTile D t+i) j) (f.start j) f.barrier u))
    (own : H.X.ev o = .own t (t,n) 0 (.issue .bulkMb))
    (ev : H.X.ev a = .unit o (.signal (sharedBytes (block t) f.barrier 8)
      (.mb 0 (-((128*f.rows : Nat) : Int))) v)) :
    Arr D H pos (.mb (block t) f.barrier) (tileNo f i)
      (copySeat f (tileNo f i) (splitNo f j) (block t%2)) a := by
  have tick := plane_ticket h role chosen turn hj f
  have credit := split_credit f i hj (Nat.mod_lt (block t) Nat.two_pos)
  dsimp only at tick credit
  generalize copySeat f (tileNo f i) (splitNo f j) (block t%2) = k at tick credit ord ⊢
  have n : nFull (block t) (channel f).ready = 2-block t%2 := by
    rw [nFull_eq]
    cases f <;> rfl
  have ke : k = nFull (block t) (channel f).ready + (k-(2-block t%2)) := by
    rw [n]
    exact (Nat.add_sub_of_le credit.1).symm
  rw [ke] at tick ord ⊢
  have eq := ready_channel f
  let g := f.load D t (firstTile D t+i) j
  rw [← eq]
  refine tick.completion (v:=v) (ls:=Tile.sources D g) (ld:=Tile.copied D.c t g (f.start j))
    (lf:=Tile.filled D.c t g (f.start j)) (r:=u.unit 0 1) (s:=u.unit 0 2)
    (b:=128*f.rows) ord ?_ ?_ own ?_
  · rw [eq]
    exact credit.2
  · rw [eq]
    exact hr
  rw [eq]
  exact ev

end Lachesis.Backward.Main.Load.Feed
#print axioms Lachesis.Backward.Main.Load.Feed.tile_arrival
