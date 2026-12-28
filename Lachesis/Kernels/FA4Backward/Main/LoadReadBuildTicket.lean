import Kernels.FA4Backward.Main.LoadReadTicket

/-! # Threads, ranks and seats from the program guards -/

namespace Lachesis.Backward.Main.Load.Feed
open Front Setup

set_option maxHeartbeats 1100000
set_option maxRecDepth 8192

variable {S : Launches} {D : Setup S} {t : S.Thread} {z : Feed}
  {i j k r : Nat} {f : Tile.Plane}

theorem arm_ticket (h : Active D t) (role : warp t = 13) (picked : lane t = leader D t)
    (turn : i < work D t) (kt : z = .kt → i = 0)
    : z.Ticket true D t (block t) i 0 := by
  refine ⟨h,?_,picked,turn,fun eq => ⟨rfl,kt eq⟩,?_,?_⟩
  · rw [side,extra_zero]; exact role
  · simp [fromBlock,extra_zero]
  exact (full_arm (block t) z.ready i).1

theorem stat_ticket (h : Active D t) (role : warp t = 13) (picked : lane t = leader D t)
    (turn : i < work D t) (stat : z.localWord = true) :
    z.Ticket true D t (block t) i 1 := by
  have skip : z.extra (block t) 1 = false := by simp [extra,stat]
  refine ⟨h,?_,picked,turn,?_,?_,?_⟩
  · rw [side,skip]; exact role
  · intro eq
    subst z
    contradiction
  · simp [fromBlock,skip]
  cases z <;> try contradiction
  all_goals exact of_decide_eq_true rfl

theorem release_ticket (h : Active D t) (role : 4 ≤ warp t ∧ warp t < 12)
    (lane0 : lane t = 0) (turn : i < work D t) (stat : z.localWord = true) :
    z.Ticket false D t (block t) i (warp t-4) := by
  refine ⟨h,?_,?_,turn,?_,?_,?_⟩
  · simpa [roleOf,side,stat] using role
  · simp [selected,stat,lane0]
    omega
  · intro eq
    subst z
    contradiction
  · simp [fromBlock,stat]
  simp [count,stat]
  omega

theorem multicast_ticket (h : Active D t) (role : warp t = 12) (e : block t%2 = 0)
    (picked : lane t = leader D t) (turn : i < work D t)
    (tile : z.localWord = false) (kt : z ≠ .kt) (rank : r < 2) :
    z.Ticket false D t (block t+r) i 0 := by
  refine ⟨h,?_,?_,turn,fun eq => (kt eq).elim,?_,?_⟩
  · simp [roleOf,side,tile,role]
  · simpa [selected,tile] using picked
  · simp [fromBlock,tile]
    omega
  simp [count,tile]

theorem vote_ticket (h : Active D t) (role : warp t = 12) (odd : block t%2 ≠ 0)
    (picked : lane t = leader D t) (turn : i < work D t)
    (tile : z.localWord = false) (kt : z = .kt → i = 0) :
    z.Ticket true D t (block t-block t%2) i 1 := by
  have even : (block t-block t%2)%2 = 0 := by omega
  have v : z.extra (block t-block t%2) 1 := by simp [extra,tile,even]
  refine ⟨h,?_,picked,turn,fun eq => ⟨rfl,kt eq⟩,?_,?_⟩
  · simp [side,v,roleOf,tile,role]
  · simp only [fromBlock,v,↓reduceIte]; omega
  simp only [count,nFull_eq,tile,even,Bool.false_eq_true,↓reduceIte]
  omega

def channel : Tile.Plane → Feed
  | .q | .k => .q
  | .g | .gt | .v => .g
  | .qt => .qt
  | .kt => .kt

theorem ready_channel (f : Tile.Plane) : (channel f).ready = f.barrier := by
  cases f <;> rfl

def tileNo (f : Tile.Plane) (i : Nat) : Nat :=
  match f with
  | .k | .kt | .v => 0
  | _ => i

def splitNo (f : Tile.Plane) (j : Nat) : Nat :=
  match f with
  | .kt | .qt | .g => 0
  | _ => j

theorem ordinary (t : S.Thread) (f : Tile.Plane) (x j : Nat) :
    (channel f).extra (block t) (copySeat f x j (block t%2)) = false := by
  apply Bool.eq_false_iff.mpr
  intro hx
  obtain ⟨_,even,eq⟩ : (channel f).localWord = false ∧ block t%2 = 0 ∧
      copySeat f x j (block t%2) = 1 := of_decide_eq_true hx
  rw [even] at eq
  have low : 2 ≤ copySeat f x j 0 := by
    dsimp only [copySeat]
    exact Nat.le_add_right _ _
  rw [eq] at low
  exact (by decide : ¬ (2:Nat) ≤ 1) low

theorem plane_ticket (h : Active D t) (role : warp t = 13) (picked : lane t = leader D t)
    (turn : i < work D t) (jok : j < 2) (f : Tile.Plane) :
    let x := tileNo f i
    (channel f).Ticket true D t (block t) x
      (copySeat f x (splitNo f j) (block t%2)) := by
  have low := (tile_part (c:=block t) (i:=tileNo f i) (j:=splitNo f j) f
    (by cases f <;> first | rfl | trivial)
    (by cases f <;> first | exact jok | exact of_decide_eq_true rfl)
    ).1
  dsimp only
  refine ⟨h,?_,picked,?_,?_,?_,?_⟩
  · rw [side,ordinary]; exact role
  · cases f <;> simp only [tileNo] <;> omega
  · cases f <;> simp [channel,tileNo]
  · simp only [fromBlock,ordinary,Bool.false_eq_true,↓reduceIte]
  simp only [count,ready_channel,↓reduceIte]
  exact low

end Lachesis.Backward.Main.Load.Feed
#print axioms Lachesis.Backward.Main.Load.Feed.plane_ticket
