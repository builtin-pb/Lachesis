import Kernels.FA4Backward.Main.Words
import Kernels.FA4Backward.Main.TileSites
import Kernels.FA4Backward.Ring.Shared

/-! # Participants of the loader handshakes

Seat zero arms the local full word. For tensor loads the even word
takes a second arrival, a vote from rank one. The remaining seats
count local completions on both ranks. K and V only contribute to the first phase. Kᵗ has a separate word.
The return path takes one commit per rank for a tensor, or one local
arrive per compute warp for each statistic. -/

namespace Lachesis.Backward.Main.Load
open Front Setup Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

def parts (p i : Nat) : List Nat :=
  match p with
  | 0 => (if i = 0 then [16384,16384] else []) ++
      [8192,8192]
  | 16 => (if i = 0 then [16384,16384] else []) ++
      [16384,8192,8192]
  | 32 | 48 => [512]
  | 304 => [16384]
  | 320 => [32768]
  | _ => []

def nFull (c p : Nat) := if p ∈ [0,16,304,320] then 2-c%2 else 1

def fullMode (c p i : Nat) : Ring.Mode := .ring (nFull c p) (parts p i)

def emptyMode (p : Nat) : Ring.Mode :=
  .ring (if p = 40 ∨ p = 56 then 8 else 1) []

theorem full_pos (c p : Nat) : 0 < nFull c p := by
  unfold nFull
  split <;> omega

theorem full_valid (c p i : Nat) : (fullMode c p i).Valid := by
  refine ⟨full_pos ..,?_⟩
  unfold parts
  split <;> (try split) <;> simp

theorem empty_valid (p : Nat) : (emptyMode p).Valid := by
  unfold emptyMode
  split <;> simp [Ring.Mode.Valid]

theorem full_state (c p i j : Nat) :
    (fullMode c p i).state j ∅ = .mbar ⟨nFull c p,j,nFull c p,0⟩ :=
  Ring.Mode.empty_ring ..

theorem full_arm (c p i : Nat) :
    0 < (fullMode c p i).slots ∧ (fullMode c p i).upd 0 = .mb 1 (parts p i).sum :=
  ⟨Nat.add_pos_left (full_pos c p) (parts p i).length,rfl⟩

theorem full_part {p i k b : Nat} (c : Nat) (e : (parts p i)[k]? = some b) :
    nFull c p+k < (fullMode c p i).slots ∧
    (fullMode c p i).upd (nFull c p+k) = .mb 0 (-(b : Int)) := by
  have pos := full_pos c p
  constructor
  · obtain ⟨h,_⟩ := List.getElem?_eq_some_iff.mp e
    exact Nat.add_lt_add_left h _
  simp only [fullMode,Ring.Mode.upd,if_neg (by omega : nFull c p+k ≠ 0),
    if_neg (by omega : ¬ nFull c p+k < nFull c p),Nat.add_sub_cancel_left,
    List.getD_eq_getElem?_getD,e,Option.getD_some]

theorem empty_part {p k : Nat} (e : k < (if p = 40 ∨ p = 56 then 8 else 1)) :
    k < (emptyMode p).slots ∧ (emptyMode p).upd k = .mb 1 0 := by
  refine ⟨e,?_⟩
  simp [emptyMode,Ring.Mode.upd,e]

def copySeat (z : Tile.Plane) (i j r : Nat) : Nat :=
  let n := if i = 0 then 2 else 0
  (2-r) + (match z with
  | .k | .v => j
  | .q => n+j
  | .g => n
  | .gt => n+1+j
  | .kt | .qt => 0)

theorem tile_part {i j c : Nat} (z : Tile.Plane)
    (hi : match z with | .k | .v | .kt => i = 0 | _ => True)
    (hj : j < (match z with | .kt | .qt | .g => 1 | _ => 2)) :
    let s := copySeat z i j (c%2)
    s < (fullMode c z.barrier i).slots ∧
      (fullMode c z.barrier i).upd s = .mb 0 (-((128*z.rows : Nat) : Int)) := by
  unfold fullMode nFull
  have hr := Nat.mod_lt c Nat.two_pos
  generalize c%2 = r at hr ⊢
  cases z <;> cases i <;> dsimp only at hi hj <;>
    first | contradiction | (interval_cases j <;> interval_cases r <;> exact ⟨of_decide_eq_true rfl,rfl⟩)

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.tile_part
