import Kernels.GemmListener.Events
import Kernels.GemmListener.Ring.Window
import Kernels.GemmListener.Ring.Last
import Kernels.GemmListener.Ring.Sync

/-! # The barriers' plan

Each barrier's phases, and who arrives in which. A cluster's request `v = 2 m + s` fills phase `m` of slot `s`'s barriers, a filling `g = 8 m + s` phase `m` of stage `s`'s, a square `v = 4 m + s` phase `m` of accumulator `s`'s. A seat of a phase is a number below the barrier's count of arrivals and signals; which entry of which thread takes it is fixed by the lists.
-/

namespace Lachesis.GemmListener
open Front Ring

variable {k : KLaunch} {d : KDecoded}

/-- A barrier in use: by the block that holds it, and its slot, stage or accumulator. `back`, `go` and `asked` are the first block's, `tempty` a pair's first block's; `bar c i` is the block's own barrier. -/
inductive Wd
  | full (c s : Nat) | empty (c s : Nat) | tfull (c s : Nat) | tempty (c s : Nat) | ans (c s : Nat) | back (c s : Nat) | go (c s : Nat) | asked (c s : Nat) | gone (c : Nat) | bar (c : Nat) (i : Fin 16)
  deriving DecidableEq

namespace Wd
variable (k)

def blk : Wd → Nat | full c _ | empty c _ | tfull c _ | tempty c _ | ans c _ | back c _ | go c _ | asked c _ | gone c | bar c _ => c

/-- Its bytes. -/
def place : Wd → Fp
  | full c s => mb c (fullAt s) | empty c s => mb c (emptyAt s) | tfull c s => mb c (tfullAt s) | tempty c s => mb c (temptyAt s) | ans c s => mb c (ansAt s)
  | back c s => mb c (backAt s) | go c s => mb c (goAt s) | asked c s => mb c (askedAt s) | gone c => mb c doneAt | bar c i => [.bar c i]

/-- The barriers that there are. -/
def Ok : Wd → Prop
  | full c s | empty c s => c < k.nctas ∧ s < 8 | tfull c s => c < k.nctas ∧ s < 4 | tempty c s => c < k.nctas ∧ rk k c % 2 = 0 ∧ s < 4
  | ans c s => c < k.nctas ∧ s < 2 | back c s | go c s | asked c s => c < k.nctas ∧ rk k c = 0 ∧ s < 2 | gone c => c < k.nctas | bar c i => c < k.nctas ∧ (i = 1 ∨ i = 6)

/-- How it counts: arrivals, and the parts that the first of them announces. -/
def mode : Wd → Mode
  | full c _ => .ring (2 - rk k c % 2) [8192, 8192, 8192] | empty c _ => .ring (2 + 2 * (rk k c % 2)) [] | tfull _ _ => .ring 1 [] | tempty _ _ => .ring 256 [] | ans _ _ => .ring 1 [16]
  | back _ _ => .ring 802 [] | go _ _ | asked _ _ | gone _ => .ring 32 [] | bar _ i => if i = 6 then .bar 160 160 else .bar 128 128

/-- A copy's part of a stage's phase. -/
theorem upd_full {r q : Nat} (hq : q < 3) : (Mode.ring (2 - r % 2) [8192, 8192, 8192]).upd (2 - r % 2 + q) = .mb 0 (-(8192 : Nat)) := by
  rcases Nat.mod_two_eq_zero_or_one r with h | h <;> rw [h] <;> interval_cases q <;> rfl

/-- The copies that fill a stage of a block of rank `r`: the block that loads, and which of its loads (0: rows, 1: columns). -/
def sources (r : Nat) : List (Nat × Nat) := [(r % 2, 0), (r % 2 + 2, 0), (r, 1)]
/-- Which of a step's loads a line has. -/
def part (i : Nat) : Nat := if i = 471 ∨ i = 529 then 0 else 1

/-- The seat of a thread that reads the answers: the warps of the first block but the listening one, then the others' without their warp 1, last the two listeners. -/
def readAt (r w l : Nat) : Nat := if w = 3 then 800 + r / 2 else 32 * (if r = 0 then w - w / 4 else 7 + 6 * (r - 1) + (w - 1 - w / 4)) + l

/-- Which phase of its block's barrier 1 a storing thread's entry belongs to: it comes there eight times a square, once more if the columns have scales of their own. -/
def lap (x : Entry) : Nat :=
  let L := (if field k 1304 1 = 1 then [1369] else []) ++ [1513, 1523, 1623, 1634, 1734, 1745, 1851, 1864]
  (x.v - 1) * L.length + L.idxOf x.i

variable {k} in
/-- Entry `x` of thread `t` takes seat `p` of phase `m`. -/
def Seat (w : Wd) (m p : Nat) (t : Thread k) (x : Entry) : Prop :=
  let r := rk k t.1; let near := bl k t.1 0 = bl k w.blk 0; let r' := rk k w.blk; let w' := wp t; let l := ln t
  match w with
  | full _ s => near ∧ 0 < x.v ∧ 0 < x.j ∧ (x.v - 1) * steps k + (x.j - 1) = 8 * m + s ∧ (p = 0 ∧ w' = 2 ∧ r = r' ∧ (∃ wr sc, x.act = .arrive r (fullAt s) 24576 wr sc) ∨
      p = 1 ∧ r' % 2 = 0 ∧ w' = 3 ∧ r = r' + 1 ∧ (∃ wr sc, x.act = .arrive r' (fullAt s) 0 wr sc) ∨
      ∃ q, p = 2 - r' % 2 + q ∧ w' = 2 ∧ (∃ ds o a X Y Z, x.act = .load ds o (fullAt s) a X Y Z) ∧ (sources r')[q]? = some (r, part x.i))
  | empty _ s => near ∧ 0 < x.v ∧ 0 < x.j ∧ (x.v - 1) * steps k + (x.j - 1) = 8 * m + s ∧ (w' = 0 ∧ x.act = .commit (emptyAt s) [0, 1, 2, 3] ∧ r = 2 * p ∧ p < 2 ∨
      w' = 3 ∧ (∃ wr sc, x.act = .arrive r' (emptyAt s) 0 wr sc) ∧ r % 2 = r' % 2 ∧ p = 2 + r / 2)
  | tfull _ s => near ∧ w' = 0 ∧ 0 < x.v ∧ x.v - 1 = 4 * m + s ∧ r = lead r' ∧ p = 0 ∧ ∃ ds, x.act = .commit (tfullAt s) ds
  | tempty _ s => near ∧ 4 ≤ w' ∧ 0 < x.v ∧ x.v - 1 = 4 * m + s ∧ lead r = r' ∧ p = 128 * (r - r') + 32 * (w' - 4) + l ∧ ∃ wr sc, x.act = .arrive r' (temptyAt s) 0 wr sc
  | ans _ s => near ∧ r = 0 ∧ w' = 1 ∧ 0 < x.v ∧ x.v - 1 = 2 * m + s ∧ (p = 0 ∧ l = r' ∧ (∃ wr sc, x.act = .arrive l (ansAt s) 16 wr sc) ∨ p = 1 ∧ x.act = .ask s)
  | back _ s => near ∧ 0 < x.v ∧ x.v - 1 = 2 * m + s ∧ p = readAt r w' l ∧ ∃ wr sc, x.act = .arrive 0 (backAt s) 0 wr sc
  | go _ s => t.1 = w.blk ∧ w' = 2 ∧ 0 < x.v ∧ x.v - 1 = 2 * m + s ∧ p = l ∧ ∃ wr sc, x.act = .arrive 0 (goAt s) 0 wr sc
  | asked _ s => t.1 = w.blk ∧ w' = 1 ∧ 0 < x.v ∧ x.v - 1 = 2 * m + s ∧ p = l ∧ ∃ wr sc, x.act = .arrive 0 (askedAt s) 0 wr sc
  | gone _ => near ∧ w' = 0 ∧ m = 0 ∧ r = mate r' ∧ p = l ∧ ∃ wr sc, x.act = .arrive r' doneAt 0 wr sc
  | bar _ i => t.1 = w.blk ∧ (i = 6 ∧ m = 0 ∧ p = (if w' = 0 then l else 32 * (w' - 3) + l) ∧ (x.act = .barArr 6 160 ∨ x.act = .barSync 6 160) ∨
      i = 1 ∧ 4 ≤ w' ∧ p = 32 * (w' - 4) + l ∧ x.act = .barSync 1 128 ∧ lap k x = m)
end Wd

namespace World
variable {E : Type} (W : World k d E)

/-- Event `e` is what entry `x` of thread `t` does to the word at `fp`: update `up`, by the thread itself or by a unit that its event `i0` issued. -/
inductive Hit (t : Thread k) (i : Nat) (x : Entry) (fp : Fp) (up : Upd) : E → E → Prop
  | own {j s b v e} (D : W.Do t i x j (.acc ⟨fp, .rmw s up b v⟩) e) : Hit t i x fp up e e
  | unit {a v e i0} (D : W.Do t i x 0 (.issue a) i0) (he : W.H.ev e = .unit i0 (.signal fp up v)) : Hit t i x fp up e i0

/-- **The plan of all barriers.** A wait for `m` phases stands on the list as one for the parity of `m`; which `m`, its place tells. -/
def bars : Ring.Plan Wd E where
  mode := Wd.mode k
  arr w m p e := w.Ok k ∧ p < (w.mode k).slots ∧ ∃ t i x i0, w.Seat m p t x ∧ W.Hit t i x (w.place) ((w.mode k).upd p) e i0
  wait w m e := w.Ok k ∧ ∃ t i x j s c v, W.Do t i x j (.acc ⟨w.place, .read s (.wait c) v⟩) e ∧ t.1 = w.blk ∧ match w with
    | .full _ s => x.v ≠ 0 ∧ (x.v - 1) * steps k + (x.j - 1) + 8 = 8 * m + s ∧ (wp t = 0 ∧ rk k t.1 % 2 = 0 ∨ wp t = 3)
    | .empty _ s => wp t = 2 ∧ x.v ≠ 0 ∧ if x.j ≠ 0 then (x.v - 1) * steps k + (x.j - 1) = 8 * m + s else ∃ i < 8, x.i = 649 + 9 * i ∧ (x.v - 1) * steps k + i = 8 * m + s
    | .tfull _ s => 4 ≤ wp t ∧ x.v ≠ 0 ∧ x.v - 1 + 4 = 4 * m + s
    | .tempty _ s => wp t = 0 ∧ x.v ≠ 0 ∧ if x.i = 890 then x.v - 1 = 4 * m + s else ∃ i < 4, x.i = 1041 + 9 * i ∧ x.v - 1 + i = 4 * m + s
    | .ans _ s => x.v ≠ 0 ∧ x.v - 1 + 2 = 2 * m + s
    | .back _ s => wp t = 1 ∧ x.v ≠ 0 ∧ if x.i = 811 then x.v = 2 * m + s else x.v - 1 = 2 * m + s
    | .go _ s => wp t = 1 ∧ x.v ≠ 0 ∧ x.v - 1 + 2 = 2 * m + s
    | .asked _ s => wp t = 2 ∧ x.v ≠ 0 ∧ x.v - 1 = 2 * m + s
    | .gone _ => wp t = 0 ∧ m = 1
    | .bar _ i => i = 6 ∧ m = 1 ∨ i = 1 ∧ 4 ≤ wp t ∧ x.act = .barSync 1 128 ∧ Wd.lap k x + 1 = m

end World
end Lachesis.GemmListener
