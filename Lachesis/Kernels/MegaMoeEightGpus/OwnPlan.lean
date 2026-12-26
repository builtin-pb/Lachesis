import Kernels.MegaMoeEightGpus.OwnBar
import Kernels.MegaMoeEightGpus.OwnTurn

/-! # The barrier of a warp's own place for a row: its plan -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Exec.Ring

/-- Where warp `w`'s place for a row begins, of 7,168 bytes; line 680 copies into it, line 757 out of it. -/
def rowAt (w : Nat) : Nat := 2048 + 7168 * w
/-- Its barrier. -/
def rowMb (w : Nat) : Nat := 229440 + 8 * w
/-- Who adds to the barrier in a turn: the line, its seat, how much it arrives, and how many bytes it announces or brings. -/
def pullSeat : List (Nat × Nat × Nat × Int) := [(681, 0, 1, 7168), (680, 1, 0, -7168)]
theorem pullSeat_is {p q a1 : Nat} {x : Int} (h : (p, q, a1, x) ∈ pullSeat) : p = 681 ∧ q = 0 ∧ a1 = 1 ∧ x = 7168 ∨ p = 680 ∧ q = 1 ∧ a1 = 0 ∧ x = -7168 := by simpa [pullSeat] using h

variable {k : Job} {C : Calls}
/-- **The barrier's phases**: each turn's arrival and copy, and the wait for them, line 753. -/
noncomputable def pullP (W : World k C) (c w : Nat) : Rota Unit W.E where
  mode _ _ := .ring 1 [7168]
  arr _ m p a := ∃ (t : Thread k) (i a1 : Nat) (x : Int) (i0 : W.E), t.1.val = c ∧ wp t = w ∧ i < (W.runs t).length ∧ W.Past t i ∧ trn W t i = m ∧ (W.pc t i, p, a1, x) ∈ pullSeat ∧ Adds W t i c (rowMb w) a1 x a i0
  wait _ m q := ∃ (t : Thread k) (i : Nat) (v : Val), t.1.val = c ∧ wp t = w ∧ i < (W.runs t).length ∧ W.pc t i = 753 ∧ m = trn W t i + 1 ∧ W.H.ev q = .own t (t, i) 1 (.acc ⟨mb k c (rowMb w), .read (.strong .acquire .cta) (.wait (.parity (m % 2 == 0))) v⟩)

/-- The plain stores of a turn: of the scales, by the lanes that have one; of the row's weight and origin, by one lane. -/
def pullSt : List Nat := [709, 721, 743, 746, 747, 748]
end Lachesis.MegaMoeEightGpus
