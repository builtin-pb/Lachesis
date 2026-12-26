import Kernels.MegaMoe.OwnBar
import Kernels.MegaMoe.OwnTurn

/-! # The barriers that a warp uses alone: their plans -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Exec.Ring

/-- The copies into a warp's place, with the half that they fill; and out of it. -/
def pullIn : List (Nat × Nat) := [(438, 0), (700, 0), (716, 2048)]
def pullOut : List (Nat × Nat) := [(537, 0), (804, 0), (823, 2048)]
def rowAt (w δ : Nat) : Nat := 1024 + 4096 * w + δ
/-- The arrivals and the waits at a warp's barrier. -/
def pullArr : List (Nat × Nat) := [(457, 2048), (727, 4096)]
def pullWait : List Nat := [533, 551, 800, 819]
/-- Who adds to the barrier in a turn: the line, its seat, how much it arrives, and how many bytes it announces or brings. -/
def pullSeat : List (Nat × Nat × Nat × Int) := [(457, 0, 1, 2048), (727, 0, 1, 4096), (438, 1, 0, -2048), (700, 1, 0, -2048), (716, 2, 0, -2048)]

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

namespace World
/-- The place in the pool that a lane of a turn fills. -/
def plc (W : World k d C) (u : Thread k) (j : Nat) : Nat := if W.pc u j < 575 then W.ρ u j 105125 else W.ρ u j 110241
/-- Records of a warp's lanes in one turn. -/
structure OneTurn (W : World k d C) (t : Thread k) (i : Nat) (u : Thread k) (j : Nat) : Prop where
  lt : j < (W.runs u).length
  past : W.Past u (j + 1)
  turn : trn W u j = trn W t i
  body : 424 ≤ W.pc u j ∧ W.pc u j < 575 ∧ 424 ≤ W.pc t i ∧ W.pc t i < 575 ∨ 686 ≤ W.pc u j ∧ W.pc u j < 847 ∧ 686 ≤ W.pc t i ∧ W.pc t i < 847

end World

/-- A turn in which warp `w` of block `c` pulls one row, its last. -/
def Alone (W : World k d C) (c w m : Nat) : Prop := ∃ (t : Thread k) (i : Nat), t.1.val = c ∧ wp t = w ∧ i < (W.runs t).length ∧ W.Past t i ∧ 425 ≤ W.pc t i ∧ W.pc t i < 575 ∧ trn W t i = m

open Classical in
/-- **The barrier's phases**: each turn's additions, and the waits for them. -/
noncomputable def pullP (W : World k d C) (c w : Nat) : Rota Unit W.E where
  mode _ m := .ring 1 (if Alone W c w m then [2048] else [2048, 2048])
  arr _ m p a := ∃ (t : Thread k) (i a1 : Nat) (x : Int) (i0 : W.E), t.1.val = c ∧ wp t = w ∧ i < (W.runs t).length ∧ W.Past t i ∧ trn W t i = m ∧ (W.pc t i, p, a1, x) ∈ pullSeat ∧ Adds W t i c (205632 + 8 * w) a1 x a i0
  wait _ m q := ∃ (t : Thread k) (i : Nat) (v : Val), t.1.val = c ∧ wp t = w ∧ i < (W.runs t).length ∧ W.pc t i ∈ pullWait ∧ m = trn W t i + 1 ∧ W.H.ev q = .own t (t, i) 1 (.acc ⟨mb c (205632 + 8 * w), .read (.strong .acquire .cta) (.wait (.parity (m % 2 == 0))) v⟩)

/-- The turns of the last copy that a thread has ended: line 5801 is at the end of each in which there was a row. -/
abbrev trnL (W : World k d C) (t : Thread k) (i : Nat) : Nat := cnt (W.st t) 5801 i
/-- **The phases of barrier `i` of the last copy**, slot `i % 2` of warp `8 + i / 2`: turn `2 m + i % 2` is phase `m`, one arrival and one copy, and each lane waits for it. -/
noncomputable def lastP (W : World k d C) (c i : Nat) : Rota Unit W.E where
  mode _ _ := .ring 1 [4096]
  arr _ m p a := ∃ (t : Thread k) (j a1 : Nat) (x : Int) (i0 : W.E), t.1.val = c ∧ wp t = 8 + i / 2 ∧ j < (W.runs t).length ∧ W.Past t j ∧ trnL W t j = 2 * m + i % 2 ∧ (W.pc t j, p, a1, x) ∈ [(5508, 0, 1, 4096), (5507, 1, 0, -4096)] ∧ Adds W t j c (205776 + 8 * i) a1 x a i0
  wait _ m q := ∃ (t : Thread k) (j : Nat) (v : Val), t.1.val = c ∧ wp t = 8 + i / 2 ∧ j < (W.runs t).length ∧ W.pc t j = 5626 ∧ 2 * m + i % 2 = trnL W t j + 2 ∧ W.H.ev q = .own t (t, j) 1 (.acc ⟨mb c (205776 + 8 * i), .read (.strong .acquire .cta) (.wait (.parity (m % 2 == 0))) v⟩)

/-- The plain stores of a turn: of scales, by lanes 0 to 15 or all; of a row's weight and origin, by its lane. -/
def pullSt : List Nat := [496, 506, 509, 510, 511, 763, 773, 776, 777, 778]
end Lachesis.MegaMoe
