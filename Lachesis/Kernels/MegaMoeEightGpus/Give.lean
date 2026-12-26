import Kernels.MegaMoeEightGpus.Ranges

/-!
# What a thread must have been told, for its lines to have their step

Few numbers: a task's tile is below 560 and its slice below 28; the task names a map and has some rows; a row's word that a peer announced is a row's; and the pull asks for a row that was announced, of one of the eight ranks. All else the text keeps in range whatever it reads. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

variable {k : Job} {C : Calls}

/-- `n` bytes at `v`, on their size, in the buffer of some rank as this one's process has mapped it. -/
def InBuf (k : Job) (C : Calls) (v n : Nat) : Prop := ∃ q < 8, C.buffer k.r q ≤ v ∧ v + n ≤ C.buffer k.r q + At.size ∧ v % n = 0 ∧ 0 < n

/-- The numbers read from memory that a thread's addresses rest on: the tile of a task, for the loader of its rows and for the last unit, and the task's slice. -/
def loads : List (Nat × Iv) := [(9892, ⟨0, 0, 559, 1, 0⟩), (27612, ⟨0, 0, 559, 1, 0⟩), (27676, ⟨0, 0, 27, 1, 0⟩)]

/-- The rank whose row a lane pulls, of those that have one at this height; and the row's place in that rank's list. -/
def rankT : Term := .ternary .selp (.var 5012) (.lit 0) (.binary (.setp .lt 32 false) (.binary (.sub 32) (.var 107170) (.binary (.mulLo 32) (.var 4948) (.var 4900))) (.unary (.popc 32) (.var 4980)))
def rowT : Term := .binary (.add 32) (.var 4948) (.var 107168)

/-- The places of the maps of the tokens' side, from the parameters' start: of whole tiles, and of the last ones by their height. -/
def tokL : List Nat := [1310720, 3670016, 2621440, 4980736] ++ (List.range 4).flatMap fun t => (List.range 11).map fun q => 6029312 + 128 * (14 * t + q)

namespace World
/-- What each thread's given numbers are to be, before `i` and, at the lines that ask it, at `i`. -/
def Owed (W : World k C) (t : Thread k) (i : Nat) : Prop := Given W owed t i ∧ ∀ j ≤ i, Near W t j
end World

/-- What the tokens' loader is owed: its task's last tile names a map. -/
def Named (W : World k C) (t : Thread k) (i : Nat) : Prop := W.pc t i = 1413 → W.ρ t i 118432 ∈ tokL
/-- What the matrix unit is owed: the second matrix's rows, at most 192, of its task. -/
def Height (W : World k C) (t : Thread k) (i : Nat) : Prop := (∃ kd a o x aT b i' ms sc en, (line (W.pc t i)).2 = .mma kd a o x aT b i' ms sc en) → 1 ≤ W.ρ t i 16972 ∧ W.ρ t i 16972 ≤ 192

/-- **What a thread is owed at a line**: the numbers that others told it are in their ranges, and the few operands made of them name what they should. -/
structure Told' (W : World k C) (t : Thread k) (i : Nat) : Prop where
  /-- The ranges `owed` (parameters, and `loads`), and that a row's word that the thread has waited for is 1 to 12,288 (`nears`). -/
  owed : W.Owed t i
  /-- The tokens' loader's task names a map. -/
  named : Named W t i
  /-- The row that a lane pulls is one of a rank's; -/
  rank : W.pc t i = 623 ∨ W.pc t i = 642 → rankT.eval (W.ρ t i) ≤ 7
  /-- it is in that rank's list. -/
  row : W.pc t i = 623 → rowT.eval (W.ρ t i) ≤ 17279
  /-- The allocation gave column 0. -/
  col0 : W.pc t i ≠ 3256
  /-- The matrix unit's task has 1 to 192 rows. -/
  height : Height W t i
end Lachesis.MegaMoeEightGpus
