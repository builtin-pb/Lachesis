import Kernels.MegaMoeEightGpus.StageN
import Kernels.MegaMoeEightGpus.Hits
import Kernels.MegaMoeEightGpus.Ring2.Last
import Kernels.MegaMoeEightGpus.Ring2.Window

/-! # The rings of the matrix work: who arrives, and who waits

**Rounds and steps.** A pair's tasks are its rounds; `rnd W t i` counts a thread's waits for tasks, so in round `n` it is `n + 1`. A task has 56 steps or 24 (`lenAt`), and step `j` of round `n` is step `begins W c n + j` of all; `stp W t i` counts a thread's waits for a stage, so after the wait of step `g` it is `g + 1`. Step `g` uses stage `g % 6`, in lap `g / 6`; round `n` uses accumulator `n % 2`, in lap `n / 2`.

**Words.** For each stage a block has a word that says it is full and one that says it is empty; for each accumulator, one that says it is full, and the pair's first block one that says it is empty. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Exec.Ring2

variable {k : Job} {C : Calls} {W : World k C}

/-- The lines at which a warp waits for a stage: the tokens' loader (its first six here are for the end), the weights' loader, the matrix unit, the relay. Not here: the lines for steps left over behind turns of four or two, which no thread comes to (`World.rest_no`). -/
def stLs (w r : Nat) : List Nat := bif Nat.beq w 4 then [1233, 1243, 1253, 1263, 1273, 1283, 1395] else bif Nat.beq w 5 then [1711, 1770, 1831, 1892] else bif Nat.beq w 6 then (bif Nat.beq r 0 then [2181, 2280] else [2519, 2546, 2573, 2600]) else []

/-- The updates of a word that says a stage is full, by kind: 0 the tokens' loader arrives, with the bytes of its two copies; 1 the weights' loader, with those of its two; 2 the relay of the pair's second block, at the first block's word only; 3 and 4 the tokens and their scales have come; 5 and 6 the weights and theirs. The weights' loader has two lines for each of its updates in a step: the experts' weights are FP4, the shared expert's FP8. -/
def fullL : List (Nat × Nat) := [(1418, 0), (1756, 1), (1817, 1), (1878, 1), (1939, 1), (1738, 1), (1798, 1), (1859, 1), (1920, 1), (2531, 2), (2558, 2), (2585, 2), (2612, 2), (1413, 3), (1417, 4), (1749, 5), (1810, 5), (1871, 5), (1932, 5), (1731, 5), (1791, 5), (1852, 5), (1913, 5), (1754, 6), (1815, 6), (1876, 6), (1937, 6), (1736, 6), (1796, 6), (1857, 6), (1918, 6)]
/-- Those of a word that says it is empty: 0 the matrix unit's work on it is done, a signal to both blocks; 1 the relay of the second block, at its own word. -/
def emptyL : List (Nat × Nat) := [(2255, 0), (2352, 0), (2533, 1), (2560, 1), (2587, 1), (2614, 1)]

/-- A word: of a stage or an accumulator `s` of block `c`, that it is full (`fill`) or empty. -/
structure SW where
  fill : Bool
  c : Nat
  s : Nat

/-- A stage's word, in the shared array. -/
def SW.off (w : SW) : Nat := (if w.fill then 229472 else 229520) + 8 * w.s
/-- An accumulator's. -/
def SW.offA (w : SW) : Nat := (if w.fill then 229568 else 229584) + 8 * w.s

namespace World

/-- How many stages a thread has waited for. -/
def stp (W : World k C) (t : Thread k) (i : Nat) : Nat := cntL (stLs (wp t) (rk t)) (W.st t) i

open Classical in
/-- The rows of the task of block `c`'s round `n`. -/
noncomputable def rowsAt (W : World k C) (c n : Nat) : Nat := if h : ∃ r, 1 ≤ r ∧ r ≤ 192 ∧ W.Posted c n 5 r then h.choose else 1
/-- The bytes of a tile of tokens: 64 of each row, and of rows up to a multiple of 16. -/
noncomputable def tileB (W : World k C) (c n : Nat) : Nat := 64 * ((rowsAt W c n + 15) / 16 * 16)
open Classical in
/-- Whether the task of block `c`'s round `n` is an expert's, whose weights are FP4. -/
def halfAt (W : World k C) (c n : Nat) : Prop := W.Posted c n 0 1 ∨ W.Posted c n 0 2
open Classical in
/-- The bytes of a tile of weights: 128 rows of 128 numbers, FP4 or FP8. -/
noncomputable def matB (W : World k C) (c n : Nat) : Nat := if halfAt W c n then 8192 else 16384

/-- What an update of kind `j` (`fullL`) adds to the word of block `c` in step `g`: an arrival with the bytes that it announces, or a copy's bytes. -/
noncomputable def updOf (W : World k C) (c g : Nat) : Nat → Upd
  | 0 => .mb 1 ((tileB W c (turnOf W c g) + 1024 : Nat) : Int) | 1 => .mb 1 ((matB W c (turnOf W c g) + 512 : Nat) : Int) | 2 => .mb 1 0
  | 3 => .mb 0 (-(tileB W c (turnOf W c g) : Int)) | 4 => .mb 0 (-1024) | 5 => .mb 0 (-(matB W c (turnOf W c g) : Int)) | _ => .mb 0 (-512)

/-- **The plan of the stages.** Lap `m` of stage `s` is step `6 m + s`. A stage is full when both loaders have arrived and their four copies have come, and, in the pair's first block, when the relay says so of the second. It is empty when the matrix unit's work is done, and, in the second block, the relay has passed that on. The matrix unit waits until the first block's stage is full, the relay until the second's is; a loader waits until its block's is empty. -/
noncomputable def stageP (W : World k C) : Plan SW W.E where
  mode w m := if w.fill then
      .ring (if w.c % 2 = 0 then [tileB W w.c (turnOf W w.c (6 * m + w.s)) + 1024, matB W w.c (turnOf W w.c (6 * m + w.s)) + 512, 0] else [tileB W w.c (turnOf W w.c (6 * m + w.s)) + 1024, matB W w.c (turnOf W w.c (6 * m + w.s)) + 512]) [tileB W w.c (turnOf W w.c (6 * m + w.s)), 1024, matB W w.c (turnOf W w.c (6 * m + w.s)), 512]
    else .ring (if w.c % 2 = 0 then [0] else [0, 0]) []
  arr w m p a := w.s < 6 ∧ ∃ (t : Thread k) (i j : Nat) (i0 : W.E), W.Past t i ∧ i < (W.runs t).length ∧ (W.pc t i, j) ∈ (if w.fill then fullL else emptyL) ∧ stp W t i = 6 * m + w.s + 1 ∧
    (if w.fill then (if j = 2 then rk t = 1 ∧ w.c = ld t.1 else t.1.val = w.c) ∧ p = (if w.c % 2 = 0 ∨ j < 2 then j else j - 1) else (if j = 0 then rk t = 0 ∧ ld t.1 = ld w.c else rk t = 1 ∧ t.1.val = w.c) ∧ p = j) ∧
    Hit W t i w.c w.off (if w.fill then updOf W w.c (6 * m + w.s) j else .mb 1 0) a i0
  wait w m q := w.s < 6 ∧ ∃ (t : Thread k) (i g : Nat) (o : Rd) (sc : Scope) (v : Val), i < (W.runs t).length ∧ t.1.val = w.c ∧ W.pc t i ∈ stLs (wp t) (rk t) ∧ stp W t i = g ∧ g % 6 = w.s ∧
    (if w.fill then wp t = 6 ∧ m = g / 6 + 1 else (wp t = 4 ∨ wp t = 5) ∧ m = g / 6) ∧ W.H.ev q = .own t (t, i) 1 (.acc ⟨mb k w.c w.off, .read (.strong o sc) (.wait (.parity (m % 2 == 0))) v⟩)

/-- The lines at which a lane of the epilogue gives an accumulator back: behind a first product or a second, and two more when a pair's lanes have no rows. -/
def backL : List Nat := [4911, 5685, 6495, 6500]
/-- A lane's number among the pair's 512 of the epilogue. -/
def seatE (t : Thread k) : Nat := 256 * rk t + 32 * (wp t - 8) + ln t

/-- **The plan of the accumulators.** Lap `m` of accumulator `s` is round `2 m + s`. It is full when the matrix unit's work of the round's last step is done, a signal to both blocks, and the block's tokens' loader is through the round; it is empty again when all lanes of the pair's epilogues have given it back. The epilogue waits for the first, the matrix unit for the second, before the round's first step and once more at the end. -/
def accP (W : World k C) : Plan SW W.E where
  mode w _ := .ring (List.replicate (if w.fill then 2 else 512) 0) []
  arr w m p a := w.s < 2 ∧ ∃ (t : Thread k) (i : Nat) (i0 : W.E), W.Past t i ∧ i < (W.runs t).length ∧ rnd W t i = 2 * m + w.s + 1 ∧
    (if w.fill then W.pc t i = 2364 ∧ ld t.1 = ld w.c ∧ p = 0 ∨ W.pc t i = 1442 ∧ t.1.val = w.c ∧ p = 1 else W.pc t i ∈ backL ∧ ld t.1 = w.c ∧ p = seatE t) ∧ Hit W t i w.c w.offA (.mb 1 0) a i0
  wait w m q := w.s < 2 ∧ ∃ (t : Thread k) (i n : Nat) (o : Rd) (sc : Scope) (v : Val), i < (W.runs t).length ∧ t.1.val = w.c ∧ n % 2 = w.s ∧
    (if w.fill then W.pc t i = 3458 ∧ rnd W t i = n + 1 ∧ m = n / 2 + 1 else (W.pc t i = 2138 ∧ rnd W t i = n + 1 ∨ W.pc t i = 2389 ∧ rnd W t i = n) ∧ m = n / 2) ∧
    W.H.ev q = .own t (t, i) 1 (.acc ⟨mb k w.c w.offA, .read (.strong o sc) (.wait (.parity (m % 2 == 0))) v⟩)

/-- **Wait `q` has heard update `a`**, of record `i` of thread `t`, of the barrier word at place `o` of block `c`: `a` comes before `q`, and `q` observes it. If the update releases (each does but the relay's at the first block's word and the epilogue's) and the wait acquires (each does but the tokens' loader's last six and the matrix unit's for an accumulator), they synchronize; else nothing is ordered by the word alone. -/
structure Heard (W : World k C) (t : Thread k) (i c o : Nat) (u : Upd) (a i0 q : W.E) : Prop where
  hit : Hit W t i c o u a i0
  before : W.H.Before a q
  obs : W.H.Obs a q
  sync : W.H.rel a → W.H.acq q → W.H.Sync a q

end World
end Lachesis.MegaMoeEightGpus
