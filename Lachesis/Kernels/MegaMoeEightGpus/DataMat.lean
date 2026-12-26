import Kernels.MegaMoeEightGpus.DataMap
import Kernels.MegaMoeEightGpus.StageC1

/-! # What the matrix unit takes from the stages

Step `q` of a pair's round `n` is its step `g = begins W c n + q`, and takes from stage `g % 6` of each block: 128 columns of 128 rows of the task's matrix, or of the block's half of the tile's rows; and their scales. A row's 128 bytes lie swung by the row's number (`swung`), as the tile's map has them and the multiply's descriptor takes them. FP4 numbers take the first eight of each sixteen bytes, two to a byte. -/

namespace Lachesis.MegaMoeEightGpus
open Front Exec World

variable {k : Job} {C : Calls} {W : World k C}

namespace World
/-- **Read `r` is the matrix unit's in step `q` of round `n`**, whose task is of kind `kindOf own second`, for tile `b` of `h` rows, slice `s` and expert `e`; and `c` is a block of its pair. -/
structure Step (W : World k C) (r : W.E) (c n q : Nat) (own second : Bool) (b s e h : Nat) : Prop where
  read : ∃ (i0 : W.E) (t : Thread k) (i j : Nat) (y : Ev Loc) (a : Access Loc W.E .unit), W.H.ev i0 = .own t (t, i) j y ∧ W.H.ev r = .unit i0 a ∧ wp t = 6 ∧ stp W t i = begins W t.1 n + q + 1 ∧ ld c = ld t.1 ∧ W.Tasked t.1 n (kindOf own second) b s ∧ W.Posted t.1 n 1 e ∧ W.Posted t.1 n 5 h
  step : q < wideOf second / 128
end World

/-- Byte `z` of row `h` of expert `e`'s matrix, or of the shared expert's: a number each in FP8, two in FP4. -/
def matByte (k : Job) (own second : Bool) (e h z : Nat) : Nat :=
  given k.S (tensor k.j k.r (matOf own second)) (if own then h * wideOf second + z else (e * highOf second + h) * (wideOf second / 2) + z)
end Lachesis.MegaMoeEightGpus
