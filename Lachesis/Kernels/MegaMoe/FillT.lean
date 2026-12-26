import Kernels.MegaMoe.LoadV
import Kernels.MegaMoe.Numbers

/-! # What the matrix unit takes from the stages: the notions

Step `q` of a pair's round `n` takes from stage `(16 n + q) % 5` of each block: 128 columns of 128 rows of the task's matrix, or of the block's half of the 240 rows of tokens; and their scales. A row's 128 bytes lie swung by the row's number (`swung`), as the tile's map has them and the multiply's descriptor takes them. -/

namespace Lachesis.MegaMoe
open Front Exec World

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

/-- Where byte `z` of row `m` of a tile stands among the tile's bytes: its 16 bytes are exchanged by the row's number. -/
def swung (m z : Nat) : Nat := 128 * m + (z ^^^ (16 * (m % 8)))

namespace World
/-- Whatever read `r` has at place `l` is the byte `v`. -/
def Finds (W : World k d C) (r : W.E) (l : Loc) (v : Nat) : Prop := ∀ p, (W.H.fp r)[p]? = some l → (W.H.rv r).part 8 p = some v

/-- **Read `r` is the matrix unit's in step `q` of round `n`**, whose task is of kind `kd`, for block `b` of rows, slice `s` and expert `e`; and `c` is a block of its pair. -/
structure Step (W : World k d C) (r : W.E) (c n q kd b s e : Nat) : Prop where
  read : ∃ (i0 : W.E) (t : Thread k) (i j : Nat) (y : Ev Loc) (a : Access Loc W.E .unit), W.H.ev i0 = .own t (t, i) j y ∧ W.H.ev r = .unit i0 a ∧ wp t = 6 ∧ stp W t i = 16 * n + q + 1 ∧ ld c = ld t.1 ∧ W.Job t.1 n kd b s ∧ Posted W t.1 n 1 e
  step : q < 16
  kind : kd ≠ 0

end World
end Lachesis.MegaMoe
