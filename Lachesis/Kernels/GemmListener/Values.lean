import Kernels.GemmListener.Place
import Kernels.GemmListener.Bound

/-! # What the threads reckon

From the sums that the tensor cores leave to the words of the store buffers, each number by its place in the result.
-/

namespace Lachesis.GemmListener
open Front

variable {k : KLaunch} {d : KDecoded} {E : Type} {W : World k d E} {u : Thread k} {i v q j : Nat} {x : Entry} {rc : Rec}

/-- The row of the result that a storing thread has in square `v`, and the first column of quarter `q`. -/
def World.row (W : World k d E) (u : Thread k) (v : Nat) : Nat := ownRow k u.1 (W.ans (World.clu u)) v + (32 * (wp u - 4) + ln u)
def World.col (W : World k d E) (u : Thread k) (v q : Nat) : Nat := firstCol k u.1 (W.ans (World.clu u)) v + 32 * q

end Lachesis.GemmListener
