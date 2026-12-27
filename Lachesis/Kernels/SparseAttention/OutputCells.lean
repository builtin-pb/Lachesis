import Kernels.SparseAttention.Transfer

/-! # Tensor Memory rows of the four softmax warps -/

namespace Lachesis.SparseAttention.Output
open Front

variable {k : KLaunch} {d : KDecoded} {t : Thread k}

theorem tc_at {a n : Nat} (hw : wp t < 4) (ha : a+n ≤ 512) :
    (env k d t).tcCells .s32x32b false n (tmemAt (2097152*wp t+a) 0 0) 0 =
      some ((List.range n).map fun z => Loc.cell t.1 t.2 (a+z)) := by
  have ht : t.2.val < 128 := by unfold wp at hw; omega
  have eq := Front.locate_lane k d t.1 t.2 0 ha
  rw [Nat.mod_eq_of_lt ht,show 2^16*(32*(t.2.val/32%4))+a = tmemAt (2097152*wp t+a) 0 0 by
    unfold tmemAt wp; omega] at eq
  exact eq

end Lachesis.SparseAttention.Output
