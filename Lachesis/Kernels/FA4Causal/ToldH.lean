import Kernels.FA4Causal.Tell
import Kernels.FA4Causal.Num0

/-! # Warps 0 to 7 with their numbers: what stays the same

A script wrote the steps, the control as in `Walk0a` to `Walk0d`.
-/

namespace Lachesis.FA4Causal.V
open Front Flow

variable {k : KLaunch} {d : KDecoded} {q : Call} {t : Thread k} {W : World}

/-- What stays the same from tile to tile. -/
def heldV (k : KLaunch) (q : Call) (t : Thread k) : Regs :=
  [(0, t.2.val), (4, q.queries), (5, q.keys), (17, (k.arg 20).field 8 1), (18, (k.arg 20).field 9 1), (19, (k.arg 20).field 4 4), (23, (k.arg 22).field 4 4), (24, q.group * q.blocks), (25, (k.arg 24).field 8 1), (26, (k.arg 24).field 9 1), (27, (k.arg 24).field 4 4), (30, adr 0), (36, wp t), (119, adr answered), (136, adr answerAt), (1000, q.pairs / q.group), (1001, q.heads), (1002, q.blocks), (1003, ind (3 < wp t)), (1011, (k.arg 22).field 8 1), (1012, (k.arg 22).field 9 1), (1040, wd (((q.keys : Int) + 127) / 128)), (1043, (bar_ (wp t)).val), (1044, adr noted), (1047, sc k), (1048, AluOp.apply (.pack 32) [sc k, sc k])]
end Lachesis.FA4Causal.V
