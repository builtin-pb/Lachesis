import Kernels.FA4Causal.Num8
import Kernels.FA4Causal.Slots8

/-! # Warps 8 to 11 with their numbers: what stays the same

A script wrote the steps, the control as in `Walk8a` to `Walk8d`.
-/

namespace Lachesis.FA4Causal.V
open Front Flow

variable {k : KLaunch} {d : KDecoded} {q : Call} {t : Thread k} {W : World}

/-- What stays the same from tile to tile. -/
def heldV8 (k : KLaunch) (q : Call) (t : Thread k) : Regs :=
  [(4, q.queries), (5, q.keys), (6, q.queries * q.heads), (7, q.queries), (8, q.lse), (15, (k.arg 18).field 4 4), (16, q.heads), (17, (k.arg 20).field 8 1), (18, (k.arg 20).field 9 1), (19, (k.arg 20).field 4 4), (20, q.group), (23, (k.arg 22).field 4 4), (24, q.group * q.blocks), (25, (k.arg 24).field 8 1), (26, (k.arg 24).field 9 1), (27, (k.arg 24).field 4 4), (28, max (q.pairs % q.group) 1), (78, adr 96), (87, adr 144), (104, adr 208), (105, adr 192), (114, adr 224), (119, adr answered), (136, adr answerAt), (4642, q.pairs / q.group), (4643, q.group), (4644, q.heads), (4645, q.blocks), (4651, adr (ready 1)), (4658, (k.arg 22).field 8 1), (4659, (k.arg 22).field 9 1), (4682, (k.arg 18).field 8 1), (4683, (k.arg 18).field 9 1), (4700, wd (((q.keys : Int) + 127) / 128)), (4701, (bar_ (wp t - 8)).val), (4702, (bar_ (wp t - 8 + 4)).val), (4703, adr (heeded 1)), (4706, adr (4 * rowOf (wp t) (ln t))), (4709, Act.tcAdr (wp t) 256), (4728, adr (summed 1)), (4729, adr (sent 1)), (4734, adr (laid 1)), (4735, rowOf (wp t) (ln t)), (4737, adr noted), (4718, adr (pieceAt 0 (rowOf (wp t) (ln t)) 0)), (4738, adr (pieceAt 0 (rowOf (wp t) (ln t)) 1)), (4739, adr (pieceAt 0 (rowOf (wp t) (ln t)) 2)), (4740, adr (pieceAt 0 (rowOf (wp t) (ln t)) 3)), (4741, adr (pieceAt 0 (rowOf (wp t) (ln t)) 4)), (4742, adr (pieceAt 0 (rowOf (wp t) (ln t)) 5)), (4743, adr (pieceAt 0 (rowOf (wp t) (ln t)) 6)), (4744, adr (pieceAt 0 (rowOf (wp t) (ln t)) 7)), (4733, adr (pieceAt 1 (rowOf (wp t) (ln t)) 0)), (4745, adr (pieceAt 1 (rowOf (wp t) (ln t)) 1)), (4746, adr (pieceAt 1 (rowOf (wp t) (ln t)) 2)), (4747, adr (pieceAt 1 (rowOf (wp t) (ln t)) 3)), (4748, adr (pieceAt 1 (rowOf (wp t) (ln t)) 4)), (4749, adr (pieceAt 1 (rowOf (wp t) (ln t)) 5)), (4750, adr (pieceAt 1 (rowOf (wp t) (ln t)) 6)), (4751, adr (pieceAt 1 (rowOf (wp t) (ln t)) 7)), (4753, sc k)]
end Lachesis.FA4Causal.V
