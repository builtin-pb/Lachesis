import Kernels.Gemm.Rules
import Kernels.Gemm.Meets
import Kernels.Gemm.Copies
import Kernels.Gemm.Products

/-! # The ways through the text: what each walk begins and ends with -/

namespace Lachesis.Gemm
open Front Flow

variable (k : KLaunch) (t : Thread k)

/-- The registers at the start. -/
def regs0 : Regs := [(0, t.2.val), (1, rk k t.1), (2, cx k t.1), (3, cx k t.1 % 2), (4, cy k t.1 % 2), (5, 0), (6, cy k t.1), (7, 0), (8, k.grid.1), (9, k.grid.2.1)]

/-- The registers behind the cluster's barrier that a role still reads: sizes, scales, the thread's place, the own square; the way to the mate's window (199, 204: with the place of the rows' half for rank 3) and the blocks that rows go to, as masks (207, 211); those that are told of a stage read (215) and of a tile's sums (216). -/
def regsOpen : Regs :=
  let r := rk k t.1; let own := fun _ : Nat => 0
  [(8, k.grid.1), (9, k.grid.2.1), (10, 262144), (11, M k), (12, N k), (13, K k), (14, t.2.val), (16, wp t), (23, r), (24, r % 2), (25, mate r), (27, Arr.tokenScale.addr k), (28, field k 1288 1), (30, Arr.weightScale.addr k), (31, field k 1304 1),
   (54, if r % 2 = 0 ∧ wp t = 2 ∧ ln t = el t then 1 else 0), (132, ln t), (193, down2 k t.1 own 0), (194, r % 2), (199, (mate r * 2 ^ 24 + 2 ^ 32 - r * 2 ^ 24) % 2 ^ 32), (203, if r = 3 then 8192 else 0), (204, ((mate r * 2 ^ 24 + 2 ^ 32 - r * 2 ^ 24) % 2 ^ 32 + if r = 3 then 8192 else 0) % 2 ^ 32),
   (207, 2 ^ (r + 1)), (211, if r % 2 = 0 then 2 ^ (r + 1) else 5), (212, cx k t.1 % 2), (213, cy k t.1 % 2), (215, if wp t = 0 then (if r = 0 then 11 else if r = 2 then 14 else 10) else 0), (216, if wp t = 0 then 3 * 2 ^ (r / 2 * 2) else 0),
   (240, across2 k t.1 own 0), (241, 0), (242, 0), (300, field k 1968 4), (318, if wp t = 2 then 0 else 1)]

variable {k t} {d : KDecoded}

/-- What a role's walk shows: `V` squares, whatever the answers that make them so many. -/
def Role (k : KLaunch) (d : KDecoded) (t : Thread k) : Prop := ∀ V, ∃ n, ∀ a, Visits a V → ∀ f : Bool,
  Go k d t a n 381 (m0 (wp t)) 2 { fl := f } (regsOpen k t) (before (wp t) ++ loop (visit k t.1 (wp t) (ln t) (el t) a) V 0 ++ closing k t.1 (wp t) V)

end Lachesis.Gemm
