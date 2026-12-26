import Kernels.GemmListener.Rules
import Kernels.GemmListener.Meets
import Kernels.GemmListener.Copies
import Kernels.GemmListener.Products

/-! # The ways through the text: what each walk begins and ends with -/

namespace Lachesis.GemmListener
open Front Flow

variable (k : KLaunch) (t : Thread k)

/-- The registers at the start. -/
def regs0 : Regs := [(0, t.2.val), (1, rk k t.1), (2, cx k t.1), (3, cx k t.1 % 2), (4, cy k t.1 % 2), (5, 0), (6, cy k t.1), (7, 0), (8, k.grid.1), (9, k.grid.2.1)]

/-- The registers behind the cluster's barrier that a role still reads: sizes, scales, the thread's place, the own square; the blocks that rows go to, as a mask (193), those that are told of a stage read (197) and of a tile's sums (198). -/
def regsOpen : Regs :=
  let r := rk k t.1; let own := fun _ : Nat => 0
  [(8, k.grid.1), (9, k.grid.2.1), (10, 262144), (11, M k), (12, N k), (13, K k), (14, t.2.val), (16, wp t), (23, r), (24, r % 2), (25, mate r), (27, Arr.tokenScale.addr k), (28, field k 1288 1), (30, Arr.weightScale.addr k), (31, field k 1304 1),
   (52, if wp t = 2 ∧ ln t = el t then 1 else 0), (130, ln t), (191, cx k t.1), (193, 5 * 2 ^ (r % 2)), (194, cx k t.1 % 2), (195, cy k t.1 % 2), (197, if wp t = 2 then 0 else 15), (198, if wp t = 0 then 3 * 2 ^ (r / 2 * 2) else 0),
   (217, across2 k t.1 own 0), (218, 0), (219, 0), (221, down2 k t.1 own 0), (278, field k 1968 4), (296, if wp t = 2 then 0 else 1)]

variable {k t} {d : KDecoded}

/-- What a role's walk shows: `V` squares, whatever the answers that make them so many. -/
def Role (k : KLaunch) (d : KDecoded) (t : Thread k) : Prop := ∀ V, ∃ n, ∀ a, Visits a V → ∀ f : Bool,
  Go k d t a n 360 (m0 (wp t)) 2 { fl := f } (regsOpen k t) (before (wp t) ++ loop (visit k t.1 (wp t) (ln t) (el t) a) V 0 ++ closing k t.1 (wp t) V)

end Lachesis.GemmListener
