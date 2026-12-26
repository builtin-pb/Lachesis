import Kernels.GemmSgl.Rules
import Kernels.GemmSgl.Meets
import Kernels.GemmSgl.Copies
import Kernels.GemmSgl.Products

/-! # The ways through the text: what each walk begins and ends with -/

namespace Lachesis.GemmSgl
open Front Flow

variable (k : KLaunch) (t : Thread k)

/-- The registers at the start. -/
def regs0 : Regs := [(0, t.2.val), (1, rk k t.1), (2, cx k t.1), (3, cx k t.1 % 2), (4, cy k t.1 % 2), (5, 0), (6, cy k t.1), (7, 0), (8, k.grid.1), (9, k.grid.2.1)]

/-- The registers behind the cluster's barrier that a role still reads: sizes, scales, the thread's place, the own square; where a row's half of a stage begins (189); the blocks that rows go to, as a mask (191), and those that are told of a stage read (195). -/
def regsOpen : Regs :=
  let r := rk k t.1; let own := fun _ : Nat => 0
  [(8, k.grid.1), (9, k.grid.2.1), (10, 262144), (11, M k), (12, N k), (13, K k), (14, t.2.val), (16, wp t), (23, r), (24, r % 2), (25, mate r), (26, Arr.tokenScale.addr k), (27, field k 1288 4), (28, Arr.weightScale.addr k), (29, field k 1304 4),
   (49, if wp t = 2 ∧ ln t = el t then 1 else 0), (127, ln t), (187, cx k t.1), (189, 8192 * (r / 2)), (191, 5 * 2 ^ (r % 2)), (192, cx k t.1 % 2), (193, cy k t.1 % 2), (195, if wp t = 2 then 0 else 15),
   (208, across2 k t.1 own 0), (209, 0), (210, 0), (211, 1), (212, down2 k t.1 own 0), (265, if turned k then 0 else 1), (283, if wp t = 2 then 0 else 1)]

variable {k t} {d : KDecoded}

/-- What a role's walk shows: `V` squares, whatever the answers that make them so many. -/
def Role (k : KLaunch) (d : KDecoded) (t : Thread k) : Prop := ∀ V, ∃ n, ∀ a, Visits a V → ∀ f : Bool,
  Go k d t a n 346 (m0 (wp t)) 2 { fl := f } (regsOpen k t) (before (wp t) ++ loop (visit k t.1 (wp t) (ln t) (el t) a) V 0 ++ closing k t.1 (wp t) V)

end Lachesis.GemmSgl
