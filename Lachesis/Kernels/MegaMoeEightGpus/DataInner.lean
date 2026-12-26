import Kernels.MegaMoeEightGpus.DataDef

/-! # The places between the products, by task, block, row and number

Rows `y` of a tile, below 192, go to the pair's two half blocks of warps by 96; a warp group takes 32 of them a round, in four pieces of eight; a lane has rows `2 v` and `2 v + 1` of a piece. -/

namespace Lachesis.MegaMoeEightGpus.Num
open Lachesis.MegaMoeEightGpus Front Flow Warp Exec World

variable {k : Job} {C : Calls} {W : World k C} {own : Bool} {p q x c : Nat}

/-- Where number `z` of the 64 that block `r` of a pair makes of row `y` of tile `b` in the task for slice `s` stands; and where its two scales do. -/
def innerAt (own : Bool) (b s r y z : Nat) : Nat := (fieldOf own).inner + 3072 * (192 * b + y) + (64 * (2 * s + r) + z)
def scaleIn (own : Bool) (b s r y z : Nat) : Nat := (fieldOf own).scaleAt (fieldOf own).innerScale (192 * b + y) (4 * s + 2 * r + z)
/-- The piece in which row `y` of a tile is made. -/
def pieceOf (y : Nat) : Nat := 4 * (y % 96 / 32) + y % 32 / 8
end Lachesis.MegaMoeEightGpus.Num
