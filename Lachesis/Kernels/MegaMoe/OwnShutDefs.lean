import Kernels.MegaMoe.Reach
import Kernels.MegaMoe.SLast

/-! # Which bytes of shared memory a line's operands name: what is tried -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

/-- `n` bytes from `v` are a block's own, and none of them from `lo` to `hi`. -/
def clearB (lo hi n v : Nat) : Bool := outside lo hi n v && Nat.ble (v % 2 ^ 24) (2 ^ 20)
/-- What `Z` says of `n` bytes from the value of an operand holds, by trying. -/
def awayB (Z : Nat → Nat → Bool) (p : Nat) (a : Src Nat) (n : Nat) : Bool := (rd (bankAt p) a).any fun t => tryAt p t fun _ _ _ _ v => Z n v
/-- Lines whose addresses a few facts of their own bound: the freeing of a tile, the loads of scales, and the loads from the place held since line 2835. -/
def oddB (Z : Nat → Nat → Bool) (p : Nat) : Bool := (mapLs.any (Nat.beq p) && (taps (line p).2).all fun x => Nat.beq x.n 8 && decide ((freeL.find? fun y => Nat.beq p y.1).map (fun y => Src.disp y.2.2.2 32 0) = some x.src)) && ((List.range 2).all fun b => Z 8 (1024 + 205760 + 8 * b)) ||
  [3598, 4234, 4873].any (Nat.beq p) && ((List.range 2).all fun r => (List.range 159).all fun x => Z 2 (r * 2 ^ 24 + 1024 + (27648 + x))) ||
  within [(2836, 5395)] p && (taps (line p).2).all fun x => (rd (bankAt p) x.src).any fun t => only (ans 2835 0) t && [8, 9, 10, 11, 12, 13, 14, 15].all fun w => (List.range 2).all fun r => (List.range 32).all fun l => Z x.n (t.eval fun _ => at2835 w r l)
/-- `Z` holds of each use of line `p`, but for what its units read. -/
def shutP (Z : Nat → Nat → Bool) (p : Nat) : Bool := (oddB Z p || (taps (line p).2).all fun x => awayB Z p x.src x.n) && ((spots' p).all fun x => awayB Z p x.1 x.2) && match line p with
  | (_, .cpBulk dw _ _ _ _ mb _ _) => decide (dw = .sp .global) || mb.all fun q => awayB Z p q 8
  | (_, .commit a _) => (rd (bankAt p) a).any fun t => tryAt p t fun _ _ _ _ v => Nat.blt v (2 ^ 25) && Z 8 v
  | (_, .stmatrix _ _ a _) => awayB Z p a 16 || within [(2819, 5395)] p && (rd (bankAt p) a).any fun t => only (ans 2818 0) t && [8, 9, 10, 11, 12, 13, 14, 15].all fun w => (List.range 2).all fun r => (List.range 32).all fun l => Z 16 (t.eval fun _ => at2818 w r l)
  | _ => true
def shutL (Z : Nat → Nat → Bool) (Ls : List Nat) (p : Nat) : Bool := Ls.any (Nat.beq p) || Nat.blt p 24 || Nat.beq (roleAt p) 0 || Nat.beq p 273 || Nat.beq p 326 || shutP Z p
end Lachesis.MegaMoe
