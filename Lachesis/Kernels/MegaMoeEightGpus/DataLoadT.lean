import Kernels.MegaMoeEightGpus.StageT
import Kernels.MegaMoeEightGpus.Loop

/-! # What the loaders name: the tile of their task's matrix, or of its rows

A copy of the weights' loader names 128 columns of 128 rows of its task's matrix, and one column of their scales; the tokens' loader the block's half of the tile's rows, and a column of the whole tile's scales. Each is tried on all the numbers that a task can have. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp

set_option maxRecDepth 100000

/-- The weights' copies, by their place among the turn's four steps, and whether FP4 (an expert's) or FP8; and those of the scales. -/
def wL : List (Nat × Nat × Bool) := [(1749, 0, true), (1810, 1, true), (1871, 2, true), (1932, 3, true), (1731, 0, false), (1791, 1, false), (1852, 2, false), (1913, 3, false)]
def wscL : List (Nat × Nat × Bool) := [(1754, 0, true), (1815, 1, true), (1876, 2, true), (1937, 3, true), (1736, 0, false), (1796, 1, false), (1857, 2, false), (1918, 3, false)]
/-- The loader's numbers: rank, kind, expert, slice, rows and columns of the matrix, and the turn's first step. -/
def lbσ (r kd e s n m q : Nat) : Valuation := fun u =>
  bif Nat.beq u 0 then r else bif Nat.beq u (ans 1638 0) then kd else bif Nat.beq u (ans 1638 1) then e else bif Nat.beq u (ans 1638 3) then s else bif Nat.beq u (ans 1639 0) then n else bif Nat.beq u (ans 1639 1) then m else q
/-- An operand of rank, slice and rows, tried on all of them; one of the step; and one of kind, expert, columns and step. -/
def rowOp (p : Nat) (c : Src Nat) (f : Nat → Nat → Nat → Nat) : Bool := (rd (bankAt p) c).any fun t => usesOnly [0, ans 1638 3, ans 1639 0] t && (List.range 2).all fun r => [(6144, 24), (7168, 28)].all fun (n, S) => (List.range S).all fun s => Nat.beq (t.eval (lbσ r 0 0 s n 0 0)) (f r s n)
def stepOp (p : Nat) (c : Src Nat) (f : Nat → Nat) : Bool := (rd (bankAt p) c).any fun t => usesOnly [125089] t && (List.range 14).all fun q => Nat.beq (t.eval (lbσ 0 0 0 0 0 0 (4 * q))) (f (4 * q))
def expertOp (p : Nat) (c : Src Nat) (own : Bool) : Bool := (rd (bankAt p) c).any fun t => bif own then sameT (strip t) (.lit 0) else sameT (strip t) (.var (ans 1638 1))
def colOp (p : Nat) (c : Src Nat) (f : Nat → Nat → Nat → Nat → Nat) : Bool := (rd (bankAt p) c).any fun t => usesOnly [ans 1638 0, ans 1638 1, ans 1639 1, 125089] t &&
  [(1, 7168), (2, 3072), (3, 7168), (4, 3072)].all fun (kd, m) => (List.range (m / 512)).all fun q => (List.range 48).all fun e => Nat.beq (t.eval (lbσ 0 kd e 0 0 m (4 * q))) (f kd e m (4 * q))
def wOk (x : Nat × Nat × Bool) : Bool := match line x.1 with
  | (none, .cpBulk .cluster (.sp .global) _ _ (.tile [[c0, c1, c2, c3]]) _ none false) => stepOp x.1 c0 (fun q => 128 * (q + x.2.1)) && rowOp x.1 c1 (fun r s n => (256 * s + 128 * r) % (n / 2)) && rowOp x.1 c2 (fun r s n => (256 * s + 128 * r) / (n / 2)) && expertOp x.1 c3 (!x.2.2)
  | _ => false
def wscOk (x : Nat × Nat × Bool) : Bool := match line x.1 with
  | (none, .cpBulk .cluster (.sp .global) _ _ (.tile [[c0, c1]]) _ none false) => rowOp x.1 c0 (fun r s _ => 256 * s + 128 * r) && colOp x.1 c1 (fun kd e m q => q + x.2.1 + if kd < 3 then m / 128 * e else 0)
  | _ => false
theorem w_ok : wL.all wOk = true := by decide +kernel
theorem wsc_ok : wscL.all wscOk = true := by decide +kernel

end Lachesis.MegaMoeEightGpus
