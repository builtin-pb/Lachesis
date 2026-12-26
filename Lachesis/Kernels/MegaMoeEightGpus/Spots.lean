import Kernels.MegaMoeEightGpus.Room
import Kernels.MegaMoeEightGpus.Held
import Kernels.MegaMoeEightGpus.Const
import Kernels.MegaMoeEightGpus.Ops

/-! # Where the copies and the allocation write shared memory -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

theorem add_low (x : Nat) : (x % 2 ^ 32 % 2 ^ 32 % 2 ^ 64 + 0) % 2 ^ 64 = x % 2 ^ 32 := by omega

/-! ## Places outside a range -/

theorem outside_no {lo hi n v j c o : Nat} (h : outside lo hi n v = true) (hn : n ≤ 1024 + lo) (hj : j < n) (he : v + j = adr c o) (h1 : lo ≤ o) (h2 : o < hi) (h3 : o < smBytes) : False := by
  simp only [outside, Bool.and_eq_true, Bool.or_eq_true, ble_dec, decide_eq_true_eq] at h
  rw [adr_def] at he
  unfold smBytes at h3
  omega

/-- The copies of tokens and weights; the others copy scales. -/
def big (p : Nat) : Bool := [1413, 1480, 1497, 1541, 1560, 1603, 1616, 1731, 1749, 1791, 1810, 1852, 1871, 1913, 1932].any (Nat.beq p)
/-- What the lines that `taps` does not list write by addresses of their own: the operand, and how many bytes at most. -/
def spots' (p : Nat) : List (Src Nat × Nat) := match (line p).2 with
  | .cpBulk .cluster _ dst _ (.bytes _) _ _ _ => [(dst, 7168)]
  | .cpBulk .cluster _ dst _ _ _ _ _ => [(dst, bif big p then 16384 else 1024)]
  | .alloc a _ => [(a, 4)]
  | _ => []

/-- All of these but the allocation's lie apart from the control words and the allocation's word. -/
theorem spots_away : ((List.range len).all fun p => match (line p).2 with | .alloc a _ => Nat.beq p 146 && awayFrom 229376 229760 p ⟨a, 4, true, true⟩ | _ => (spots' p).all fun x => awayFrom 229376 229764 p ⟨x.1, x.2, true, true⟩) = true := by decide +kernel
theorem taps_small : ((List.range len).all fun p => (taps (line p).2).all fun x => Nat.ble x.n 16384) = true := by decide +kernel
/-- The number that a copy's map is the address of. -/
def mapv (p : Nat) (src : Src Nat) : Option Nat := (rd (bankAt p) src).bind mapT
def spanOk (p : Nat) (src : Src Nat) : Span Nat → Bool
  | .bytes x => ((rd (bankAt p) x).any fun t => tryAt p t fun _ _ _ _ v => Nat.ble (v % 2 ^ 32) 7168)
  | .tile [_] => (mapv p src).any fun v => big p || Nat.beq p 1417 && Nat.beq v 119200 || within [(1450, 1631), (1672, 1952)] p && Nat.beq v 124832
  | _ => false
/-- Where a lane of the epilogue keeps what it stores. -/
def at2818 (w r l : Nat) : Nat := r * 2 ^ 24 + 1024 + 8192 * ((w - 8) / 4) + ((4096 * (w % 4 / 2)) ||| (128 * (l % 8))) + 16 * ((4 * (w % 2) + l / 8) ^^^ (l % 8))
theorem held2818 : heldOk 3339 [(3340, 5767), (6492, 6502)] at2818 = true := by decide +kernel
/-- The copies: into the pair's shared memory from the device's, or out of it. -/
def bulkOk (p : Nat) : Bool := match line p with
  | (_, .cpBulk dw sw _ src sz _ cm g) => cm.isNone && !g && Nat.ble 24 p && Nat.blt p tlen && (decide (dw = .sp .global) || decide (dw = .cluster) && decide (sw = .sp .global) && spanOk p src sz)
  | _ => true
theorem bulks : ((List.range len).all bulkOk) = true := by decide +kernel
/-- How far behind what line 3339 gave a lane its transposed store lies, by the operand's term. -/
def stmFar (t : Term) : Option Nat := match t with
  | .disp (.unary (.cvt 64 32 false) (.binary (.add 32) (.var v) (.lit x))) 64 0 => bif Nat.beq v (ans 3339 0) && Nat.ble x 65536 then some x else none
  | _ => none
theorem stmFar_ok {t : Term} {x : Nat} (h : stmFar t = some x) (ρ : Valuation) : t.eval ρ = (ρ (ans 3339 0) + x) % 2 ^ 32 ∧ x ≤ 65536 := by
  unfold stmFar at h
  split at h
  · rename_i v y
    cases hc : Nat.beq v (ans 3339 0) && Nat.ble y 65536 with
    | false => rw [hc] at h; cases h
    | true =>
      rw [hc] at h; cases h
      rw [Bool.and_eq_true, Nat.beq_eq, ble_dec, decide_eq_true_eq] at hc
      refine ⟨?_, hc.2⟩
      rw [← hc.1, show (0 : Int) = ((0 : Nat) : Int) from rfl]
      simp only [Term.eval, ofInt_add, op_cvt, op_add]
      exact add_low _
  · cases h
/-- A lane's place, near its block's first bytes. -/
theorem at2818_low : ([8, 9, 10, 11, 12, 13, 14, 15].all fun w => (List.range 2).all fun r => (List.range 32).all fun l => Nat.ble (r * 2 ^ 24 + 1024) (at2818 w r l) && Nat.blt (at2818 w r l) (r * 2 ^ 24 + 1024 + 16384)) = true := by decide +kernel
/-- The transposed stores are the warps' of the epilogue, by such places or by others apart from the control words. -/
theorem stm_lines : ((List.range len).all fun p => match line p with
  | (_, .stmatrix n tr a xs) => tr && (Nat.beq n 1 || Nat.beq n 2) && Nat.ble xs.length 4 && Nat.ble 24 p && Nat.blt p tlen && tryAt p (.lit 0) (fun w _ _ _ _ => Nat.ble 8 w) && (awayFrom 229376 229764 p ⟨a, 16, false, true⟩ || within [(3340, 5767), (6492, 6502)] p && ((rd (bankAt p) a).bind stmFar).isSome)
  | _ => true) = true := by decide +kernel
theorem c1423 : constOk 119200 1328 [1572864, 3932160, 5242880, 2883584] = true := by decide +kernel
theorem c1721 : constOk 124832 1671 [2097152, 4456448, 5767168, 3407872] = true := by decide +kernel
theorem dom1423 : domOk 1328 [(1329, 1450)] = true := by decide +kernel
theorem dom1721 : domOk 1671 [(1450, 1631), (1672, 1952)] = true := by decide +kernel

end Lachesis.MegaMoeEightGpus
