import Kernels.MegaMoeEightGpus.Spots
import Kernels.MegaMoeEightGpus.Ctl
import Kernels.MegaMoeEightGpus.Free
import Kernels.MegaMoeEightGpus.EpiL

/-! # Which bytes of shared memory a line's operands name: what is tried -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

/-- `n` bytes from `v` are a block's own, and none of them from `lo` to `hi`. -/
def clearB (lo hi n v : Nat) : Bool := outside lo hi n v && Nat.ble (v % 2 ^ 24) (2 ^ 20)
/-- What `Z` says of `n` bytes from the value of an operand holds, by trying. -/
def awayB (Z : Nat → Nat → Bool) (p : Nat) (a : Src Nat) (n : Nat) : Bool := (rd (bankAt p) a).any fun t => tryAt p t fun _ _ _ _ v => Z n v
/-- Lines whose addresses a few facts of their own bound: those that free a half of Tensor Memory, at a word of the pair's first block; and the loads from the place held since line 3353. -/
def oddB (Z : Nat → Nat → Bool) (p : Nat) : Bool := (freeL.any (Nat.beq p ·.1) && (List.range 2).all fun b => Z 8 (1024 + 229584 + 8 * b)) ||
  within [(3354, 5767), (6492, 6502)] p && (taps (line p).2).all fun x => (rd (bankAt p) x.src).any fun t => only (ans 3353 0) t && [8, 9, 10, 11, 12, 13, 14, 15].all fun w => (List.range 2).all fun r => (List.range 32).all fun l => Z x.n (t.eval fun _ => at2835 w r l)
/-- `Z` holds of each use of line `p`, but for what its units read. -/
def shutP (Z : Nat → Nat → Bool) (p : Nat) : Bool := (oddB Z p || (taps (line p).2).all fun x => awayB Z p x.src x.n) && ((spots' p).all fun x => awayB Z p x.1 x.2) && match line p with
  | (_, .cpBulk dw _ _ _ _ mb _ _) => decide (dw = .sp .global) || mb.all fun q => awayB Z p q 8
  | (_, .commit a _) => (rd (bankAt p) a).any fun t => tryAt p t fun _ _ _ _ v => Nat.blt v (2 ^ 25) && Z 8 v
  | (_, .stmatrix _ _ a _) => awayB Z p a 16 || within [(3340, 5767), (6492, 6502)] p && (rd (bankAt p) a).any fun t => only (ans 3339 0) t && [8, 9, 10, 11, 12, 13, 14, 15].all fun w => (List.range 2).all fun r => (List.range 32).all fun l => Z 16 (t.eval fun _ => at2818 w r l)
  | _ => true
/-- `Z` holds of all uses of line `p`, or it is of `Ls`; lines that no thread comes to, or that count by an expert's number, are left out. -/
def shutL (Z : Nat → Nat → Bool) (Ls : List Nat) (p : Nat) : Bool := Ls.any (Nat.beq p) || Nat.blt p 24 || Nat.beq (roleAt p) 0 || Nat.beq p 312 || Nat.beq p 460 || shutP Z p
/-- That lines `a` to `a + n` are shut. -/
def shutFrom (Z : Nat → Nat → Bool) (Ls : List Nat) (a n : Nat) : Bool := (List.range n).all fun j => shutL Z Ls (a + j)

theorem shutL_iff {Z : Nat → Nat → Bool} {Ls : List Nat} {p : Nat} : shutL Z Ls p = true ↔ p ∈ Ls ∨ shutL Z [] p = true := by
  have : Ls.any (Nat.beq p) = true ↔ p ∈ Ls := by
    rw [List.any_eq_true]
    exact ⟨fun ⟨q, h1, h2⟩ => by rw [Nat.beq_eq] at h2; exact h2 ▸ h1, fun h => ⟨p, h, by rw [Nat.beq_eq]⟩⟩
  unfold shutL
  simp only [Bool.or_eq_true, this, List.any_nil, Bool.false_eq_true, false_or, or_assoc]
theorem shutFrom_at {Z : Nat → Nat → Bool} {Ls : List Nat} {a n : Nat} (h : shutFrom Z Ls a n = true) {p : Nat} (h1 : a ≤ p) (h2 : p < a + n) : shutL Z Ls p = true := by
  have := List.all_eq_true.1 h (p - a) (List.mem_range.2 (by omega))
  rwa [show a + (p - a) = p by omega] at this
end Lachesis.MegaMoeEightGpus
