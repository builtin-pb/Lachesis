import Kernels.MegaMoe.CountR
import Kernels.MegaMoe.Ext
import Kernels.MegaMoe.Put

/-! # Tables: a thread's one line at the word of its group's registers; which bytes of the buffer the lines touch -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

/-- A group's line. -/
def maxL (g : Nat) : Nat := bif Nat.beq g 0 then 250 else bif Nat.beq g 1 then 245 else 2731
def maxLs : List Nat := [245, 250, 2731]
/-- The lines from a group's on, from which no way leads back to it. -/
def maxS (g : Nat) : List (Nat × Nat) := match g with | 0 => [(251, 5930)] | 1 => [(246, 5930)] | _ => [(2732, 5924), (5929, 5930)]
def shutS (S : List (Nat × Nat)) : Bool := S.all fun (a, b) => (List.range (b - a)).all fun j => (Warp.succs (a + j) (line (a + j)).1 (line (a + j)).2).all fun q => within S q || Nat.beq q len
theorem shut0 : shutS (maxS 0) = true := by decide +kernel
theorem shut1 : shutS (maxS 1) = true := by decide +kernel
theorem shut2 : shutS (maxS 2) = true := by decide +kernel
theorem maxS_at : ∀ g < 4, maxL g ∈ maxLs ∧ within (maxS g) (maxL g + 1) = true ∧ within (maxS g) (maxL g) = false ∧ maxL g + 1 < len := by decide

/-- Lines behind a group's: behind line 246 for the second, to which its warps come by line 245 alone. -/
def maxD (g : Nat) : List (Nat × Nat) := match g with | 0 => [(251, 1170), (5924, 5930)] | 1 => [(247, 248), (1170, 2731), (5873, 5923)] | _ => [(2732, 5873)]
theorem dom0 : domOk 250 (maxD 0) = true := by decide +kernel
theorem dom1 : domOk 246 (maxD 1) = true := by decide +kernel
theorem dom2 : domOk 2731 (maxD 2) = true := by decide +kernel
theorem pot1 : ∀ r ∈ List.range' 8 8, ∀ q < len, potR (tab [(0, 246, 0), (246, 247, 1)]) [(245, 1)] r q = true := tabR_ok (by decide +kernel)
theorem exits_at : ((predT 5923).all fun p => Nat.ble 24 p && Nat.blt p 5923 && (List.range 32).all fun j => !(roleAt p).testBit j || within (maxD (j / 8)) p) = true ∧ roleAt 5929 = 0 := by decide +kernel
theorem max_lines : ((List.range len).all fun p => match line p with | (g, .setmaxnreg) => g.isNone && maxLs.any (Nat.beq p) && (List.range 32).all fun j => !(roleAt p).testBit j || Nat.beq (maxL (j / 8)) p | (_, .relinquish) | (_, .casSpin ..) => false | (_, .bar _ _ f) => decide (f = .sync) | _ => !maxLs.any (Nat.beq p)) = true := by decide +kernel
/-- Where a line may end a thread. -/
theorem ends : ((List.range len).all fun p => match line p with | (none, .exit) => Nat.beq p 5923 || Nat.beq p 5929 | (_, .trap) => Nat.beq p 2738 | (_, .bra q) => Nat.blt q len && Nat.blt (p + 1) len && (match line p with | (none, _) | (some (_, true), _) => true | _ => false) | (_, i) => Lachesis.MegaMoe.plain i && Nat.blt (p + 1) len) = true := by decide +kernel


/-- **The bytes of the buffer that are used in common**: the blocks' words; the table of rows; who gave a row; the pool, its scales and weights, and all behind it. -/
def regs : List (Nat × Nat) := [(0, 28), (28, 60), (128, 136), (768, 896), (17152, 17280), (33536, 33664), (37632, 37984), (4231936, 4232288), (8426240, 8426944), (16814848, 16815200), (21009152, 21013472), (21140224, 22246144), (155357952, 155611392), (192314112, 371311872)]
/-- A plain load. -/
def ldW : Instr Nat → Bool | .ld .weak .. => true | _ => false
/-- A line's bytes lie in one of them, or it only reads in the host's part: the rows, their scales, experts and weights. -/
def regOk (p : Nat) : Bool := (gtaps (line p).2).isEmpty || byHand.any (Nat.beq p) || Nat.beq p 627 || Nat.ble 118 p && (((consAt (allAt facts (ranges ++ owed) p) p).any fun c => Nat.blt c.hi c.lo) ||
  (gtaps (line p).2).all fun x => Nat.ble x.2 16 && (rd (bankAt p) x.1).any fun t => (rngAt (allAt facts (ranges ++ owed) p) p [] t).any fun r =>
    (regs.any fun (lo, hi) => Nat.ble x.2 hi && r.le ⟨1, lo, hi - x.2, 1, 0⟩) || ldW (line p).2 && r.le ⟨1, 155611392, 192314112 - x.2, 1, 0⟩)
theorem regs1 : ((List.range' 0 2800).all regOk) = true := by decide +kernel
theorem regs2 : ((List.range' 2800 1700).all regOk) = true := by decide +kernel
theorem regs3 : ((List.range' 4500 1430).all regOk) = true := by decide +kernel
theorem regs_ok {p : Nat} (hp : p < len) : regOk p = true := by
  unfold len at hp
  rcases Nat.lt_or_ge p 2800 with h | h
  · exact List.all_eq_true.1 regs1 p (List.mem_range'_1.2 (by omega))
  rcases Nat.lt_or_ge p 4500 with h' | h'
  · exact List.all_eq_true.1 regs2 p (List.mem_range'_1.2 (by omega))
  · exact List.all_eq_true.1 regs3 p (List.mem_range'_1.2 (by omega))
theorem put_regs : ∀ x ∈ putL, ∃ r ∈ regs, r.1 ≤ x.2.1 ∧ x.2.2 ≤ r.2 := by decide
theorem hand_zero : ∀ p ∈ second ++ outLs, zeroSt p = false := by decide +kernel

end Lachesis.MegaMoe
