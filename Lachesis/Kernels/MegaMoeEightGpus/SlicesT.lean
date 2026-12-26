import Kernels.MegaMoeEightGpus.PoolVT
import Kernels.MegaMoeEightGpus.BarT

/-! # The words by which slices are counted: their lines, and what stands before and behind the farewell: the tables -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp

set_option maxRecDepth 100000

/-- The words of the tiles and of the slices: from where to where, their size, the line that updates them, and the one that polls them. The poll at 658 of the second is never come to. -/
def wordsT : List (Nat × Nat × Nat × Nat × Nat) := [(37632, 40192, 4, 776, 1342), (4231936, 4234496, 4, 5186, 658), (8426240, 8431360, 8, 5183, 1387), (16814848, 16817408, 4, 5205, 3487), (21009152, 21013472, 4, 5176, 1348)]

/-- A clearing: a plain store of 0. -/
def zeroSt (p : Nat) : Bool := match line p with | (none, .st .weak (.sp .global) _ _ [.imm 0]) => true | _ => false

theorem words_lines : (wordsT.all fun (lo, hi, s, U, P) => Nat.beq (lo % 8) 0 && Nat.beq (hi % 8) 0 && (askT ++ wipeT).all fun (p, a, b) => Nat.ble b lo || Nat.ble hi a || Nat.beq p U || Nat.beq p P || zeroSt p && Nat.beq a lo && Nat.beq b hi) = true := by decide +kernel
theorem U_lines : (wordsT.all fun (_, _, s, U, _) => match line U with | (none, .red (.strong (.relaxed, _) .gpu) (.sp .global) s' 1 (.alu o) _ [_]) => Nat.beq s' s && Nat.beq (AtomOp.alu o).arity 1 | _ => false) = true := by decide +kernel
theorem wipe_lines : (wipeT.all fun (p, lo, _) => match line p with | (none, .st .weak (.sp .global) s a [.imm 0]) => (gtaps (line p).2).all fun x => Nat.beq x.2 s && wordsT.any fun w => Nat.beq w.1 lo && Nat.beq w.2.2.1 s | _ => false) = true := by decide +kernel
theorem epi_fore : ∀ q < tlen, potOk (tab [(0, 286, 0), (1088, 1095, 0), (1102, 1107, 0), (3249, 3256, 0), (3257, 5778, 0), (6492, 6502, 0)]) [(5777, 1)] q = true := tab_ok (by decide +kernel)
theorem la_fore : ∀ q < tlen, potOk (tab [(0, 286, 0), (1088, 1092, 0), (1211, 1227, 0), (1288, 1450, 0)]) [(1286, 1), (2392, 1), (3247, 1), (5774, 1), (6485, 1)] q = true := tab_ok (by decide +kernel)
theorem role_ok : ((List.range' 3257 2520 ++ List.range' 6492 10).all fun p => (List.range 16).all fun w => (List.range 2).all fun r => !(roleAt p).testBit (2 * w + r) || Nat.ble 8 w) = true ∧ ((List.range' 1211 239).all fun p => (List.range 16).all fun w => (List.range 2).all fun r => !(roleAt p).testBit (2 * w + r) || Nat.beq w 4) = true ∧
    ((List.range' 785 303).all fun p => (List.range 16).all fun w => (List.range 2).all fun r => !(roleAt p).testBit (2 * w + r) || Nat.blt w 4) = true := by decide +kernel
end Lachesis.MegaMoeEightGpus
