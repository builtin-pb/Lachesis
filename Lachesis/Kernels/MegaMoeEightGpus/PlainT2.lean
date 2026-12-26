import Kernels.MegaMoeEightGpus.Hits
import Kernels.MegaMoeEightGpus.Site

/-! # Tables: where lines update barriers, and of what kinds lines are -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

/-- The operands at which lines update barriers. -/
def mbOps (p : Nat) : List (Src Nat) := match (line p).2 with
  | .arrive _ _ _ a _ _ => [a] | .stAsync _ _ _ q => [q] | .cpBulk _ _ _ _ _ (some q) _ _ => [q] | .commit a _ => [a] | _ => []
/-- Every such address lies among the barriers, from 229,440 to 229,760; the last four by hand. -/
def mbOk (p : Nat) : Bool := (mbOps p).all fun q => Nat.ble 24 p && Nat.blt p 6503 && (rd (bankAt p) q).any fun t => tryAt p t fun _ _ _ _ v => Nat.ble 230464 (v % 2 ^ 24) && Nat.ble (v % 2 ^ 24 + 8) 230784
/-- The lines that update one. -/
def mbL : List Nat := [680, 681, 1192, 1199, 1203, 1293, 1413, 1417, 1418, 1442, 1480, 1484, 1486, 1497, 1501, 1503, 1541, 1546, 1548, 1560, 1565, 1567, 1603, 1607, 1609, 1616, 1620, 1622, 1646, 1731, 1736, 1738, 1749, 1754, 1756, 1791, 1796, 1798, 1810, 1815, 1817, 1852, 1857, 1859, 1871, 1876, 1878, 1913, 1918, 1920, 1932, 1937, 1939, 2072, 2084, 2114, 2255, 2267, 2352, 2364, 2414, 2416, 2444, 2446, 2474, 2476, 2504, 2531, 2533, 2558, 2560, 2585, 2587, 2612, 2614, 2696, 2703, 2707, 3102, 3107, 3109, 3196, 3203, 3207, 3223, 3229, 3231, 3464, 5892, 5893, 6047, 6048]
theorem mb_none : ((List.range len).all fun p => (mbOps p).isEmpty || mbL.any (Nat.beq p) || [4911, 5685, 6495, 6500].any (Nat.beq p)) = true := by decide +kernel
/-- Where the epilogue gives an accumulator back: the word that is free again, of two, by the parity of its tasks so far. -/
def freeT : Term := .binary (.add 32) (.binary (.add 32) (.unary .mov (.disp (.var 4) 64 1024)) (.binary (.and 32) (.binary (.shl 32) (.unary .mov (.var 144545)) (.lit 3)) (.lit 8))) (.lit 229584)
def freeL : List (Nat × Nat × Nat × Nat) := [(6495, 2790, 5765, 5766), (4911, 2790, 4353, 4354), (6500, 4622, 5768, 5769), (5685, 4622, 5045, 5046)]
theorem free_lines : (freeL.all fun (p, a, b, x) => decide (line (p - 1) = (none, .mapa x (.reg a) (.reg b))) && decide ((rd (bankAt (p - 1)) (.reg a)) = some freeT) && decide (rd (bankAt (p - 1)) (.reg b) = some (.lit 0)) &&
    decide (rd (bankAt p) (.disp x 32 0) = some (.disp (.var (ans (p - 1) 0)) 32 0)) && Nat.ble (headOf p) (p - 1) && Nat.ble 24 p && Nat.blt p tlen && freeT.avoids (ans (p - 1) 0) (ans p 8) && decide (mbOps p = [.disp x 32 0])) = true := by decide +kernel
theorem free_all : ∀ p ∈ [4911, 5685, 6495, 6500], ∃ x ∈ freeL, x.1 = p := by decide

/-- The lines, by what they record: sizes are not 0, and no line has another kind. -/
def formOk : Instr Nat → Bool
  | .ld _ _ n _ _ | .st _ _ n _ _ | .atom _ _ n .. | .red _ _ n .. | .spin _ _ n .. | .stAsync n .. | .stmatrix n .. => Nat.ble 1 n
  | .arrive _ (.sp .shared) .. | .arrive _ .cluster .. | .cpBulk _ _ _ _ _ _ none false | .bar _ _ .sync | .commit _ (some _) | .tcLd _ false .. => true
  | .alu .. | .approx .. | .unpack .. | .policy .. | .bra .. | .fence .. | .mbInit .. | .waitLoop .. | .cluArrive .. | .cluWait | .barWarp .. | .shfl .. | .vote .. | .redux .. | .elect .. | .mapa .. | .groupCommit .. | .asyncWait .. | .tcWait .. | .setmaxnreg | .exit | .trap | .mma .. | .tcCp .. | .alloc .. | .dealloc .. | .prefetchMap .. => true
  | _ => false
theorem forms_ok : ((List.range len).all fun p => formOk (line p).2) = true := by decide +kernel
/-- The bulk copies: a tile from global memory into the pair's shared memory with a signal to its barrier, or bytes or a tile back without one. -/
def bulkF : Instr Nat → Bool
  | .cpBulk .cluster (.sp .global) _ _ _ (some _) none false | .cpBulk (.sp .global) (.sp .shared) _ _ _ none none false => true
  | .cpBulk .. => false
  | _ => true
theorem bulks_ok : ((List.range len).all fun p => bulkF (line p).2) = true := by decide +kernel
end Lachesis.MegaMoeEightGpus
