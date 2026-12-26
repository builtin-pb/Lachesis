import Kernels.MegaMoeEightGpus.Wide

/-! # The ranges in the text

Found by `notes/h/ranges/mini.py`, checked here. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Iv

set_option maxRecDepth 100000

/-- Numbers that the text itself keeps in range. -/
def ranges : List (Nat × Iv) := [(5292, ⟨0, 0, 639, 1, 0⟩), (5692, ⟨0, 0, 262143, 1, 0⟩), (103072, ⟨0, 0, 2047, 1, 0⟩), (104608, ⟨0, 0, 2047, 1, 0⟩), (105893, ⟨0, 0, 4294967295, 1, 0⟩), (106400, ⟨0, 0, 4294967295, 1, 0⟩), (144800, ⟨0, 0, 1870732032, 768, 0⟩), (144801, ⟨0, 0, 983040, 15360, 0⟩), (164000, ⟨0, 0, 4095, 1, 0⟩)]
/-- Numbers that a thread is given: parameters (how many rows, which rank, what the table adds for a rank), two constants that a wait's loop sets, and, from memory, the tile of a task (`1224`, `3439`) and its slice (`3447`). -/
def owed : List (Nat × Iv) := [(2388, ⟨0, 0, 2048, 1, 0⟩), (2684, ⟨0, 0, 7, 1, 0⟩), (2916, ⟨3, 0, 0, 0, 0⟩), (3212, ⟨3, 0, 0, 0, 0⟩), (3508, ⟨3, 0, 0, 0, 0⟩), (3652, ⟨0, 0, 7, 1, 0⟩), (3908, ⟨3, 0, 0, 0, 0⟩), (5236, ⟨3, 0, 0, 0, 0⟩), (6980, ⟨0, 0, 0, 0, 0⟩), (8644, ⟨3, 0, 0, 0, 0⟩), (9892, ⟨0, 0, 559, 1, 0⟩), (27612, ⟨0, 0, 559, 1, 0⟩), (27676, ⟨0, 0, 27, 1, 0⟩), (27998, ⟨0, 0, 1870732032, 1870732032, 0⟩), (27999, ⟨0, 0, 983040, 983040, 0⟩), (42812, ⟨3, 0, 0, 0, 0⟩), (42956, ⟨3, 0, 0, 0, 0⟩), (43100, ⟨3, 0, 0, 0, 0⟩), (43236, ⟨3, 0, 0, 0, 0⟩), (44260, ⟨3, 0, 0, 0, 0⟩), (44404, ⟨3, 0, 0, 0, 0⟩), (44548, ⟨3, 0, 0, 0, 0⟩), (44692, ⟨3, 0, 0, 0, 0⟩), (45748, ⟨3, 0, 0, 0, 0⟩), (45892, ⟨3, 0, 0, 0, 0⟩), (46036, ⟨3, 0, 0, 0, 0⟩), (46180, ⟨3, 0, 0, 0, 0⟩), (46420, ⟨0, 0, 7, 1, 0⟩), (46460, ⟨3, 0, 0, 0, 0⟩), (46500, ⟨0, 0, 2048, 1, 0⟩)]

def facts : List (Nat × List (Nat × Iv)) := [(590, [(106400, ⟨0, 0, 47, 1, 0⟩)]), (591, [(106400, ⟨0, 0, 47, 1, 0⟩)]), (595, [(106400, ⟨0, 0, 47, 1, 0⟩)]), (829, [(3, ⟨0, 1, 147, 1, 0⟩)]), (6487, [(106400, ⟨0, 0, 47, 1, 0⟩)])]

/-- The bytes of the device that a line's operand names; its generic addresses are of these too. -/
def gtaps : Instr Nat → List (Src Nat × Nat)
  | .ld _ (.sp .global) k ds a | .ld _ .generic k ds a => [(a, k * ds.length)]
  | .st _ (.sp .global) k a xs | .st _ .generic k a xs => [(a, k * xs.length)]
  | .atom _ (.sp .global) k _ _ a _ => [(a, k)]
  | .red _ (.sp .global) k m _ a _ => [(a, k * m)]
  | .spin _ (.sp .global) k _ a _ _ _ => [(a, k)]
  | _ => []
/-- No thread comes to a line past the branches before it. -/
def dead (p : Nat) : Bool := (consAt (knownAt facts (ranges ++ owed) p) p).any fun c => Nat.blt c.hi c.lo
/-- Every address of the line lies in a rank's buffer, on a multiple of its size. -/
def gOk (p : Nat) : Bool := dead p || (gtaps (line p).2).all fun x => (rd (bankAt p) x.1).any fun t => (rngAt (knownAt facts (ranges ++ owed) p) p [] t).any fun i => (Nat.beq i.b 1 || Nat.beq i.b 4) && i.le ⟨i.b, 0, At.size - x.2, x.2, 0⟩
/-- The lines whose addresses rest on a loop's count, a table's rows or the output's size. -/
def byHand : List Nat := [623, 821, 895, 896, 898, 899, 927, 928, 930, 931, 937, 938, 940, 941, 947, 948, 950, 951, 957, 958, 960, 961, 1005, 1019, 1023, 1027, 1031, 6376, 6383, 6390, 6398, 6406, 6414, 6422, 6430, 6438, 6446, 6454, 6462, 6470, 6478]
theorem ranges_ok : (ranges.all fun x => rangeOk facts (ranges ++ owed) x) = true := by decide +kernel
theorem facts_ok : (facts.all fun x => factOk facts (ranges ++ owed) x) = true := by decide +kernel
theorem owed_ok : (owed.all givenOk) = true := by decide +kernel
end Lachesis.MegaMoeEightGpus
