import Kernels.MegaMoeEightGpus.Others2

/-! # How often whoever stands at a wait has been where: the tables

Written by `notes/h/hang/gent.py`. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

/-- The ways that a block does not go: one of number 0; one of 1 to 48; any other. -/
def blkWays (c : Nat) : List (Nat × Nat) := if c = 0 then [(786, 829), (830, 972), (1055, 6486)] else if c ≤ 48 then [(786, 787), (830, 972), (1055, 1056)] else [(786, 787), (830, 831), (1055, 1056)]
/-- The first part's meetings of a whole block, each counted once. -/
def bar0w : List (Nat × Int) := [(319, 1), (440, 1), (851, 1), (1044, 1), (1054, 1), (1076, 1), (1086, 1)]
/-- The meetings of a barrier, each counted once. -/
def bw (b : Nat) : List (Nat × Int) := (barLs b).map fun K => (K, 1)

/-- How often a lane of the first part has passed line 319, by the line where it stands. -/
def d280 : List (Nat × Nat × Int) := [(0, 126, 0), (127, 142, 0), (143, 283, 0), (284, 320, 0), (320, 1088, 1), (6486, 6492, 1)]
/-- How often a lane of the first part has passed line 440, by the line where it stands. -/
def d310 : List (Nat × Nat × Int) := [(0, 126, 0), (127, 142, 0), (143, 283, 0), (284, 441, 0), (441, 1088, 1), (6486, 6492, 1)]
/-- How often a lane of the first part has passed line 530, by the line where it stands. -/
def d364 : List (Nat × Nat × Int) := [(0, 126, 0), (127, 142, 0), (143, 283, 0), (284, 531, 0), (531, 1088, 1), (6486, 6492, 1)]
/-- How often a lane of the first part has passed line 784, by the line where it stands. -/
def d577 : List (Nat × Nat × Int) := [(0, 126, 0), (127, 142, 0), (143, 283, 0), (284, 785, 0), (785, 1088, 1), (6486, 6487, 1), (6487, 6492, 0)]
/-- How often a lane of the first part has passed line 851, by the line where it stands. -/
def d867 : List (Nat × Nat × Int) := [(0, 126, 0), (127, 142, 0), (143, 283, 0), (284, 787, 0), (787, 829, 1), (829, 852, 0), (852, 1088, 1), (6486, 6487, 1), (6487, 6492, 0)]
/-- How often a lane of the first part has passed line 1044, by the line where it stands. -/
def d1127 : List (Nat × Nat × Int) := [(0, 126, 0), (127, 142, 0), (143, 283, 0), (284, 1045, 0), (1045, 1088, 1), (6486, 6487, 1), (6487, 6492, 0)]
/-- How often a lane of the first part has passed line 1054, by the line where it stands. -/
def d1141 : List (Nat × Nat × Int) := [(0, 126, 0), (127, 142, 0), (143, 283, 0), (284, 1055, 0), (1055, 1088, 1), (6486, 6487, 1), (6487, 6492, 0)]
/-- How often a lane of the first part has passed line 1076, by the line where it stands. -/
def d1159 : List (Nat × Nat × Int) := [(0, 126, 0), (127, 142, 0), (143, 283, 0), (284, 1077, 0), (1077, 1088, 1), (6486, 6487, 1), (6487, 6492, 0)]
/-- How often a lane of the first part has passed line 1086, by the line where it stands. -/
def d1168 : List (Nat × Nat × Int) := [(0, 126, 0), (127, 142, 0), (143, 283, 0), (284, 1087, 0), (1087, 1088, 1), (6486, 6487, 1), (6487, 6492, 0)]
/-- How many of its block's meetings a lane of the first part has been through, by its line, in a block that goes the way `blkWays 0`. -/
def b0a : List (Nat × Nat × Int) := [(0, 126, 0), (127, 142, 0), (143, 283, 0), (284, 320, 0), (320, 441, 1), (441, 829, 2), (829, 852, 1), (852, 1045, 2), (1045, 1055, 3), (1055, 1077, 4), (1077, 1087, 5), (1087, 1088, 6), (6486, 6487, 6), (6487, 6492, 2)]
/-- How many of its block's meetings a lane of the first part has been through, by its line, in a block that goes the way `blkWays 1`. -/
def b0b : List (Nat × Nat × Int) := [(0, 126, 0), (127, 142, 0), (143, 283, 0), (284, 320, 0), (320, 441, 1), (441, 787, 2), (787, 829, 3), (829, 852, 2), (852, 1045, 3), (1045, 1055, 4), (1055, 1056, 5), (1056, 1077, 3), (1077, 1087, 4), (1087, 1088, 5), (6486, 6487, 5), (6487, 6492, 2)]
/-- How many of its block's meetings a lane of the first part has been through, by its line, in a block that goes the way `blkWays 49`. -/
def b0c : List (Nat × Nat × Int) := [(0, 126, 0), (127, 142, 0), (143, 283, 0), (284, 320, 0), (320, 441, 1), (441, 831, 2), (831, 852, 1), (852, 1045, 2), (1045, 1055, 3), (1055, 1056, 4), (1056, 1077, 2), (1077, 1087, 3), (1087, 1088, 4), (6486, 6487, 4), (6487, 6492, 2)]
/-- How often a lane of the epilogue has passed line 3278, by the line where it stands. -/
def e2758 : List (Nat × Nat × Int) := [(0, 27, 0), (117, 122, 0), (138, 143, 0), (277, 283, 0), (284, 286, 0), (1088, 1090, 0), (1102, 1107, 0), (3249, 3279, 0), (3279, 6483, 1), (6486, 6487, 1), (6492, 6502, 1)]
/-- How often a lane of the epilogue has passed line 5774, by the line where it stands. -/
def e5403 : List (Nat × Nat × Int) := [(0, 27, 0), (117, 122, 0), (138, 143, 0), (277, 283, 0), (284, 286, 0), (1088, 1090, 0), (1102, 1107, 0), (3249, 5775, 0), (5775, 6483, 1), (6486, 6487, 1), (6492, 6502, 0)]
/-- How often a lane of the epilogue has passed line 5777, by the line where it stands. -/
def e5406 : List (Nat × Nat × Int) := [(0, 27, 0), (117, 122, 0), (138, 143, 0), (277, 283, 0), (284, 286, 0), (1088, 1090, 0), (1102, 1107, 0), (3249, 5778, 0), (5778, 6483, 1), (6486, 6487, 1), (6492, 6502, 0)]
/-- How often a lane of the epilogue has passed line 5787, by the line where it stands. -/
def e5419 : List (Nat × Nat × Int) := [(0, 27, 0), (117, 122, 0), (138, 143, 0), (277, 283, 0), (284, 286, 0), (1088, 1090, 0), (1102, 1107, 0), (3249, 5788, 0), (5788, 6483, 1), (6486, 6487, 1), (6492, 6502, 0)]
/-- How often a lane of the epilogue has passed line 5803, by the line where it stands. -/
def e5430 : List (Nat × Nat × Int) := [(0, 27, 0), (117, 122, 0), (138, 143, 0), (277, 283, 0), (284, 286, 0), (1088, 1090, 0), (1102, 1107, 0), (3249, 5804, 0), (5804, 6483, 1), (6486, 6487, 1), (6492, 6502, 0)]
/-- How often a lane of the epilogue has passed line 5771, by the line where it stands. -/
def e5399 : List (Nat × Nat × Int) := [(0, 27, 0), (117, 122, 0), (138, 143, 0), (277, 283, 0), (284, 286, 0), (1088, 1090, 0), (1102, 1107, 0), (3249, 4045, 0), (4056, 4577, 0), (4591, 5129, 0), (5143, 5772, 0), (5772, 6483, 1), (6486, 6487, 1), (6492, 6502, 0)]
/-- How many of the meetings 530 and 784 a lane of the first part has been through, by its line. -/
def b1D : List (Nat × Nat × Int) := [(0, 126, 0), (127, 142, 0), (143, 283, 0), (284, 531, 0), (531, 785, 1), (785, 1088, 2), (6486, 6487, 2), (6487, 6492, 1)]
/-- How many of the meetings 3278 and 5803 a lane of the epilogue has been through, by its line. -/
def b1E : List (Nat × Nat × Int) := [(0, 27, 0), (117, 122, 0), (138, 143, 0), (277, 283, 0), (284, 286, 0), (1088, 1090, 0), (1102, 1107, 0), (3249, 3279, 0), (3279, 5804, 1), (5804, 6483, 2), (6486, 6487, 2), (6492, 6502, 1)]
/-- How often a lane of the warp that waits there has passed line 1286, by the line where it stands. -/
def f5922 : List (Nat × Nat × Int) := [(0, 27, 0), (117, 122, 0), (138, 143, 0), (277, 286, 0), (1088, 1092, 0), (1211, 1287, 0), (1287, 1288, 1), (1288, 1450, 0), (6486, 6487, 1)]
/-- How often a lane of the warp that waits there has passed line 6485, by the line where it stands. -/
def f1919 : List (Nat × Nat × Int) := [(0, 27, 0), (117, 122, 0), (138, 143, 0), (277, 286, 0), (1088, 1094, 0), (1095, 1102, 0), (1450, 1952, 0), (6483, 6486, 0), (6486, 6487, 1)]
/-- How often a lane of the warp that waits there has passed line 2392, by the line where it stands. -/
def f2346 : List (Nat × Nat × Int) := [(0, 27, 0), (117, 122, 0), (138, 143, 0), (277, 286, 0), (1088, 1090, 0), (1102, 1104, 0), (1952, 2393, 0), (2393, 2394, 1), (2394, 2626, 0), (6486, 6487, 1)]
/-- How often a lane of the warp that waits there has passed line 3247, by the line where it stands. -/
def f2729 : List (Nat × Nat × Int) := [(0, 27, 0), (117, 122, 0), (138, 143, 0), (277, 286, 0), (1088, 1090, 0), (1102, 1106, 0), (1107, 1211, 0), (2626, 3248, 0), (3248, 3249, 1), (6486, 6487, 1)]

theorem a280 : (tabX 255 [] d280 [(319, 1)] && aheadOk 255 d280 319 (119 :: 146 :: 278 :: [])) = true := by decide +kernel
theorem a310 : (tabX 255 [] d310 [(440, 1)] && aheadOk 255 d310 440 (119 :: 146 :: 278 :: [319])) = true := by decide +kernel
theorem a364 : (tabX 255 [] d364 [(530, 1)] && aheadOk 255 d364 530 (119 :: 146 :: 278 :: [319, 440, 491, 512])) = true := by decide +kernel
theorem a577 : (tabX 255 [] d577 [(784, 1)] && aheadOk 255 d577 784 (119 :: 146 :: 278 :: [319, 440, 491, 512, 530, 588, 623, 658, 753])) = true := by decide +kernel
theorem a867 : (tabX 255 (blkWays 1) d867 [(851, 1)] && aheadOk 255 d867 851 (119 :: 146 :: 278 :: [319, 440, 491, 512, 530, 588, 623, 658, 753, 784])) = true := by decide +kernel
/-- The waits of the first part up to its last but one meeting. -/
def dLs : List Nat := [319, 440, 491, 512, 530, 588, 623, 658, 753, 784, 851, 981]
theorem a1127 : (tabX 255 (blkWays 0) d1127 [(1044, 1)] && aheadOk 255 d1127 1044 (119 :: 146 :: 278 :: dLs)) = true ∧ (tabX 255 (blkWays 1) d1127 [(1044, 1)] && aheadOk 255 d1127 1044 (119 :: 146 :: 278 :: dLs)) = true ∧ (tabX 255 (blkWays 49) d1127 [(1044, 1)] && aheadOk 255 d1127 1044 (119 :: 146 :: 278 :: dLs)) = true := by decide +kernel
theorem a1141 : (tabX 255 (blkWays 0) d1141 [(1054, 1)] && aheadOk 255 d1141 1054 (119 :: 146 :: 278 :: 1044 :: 1050 :: dLs)) = true ∧ (tabX 255 (blkWays 1) d1141 [(1054, 1)] && aheadOk 255 d1141 1054 (119 :: 146 :: 278 :: 1044 :: 1050 :: dLs)) = true ∧ (tabX 255 (blkWays 49) d1141 [(1054, 1)] && aheadOk 255 d1141 1054 (119 :: 146 :: 278 :: 1044 :: 1050 :: dLs)) = true := by decide +kernel
theorem a1159 : (tabX 255 (blkWays 0) d1159 [(1076, 1)] && aheadOk 255 d1159 1076 (119 :: 146 :: 278 :: 1044 :: 1050 :: 1054 :: dLs)) = true ∧ (tabX 255 (blkWays 0) d1168 [(1086, 1)] && aheadOk 255 d1168 1086 (119 :: 146 :: 278 :: 1044 :: 1050 :: 1054 :: 1076 :: 1082 :: dLs)) = true := by decide +kernel
theorem a2758 : (tabX 4294901760 [] e2758 [(3278, 1)] && aheadOk 4294901760 e2758 3278 (119 :: 146 :: 278 :: [])) = true := by decide +kernel
theorem a5399 : (tabX 196608 [(5768, 5772)] e5399 [(5771, 1)] && aheadOk 196608 e5399 5771 (119 :: 146 :: 278 :: 3278 :: taskLs)) = true := by decide +kernel
theorem a5403 : (tabX 4294901760 [] e5403 [(5774, 1)] && aheadOk 4294901760 e5403 5774 (119 :: 146 :: 278 :: 3278 :: 5771 :: taskLs)) = true := by decide +kernel
theorem a5406 : (tabX 4294901760 [] e5406 [(5777, 1)] && aheadOk 4294901760 e5406 5777 (119 :: 146 :: 278 :: 3278 :: 5771 :: 5774 :: taskLs)) = true := by decide +kernel
theorem a5419 : (tabX 4294901760 [] e5419 [(5787, 1)] && aheadOk 4294901760 e5419 5787 (119 :: 146 :: 278 :: 3278 :: 5771 :: 5774 :: 5777 :: 5784 :: taskLs)) = true := by decide +kernel
theorem a5430 : (tabX 4294901760 [] e5430 [(5803, 1)] && aheadOk 4294901760 e5430 5803 (119 :: 146 :: 278 :: 3278 :: 5771 :: 5774 :: 5777 :: 5784 :: 5787 :: taskLs)) = true := by decide +kernel
theorem a4567 : (tabX 768 [] f5922 [(1286, 1)] && aheadOk 768 f5922 1286 (119 :: 146 :: 278 :: taskLs)) = true ∧ (tabX 3072 [] f1919 [(6485, 1)] && aheadOk 3072 f1919 6485 (119 :: 146 :: 278 :: taskLs)) = true ∧ (tabX 12288 [] f2346 [(2392, 1)] && aheadOk 12288 f2346 2392 (119 :: 146 :: 278 :: taskLs)) = true ∧ (tabX 49152 [] f2729 [(3247, 1)] && aheadOk 49152 f2729 3247 (119 :: 146 :: 278 :: 2721 :: 2743 :: taskLs)) = true := by decide +kernel
theorem t1 : tabX 255 [] b1D (bw 1) = true ∧ tabX 4294901760 [] b1E (bw 1) = true := by decide +kernel
theorem t0 : tabX 255 (blkWays 0) b0a bar0w = true ∧ tabX 255 (blkWays 1) b0b bar0w = true ∧ tabX 255 (blkWays 49) b0c bar0w = true := by decide +kernel
/-- How often a lane of warp 4 has come to barrier 9, by its line. -/
def n4 : List (Nat × Nat × Int) := [(0, 27, 0), (117, 122, 0), (138, 143, 0), (277, 286, 0), (1088, 1092, 0), (1211, 1287, 0), (1287, 1288, 1), (1288, 1450, 0), (6486, 6487, 1)]
/-- How often a lane of warp 5 has come to barrier 9, by its line. -/
def n5 : List (Nat × Nat × Int) := [(0, 27, 0), (117, 122, 0), (138, 143, 0), (277, 286, 0), (1088, 1094, 0), (1095, 1102, 0), (1450, 1952, 0), (6483, 6486, 0), (6486, 6487, 1)]
/-- How often a lane of warp 6 has come to barrier 9, by its line. -/
def n6 : List (Nat × Nat × Int) := [(0, 27, 0), (117, 122, 0), (138, 143, 0), (277, 286, 0), (1088, 1090, 0), (1102, 1104, 0), (1952, 2393, 0), (2393, 2394, 1), (2394, 2626, 0), (6486, 6487, 1)]
/-- How often a lane of warp 7 has come to barrier 9, by its line. -/
def n7 : List (Nat × Nat × Int) := [(0, 27, 0), (117, 122, 0), (138, 143, 0), (277, 286, 0), (1088, 1090, 0), (1102, 1106, 0), (1107, 1211, 0), (2626, 3248, 0), (3248, 3249, 1), (6486, 6487, 1)]
/-- How often a lane of the epilogue has come to barrier 9, by its line. -/
def n8 : List (Nat × Nat × Int) := [(0, 27, 0), (117, 122, 0), (138, 143, 0), (277, 283, 0), (284, 286, 0), (1088, 1090, 0), (1102, 1107, 0), (3249, 5775, 0), (5775, 6483, 1), (6486, 6487, 1), (6492, 6502, 0)]
theorem nines : tabX 768 [] n4 (bw 9) = true ∧ tabX 3072 [] n5 (bw 9) = true ∧ tabX 12288 [] n6 (bw 9) = true ∧ tabX 49152 [] n7 (bw 9) = true ∧ tabX 4294901760 [] n8 (bw 9) = true := by decide +kernel
end Lachesis.MegaMoeEightGpus
