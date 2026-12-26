import Kernels.MegaMoe.Others2

/-! # How often whoever stands at a wait has been where: the tables -/

namespace Lachesis.MegaMoe

set_option maxRecDepth 100000

/-- The ways that a block does not go: one of number 0; one of 1 to 16; any other. -/
def blkWays (c : Nat) : List (Nat × Nat) := if c = 0 then [(579, 852), (853, 1013), (1142, 5923)] else if c ≤ 16 then [(579, 580), (853, 1013), (1142, 1143)] else [(579, 580), (853, 854), (1142, 1143)]
/-- The first part's meetings of a whole block, each counted once. -/
def bar0w : List (Nat × Int) := [(280, 1), (310, 1), (867, 1), (1127, 1), (1141, 1), (1159, 1), (1168, 1)]
/-- How often a lane of the first part has passed line 280, by the line where it stands. -/
def d280 : List (Nat × Nat × Int) := [(0, 126, 0), (127, 142, 0), (143, 245, 0), (246, 281, 0), (281, 1170, 1), (5923, 5929, 1)]
/-- How often a lane of the first part has passed line 310, by the line where it stands. -/
def d310 : List (Nat × Nat × Int) := [(0, 126, 0), (127, 142, 0), (143, 245, 0), (246, 311, 0), (311, 1170, 1), (5923, 5929, 1)]
/-- How often a lane of the first part has passed line 364, by the line where it stands. -/
def d364 : List (Nat × Nat × Int) := [(0, 126, 0), (127, 142, 0), (143, 245, 0), (246, 365, 0), (365, 1170, 1), (5923, 5929, 1)]
/-- How often a lane of the first part has passed line 575, by the line where it stands. -/
def d575 : List (Nat × Nat × Int) := [(0, 126, 0), (127, 142, 0), (143, 245, 0), (246, 576, 0), (576, 616, 1), (616, 852, 0), (852, 1170, 1), (5923, 5924, 1), (5924, 5929, 0)]
/-- How often a lane of the first part has passed line 577, by the line where it stands. -/
def d577 : List (Nat × Nat × Int) := [(0, 126, 0), (127, 142, 0), (143, 245, 0), (246, 578, 0), (578, 616, 1), (616, 852, 0), (852, 1170, 1), (5923, 5924, 1), (5924, 5929, 0)]
/-- How often a lane of the first part has passed line 1127, by the line where it stands. -/
def d1127 : List (Nat × Nat × Int) := [(0, 126, 0), (127, 142, 0), (143, 245, 0), (246, 1128, 0), (1128, 1170, 1), (5923, 5924, 1), (5924, 5929, 0)]
/-- How often a lane of the first part has passed line 1141, by the line where it stands. -/
def d1141 : List (Nat × Nat × Int) := [(0, 126, 0), (127, 142, 0), (143, 245, 0), (246, 1142, 0), (1142, 1170, 1), (5923, 5924, 1), (5924, 5929, 0)]
/-- How often a lane of the first part has passed line 1159, by the line where it stands. -/
def d1159 : List (Nat × Nat × Int) := [(0, 126, 0), (127, 142, 0), (143, 245, 0), (246, 1160, 0), (1160, 1170, 1), (5923, 5924, 1), (5924, 5929, 0)]
/-- How often a lane of the first part has passed line 1168, by the line where it stands. -/
def d1168 : List (Nat × Nat × Int) := [(0, 126, 0), (127, 142, 0), (143, 245, 0), (246, 1169, 0), (1169, 1170, 1), (5923, 5924, 1), (5924, 5929, 0)]
/-- How often a lane of the first part has passed line 867, by the line where it stands. -/
def d867 : List (Nat × Nat × Int) := [(0, 126, 0), (127, 142, 0), (143, 245, 0), (246, 580, 0), (580, 616, 1), (616, 868, 0), (868, 1170, 1), (5923, 5924, 1), (5924, 5929, 0)]
/-- How many of its block's meetings a lane of the first part has been through, by its line, in a block that goes the way `blkWays 0`. -/
def b0a : List (Nat × Nat × Int) := [(0, 126, 0), (127, 142, 0), (143, 245, 0), (246, 281, 0), (281, 311, 1), (311, 852, 2), (852, 868, 1), (868, 1128, 2), (1128, 1142, 3), (1142, 1160, 4), (1160, 1169, 5), (1169, 1170, 6), (5923, 5924, 6), (5924, 5929, 2)]
/-- How many of its block's meetings a lane of the first part has been through, by its line, in a block that goes the way `blkWays 1`. -/
def b0b : List (Nat × Nat × Int) := [(0, 126, 0), (127, 142, 0), (143, 245, 0), (246, 281, 0), (281, 311, 1), (311, 580, 2), (580, 616, 3), (616, 868, 2), (868, 1128, 3), (1128, 1142, 4), (1142, 1143, 5), (1143, 1160, 3), (1160, 1169, 4), (1169, 1170, 5), (5923, 5924, 5), (5924, 5929, 2)]
/-- How many of its block's meetings a lane of the first part has been through, by its line, in a block that goes the way `blkWays 17`. -/
def b0c : List (Nat × Nat × Int) := [(0, 126, 0), (127, 142, 0), (143, 245, 0), (246, 281, 0), (281, 311, 1), (311, 854, 2), (854, 868, 1), (868, 1128, 2), (1128, 1142, 3), (1142, 1143, 4), (1143, 1160, 2), (1160, 1169, 3), (1169, 1170, 4), (5923, 5924, 4), (5924, 5929, 2)]
/-- How often a lane of the pool has passed line 2758, by the line where it stands. -/
def e2758 : List (Nat × Nat × Int) := [(0, 27, 0), (117, 122, 0), (138, 143, 0), (240, 245, 0), (246, 248, 0), (1170, 1172, 0), (1184, 1189, 0), (2731, 2738, 0), (2739, 2759, 0), (2759, 5873, 1), (5923, 5924, 1)]
/-- How often a lane of the pool has passed line 5403, by the line where it stands. -/
def e5403 : List (Nat × Nat × Int) := [(0, 27, 0), (117, 122, 0), (138, 143, 0), (240, 245, 0), (246, 248, 0), (1170, 1172, 0), (1184, 1189, 0), (2731, 2738, 0), (2739, 5404, 0), (5404, 5873, 1), (5923, 5924, 1)]
/-- How often a lane of the pool has passed line 5406, by the line where it stands. -/
def e5406 : List (Nat × Nat × Int) := [(0, 27, 0), (117, 122, 0), (138, 143, 0), (240, 245, 0), (246, 248, 0), (1170, 1172, 0), (1184, 1189, 0), (2731, 2738, 0), (2739, 5407, 0), (5407, 5873, 1), (5923, 5924, 1)]
/-- How often a lane of the pool has passed line 5419, by the line where it stands. -/
def e5419 : List (Nat × Nat × Int) := [(0, 27, 0), (117, 122, 0), (138, 143, 0), (240, 245, 0), (246, 248, 0), (1170, 1172, 0), (1184, 1189, 0), (2731, 2738, 0), (2739, 5420, 0), (5420, 5873, 1), (5923, 5924, 1)]
/-- How often a lane of the pool has passed line 5430, by the line where it stands. -/
def e5430 : List (Nat × Nat × Int) := [(0, 27, 0), (117, 122, 0), (138, 143, 0), (240, 245, 0), (246, 248, 0), (1170, 1172, 0), (1184, 1189, 0), (2731, 2738, 0), (2739, 5431, 0), (5431, 5873, 1), (5923, 5924, 1)]
/-- How often a lane of the pool has passed line 5399, by the line where it stands. -/
def e5399 : List (Nat × Nat × Int) := [(0, 27, 0), (117, 122, 0), (138, 143, 0), (240, 245, 0), (246, 248, 0), (1170, 1172, 0), (1184, 1189, 0), (2731, 2738, 0), (2739, 3583, 0), (3613, 4218, 0), (4247, 4857, 0), (4886, 5400, 0), (5400, 5873, 1), (5923, 5924, 1)]
/-- How often a lane of the warp that waits there has passed line 5922, by the line where it stands. -/
def f5922 : List (Nat × Nat × Int) := [(0, 27, 0), (117, 122, 0), (138, 143, 0), (240, 248, 0), (1170, 1174, 0), (1367, 1555, 0), (5873, 5923, 0), (5923, 5924, 1)]
/-- How often a lane of the warp that waits there has passed line 1919, by the line where it stands. -/
def f1919 : List (Nat × Nat × Int) := [(0, 27, 0), (117, 122, 0), (138, 143, 0), (240, 248, 0), (1170, 1176, 0), (1177, 1184, 0), (1555, 1920, 0), (1920, 1921, 1), (5923, 5924, 1)]
/-- How often a lane of the warp that waits there has passed line 2346, by the line where it stands. -/
def f2346 : List (Nat × Nat × Int) := [(0, 27, 0), (117, 122, 0), (138, 143, 0), (240, 248, 0), (1170, 1172, 0), (1184, 1186, 0), (1921, 2347, 0), (2347, 2348, 1), (2348, 2580, 0), (5923, 5924, 1)]
/-- How often a lane of the warp that waits there has passed line 2729, by the line where it stands. -/
def f2729 : List (Nat × Nat × Int) := [(0, 27, 0), (117, 122, 0), (138, 143, 0), (240, 248, 0), (1170, 1172, 0), (1184, 1188, 0), (1189, 1367, 0), (2580, 2730, 0), (2730, 2731, 1), (5923, 5924, 1)]

theorem a280 : (tabX 255 [] d280 [(280, 1)] && aheadOk 255 d280 280 (119 :: 146 :: 241 :: [])) = true := by decide +kernel
theorem a310 : (tabX 255 [] d310 [(310, 1)] && aheadOk 255 d310 310 (119 :: 146 :: 241 :: [280])) = true := by decide +kernel
theorem a364 : (tabX 255 [] d364 [(364, 1)] && aheadOk 255 d364 364 (119 :: 146 :: 241 :: [280, 310, 346])) = true := by decide +kernel
theorem a575 : (tabX 255 [] d575 [(575, 1)] && aheadOk 255 d575 575 (119 :: 146 :: 241 :: [280, 310, 346, 364, 533, 551, 627, 663, 800, 819])) = true := by decide +kernel
theorem a577 : (tabX 255 [] d577 [(577, 1)] && aheadOk 255 d577 577 (119 :: 146 :: 241 :: [280, 310, 346, 364, 533, 551, 627, 663, 800, 819])) = true := by decide +kernel
theorem a867 : (tabX 255 (blkWays 1) d867 [(867, 1)] && aheadOk 255 d867 867 (119 :: 146 :: 241 :: [280, 310, 346, 364, 533, 551, 577, 627, 663, 800, 819])) = true := by decide +kernel
/-- The waits of the first part up to its last but one meeting. -/
def dLs : List Nat := [280, 310, 346, 364, 533, 551, 577, 627, 663, 800, 819, 867, 1020]
theorem a1127 : (tabX 255 (blkWays 0) d1127 [(1127, 1)] && aheadOk 255 d1127 1127 (119 :: 146 :: 241 :: dLs)) = true ∧ (tabX 255 (blkWays 1) d1127 [(1127, 1)] && aheadOk 255 d1127 1127 (119 :: 146 :: 241 :: dLs)) = true ∧ (tabX 255 (blkWays 17) d1127 [(1127, 1)] && aheadOk 255 d1127 1127 (119 :: 146 :: 241 :: dLs)) = true := by decide +kernel
theorem a1141 : (tabX 255 (blkWays 0) d1141 [(1141, 1)] && aheadOk 255 d1141 1141 (119 :: 146 :: 241 :: (1127 :: 1135 :: 1137 :: dLs))) = true ∧ (tabX 255 (blkWays 1) d1141 [(1141, 1)] && aheadOk 255 d1141 1141 (119 :: 146 :: 241 :: (1127 :: 1135 :: 1137 :: dLs))) = true ∧ (tabX 255 (blkWays 17) d1141 [(1141, 1)] && aheadOk 255 d1141 1141 (119 :: 146 :: 241 :: (1127 :: 1135 :: 1137 :: dLs))) = true := by decide +kernel
theorem a1159 : (tabX 255 (blkWays 0) d1159 [(1159, 1)] && aheadOk 255 d1159 1159 (119 :: 146 :: 241 :: (1127 :: 1135 :: 1137 :: 1141 :: dLs))) = true ∧ (tabX 255 (blkWays 0) d1168 [(1168, 1)] && aheadOk 255 d1168 1168 (119 :: 146 :: 241 :: (1127 :: 1135 :: 1137 :: 1141 :: 1159 :: 1165 :: dLs))) = true := by decide +kernel
theorem a2758 : (tabX 4294901760 [] e2758 [(2758, 1)] && aheadOk 4294901760 e2758 2758 (119 :: 146 :: 241 :: [])) = true := by decide +kernel
theorem a5399 : (tabX 196608 [(5396, 5400)] e5399 [(5399, 1)] && aheadOk 196608 e5399 5399 (119 :: 146 :: 241 :: (2758 :: taskLs))) = true := by decide +kernel
theorem a5403 : (tabX 4294901760 [] e5403 [(5403, 1)] && aheadOk 4294901760 e5403 5403 (119 :: 146 :: 241 :: (2758 :: 5399 :: taskLs))) = true := by decide +kernel
theorem a5406 : (tabX 4294901760 [] e5406 [(5406, 1)] && aheadOk 4294901760 e5406 5406 (119 :: 146 :: 241 :: (2758 :: 5399 :: 5403 :: taskLs))) = true := by decide +kernel
theorem a5419 : (tabX 4294901760 [] e5419 [(5419, 1)] && aheadOk 4294901760 e5419 5419 (119 :: 146 :: 241 :: (2758 :: 5399 :: 5403 :: 5406 :: 5414 :: 5416 :: taskLs))) = true := by decide +kernel
theorem a5430 : (tabX 4294901760 [] e5430 [(5430, 1)] && aheadOk 4294901760 e5430 5430 (119 :: 146 :: 241 :: (2758 :: 5399 :: 5403 :: 5406 :: 5414 :: 5416 :: 5419 :: taskLs))) = true := by decide +kernel
theorem a4567 : (tabX 768 [] f5922 [(5922, 1)] && aheadOk 768 f5922 5922 (119 :: 146 :: 241 :: taskLs)) = true ∧ (tabX 3072 [] f1919 [(1919, 1)] && aheadOk 3072 f1919 1919 (119 :: 146 :: 241 :: taskLs)) = true ∧ (tabX 12288 [] f2346 [(2346, 1)] && aheadOk 12288 f2346 2346 (119 :: 146 :: 241 :: taskLs)) = true ∧ (tabX 49152 [] f2729 [(2729, 1)] && aheadOk 49152 f2729 2729 (119 :: 146 :: 241 :: (1199 :: taskLs))) = true := by decide +kernel
theorem t0 : tabX 255 (blkWays 0) b0a bar0w = true ∧ tabX 255 (blkWays 1) b0b bar0w = true ∧ tabX 255 (blkWays 17) b0c bar0w = true := by decide +kernel
end Lachesis.MegaMoe
