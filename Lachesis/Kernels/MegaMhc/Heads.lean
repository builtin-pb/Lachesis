import Kernels.MegaMhc.Record

/-! # What the registers hold where a leg begins

By the numbers of Paths.lean. `q` is a producer's count of its splits, and all phases go by it. -/

namespace Lachesis.MegaMhc
open Front Flow

/-- What all keep, the split being `d`. -/
def carry (d : Nat) : List (Nat × Term) :=
  [(2, .var 2), (3, .lit 262144), (4, .lit 524288), (5, .lit 786432), (6, .lit 1048576), (7, .lit 1310720), (8, .lit 1572864), (9, .lit 1835008), (10, .lit 2097152), (11, .lit 2359296), (12, .lit 2621440),
   (15, .var 3), (17, .var 1), (18, .var 264), (20, .var 6), (21, .binary (.mulLo 32) (.var 6) (.lit 20)), (128, .var d)]

/-- In the preparing loops. -/
def ready : List (Nat × Term) := carry 2 ++ [(127, .var 7), (129, .binary (.mulLo 32) (.var 0) (.lit 148)), (130, .var 5)]
def ready4 : List (Nat × Term) := ready ++ [(253, .var 8)]

def head0 (q : Nat) : List (Nat × Term) := carry 9 ++ [(1034, .lit 4398046773248), (1038, .lit 4398047035392), (1039, .lit (q % 2)), (1040, .lit 0)]
def head1 : List (Nat × Term) := carry 9 ++ [(1082, .lit 4398047297536), (1083, .lit 0), (1084, .lit 0)]
def base2 : Term := .binary (.add 32) (.var 4) (.lit 128)
def head2 (q : Nat) : List (Nat × Term) := carry 9 ++ [(369, .var 4), (375, base2), (376, .lit 0), (377, .lit 0), (378, .lit (q / 2 % 2)), (379, .lit (q % 2))]
/-- Before the `k`-th hidden block, the number 18 being the phase of D. -/
def head2k (q k : Nat) : List (Nat × Term) :=
  carry 9 ++ [(369, .var 4), (375, base2), (376, .lit (k / 2 % 2)), (377, .lit (k % 2)), (378, .var 18), (379, .lit (q % 2)), (383, .lit (1024 + 8 * (q % 2))),
    (387, .ternary (.madLo 32) (.lit (q % 2)) (.lit 24) base2), (388, .lit k), (389, .lit (k / 2 % 2)), (390, .lit (k % 2))]
/-- After the last. -/
def head2e (q : Nat) : List (Nat × Term) := head2 q ++ [(383, .lit (1024 + 8 * (q % 2)))]
def head3 (q : Nat) : List (Nat × Term) :=
  carry 9 ++ [(369, .var 4), (1114, .lit ((q + 1) % 2)), (1154, .lit 4398048346112), (1158, .lit 4398048608256), (1162, .lit 4398047559680), (1166, .lit 4398047821824), (1170, .lit 4398048083968),
    (1171, .lit (q % 2)), (1172, .var 328), (1173, .lit 0), (1174, .lit (q % 2)), (1175, .lit ((q + 1) / 2 % 2))]

/-- The row of its warp's sixteen that a lane of a Post warp works on, with the row eight below. -/
def rowT : Term := .binary (.add 32) (.binary (.and 32) (.binary (.shl 32) (.var 3) (.lit 4)) (.lit 48)) (.binary (.shr 32 false) (.var 1) (.lit 2))
/-- What a Post warp keeps besides. Its registers are the first group's, and the second's are `945` on. -/
def carryP (g : Nat) : List (Nat × Term) :=
  carry 9 ++ [(369, .var 4), (1309 + 945 * g, rowT), (1310 + 945 * g, .binary (.shl 32) rowT (.lit 4)), (1311 + 945 * g, .binary (.shl 32) rowT (.lit 6))]
def headP (g q : Nat) : List (Nat × Term) :=
  carryP g ++ [(1305 + 945 * g, .lit (q % 2)), (1312 + 945 * g, .lit (q % 2)), (1313 + 945 * g, .lit 0), (1314 + 945 * g, .lit (q / 2 % 2)), (1315 + 945 * g, .lit (q % 2))]
/-- The coefficients that a lane keeps for its split, each twice, and its eight sums. -/
def coefs : List Nat :=
  [1370, 1373, 1376, 1379, 1382, 1385, 1386, 1387, 1388, 1389, 1390, 1391, 1394, 1397, 1400, 1403, 1406, 1409, 1410, 1411, 1412, 1413, 1414, 1415, 1418, 1421, 1424, 1427, 1430, 1433, 1434, 1435, 1436, 1437, 1438, 1439, 1442, 1445, 1448, 1451, 1454, 1457, 1458, 1459, 1460, 1461, 1462, 1463]
def sums : List Nat := [1465, 1466, 1467, 1468, 1469, 1470, 1471, 1472]
def freeP (g : Nat) : List Nat := (coefs ++ sums).map (· + 945 * g)
def frees (l : List Nat) : List (Nat × Term) := l.zipIdx.map fun (r, k) => (r, .var (100 + k))
/-- Before the `k`-th hidden block, the number 18 being the phase of the coefficients. -/
def headPk (g q k : Nat) : List (Nat × Term) :=
  carryP g ++ [(1305 + 945 * g, .lit (q % 2)), (1312 + 945 * g, .lit ((q + k / 4) % 2)), (1313 + 945 * g, .lit (k % 4)), (1314 + 945 * g, .var 18), (1315 + 945 * g, .lit (q % 2)),
    (1464 + 945 * g, .lit k), (1473 + 945 * g, .lit ((q + k / 4) % 2)), (1474 + 945 * g, .lit (k % 4))] ++ frees (freeP g)

/-- After the last. -/
def headPe (g q : Nat) : List (Nat × Term) :=
  carryP g ++ [(1305 + 945 * g, .lit (q % 2)), (1312 + 945 * g, .lit ((q + 1) % 2)), (1313 + 945 * g, .lit 0), (1314 + 945 * g, .lit (q / 2 % 2)), (1315 + 945 * g, .lit (q % 2))] ++ frees (sums.map (· + 945 * g))

/-- Tile rows and a warp's among them, where the partials are drained. -/
def head4 (q : Nat) : List (Nat × Term) :=
  carry 9 ++ [(369, .var 4), (3197, .binary (.and 32) (.var 3) (.lit 3)), (3199, .lit (q % 2)), (3200, .var 328), (3201, .binary (.shl 32) (.binary (.and 32) (.var 3) (.lit 3)) (.lit 4)),
    (3202, .binary (.mulWide 32 false) (.binary (.mulLo 32) (.var 6) (.lit 20)) (.lit 6144)), (3203, .lit (q % 2)), (3204, .lit (q / 2 % 2))]

/-- Mix's, at the token 16. -/
def headM : List (Nat × Term) :=
  let l := Term.var 1
  let far : Term := .binary (.add 32) l (.lit 4294967272)
  let low : Term := .binary (.setp .lt 32 false) l (.lit 4)
  let comb : Term := .binary (.setp .lt 32 false) far (.lit 4294967280)
  carry 2 ++ [(3315, .var 16), (3317, .binary (.mulWide 32 false) (.binary (.mulLo 32) (.var 6) (.lit 20)) (.lit 6144)), (3318, .binary (.shl 32) l (.lit 6)), (3319, .binary (.min 32 false) l (.lit 23)),
    (3320, .var 210), (3321, .var 211), (3323, far), (3330, .binary (.add 64) (.var 200) (.binary (.shl 64) (.ternary .selp (.lit 0) (.ternary .selp (.lit 2) (.lit 1) (.binary (.setp .gt 32 false) l (.lit 7))) low) (.lit 2))),
    (3334, .binary (.add 64) (.var 202) (.binary (.mulWide 32 false) l (.lit 4))), (3335, .var 212), (3336, .var 213), (3337, .var 214), (3343, .ternary .selp (.lit 2) (.lit 4) comb),
    (3344, .ternary .selp (.binary (.and 32) l (.lit 3)) (.binary (.add 32) l (.lit 4294967288)) comb), (3347, .ternary .selp (.var 204) (.ternary .selp (.var 206) (.var 208) comb) low), (3348, .var 392), (3349, .var 328)]
/-- After its last weighing, and before another, the `v17`-th. -/
def freeM : List Nat := [3471, 3431]
def headMe : List (Nat × Term) := headM ++ frees freeM
def headMp : List (Nat × Term) := headMe ++ [(3472, .var 17)]

/-- What the last lines read. -/
def headT : List (Nat × Term) := [(2, .var 2), (12, .lit 2621440), (15, .var 3), (17, .var 1)]
def headT3 : List (Nat × Term) := headT ++ [(369, .var 4)]
/-- Norm's, for its next ticket. -/
def headN : List (Nat × Term) :=
  headT ++ [(3505, .binary (.shl 32) (.var 2) (.lit 2)), (3506, .var 264), (3509, .binary (.mulLo 32) (.binary (.shr 32 false) (.binary (.add 32) (.var 264) (.lit 1)) (.lit 1)) (.lit 3)),
    (3511, .var 270), (3513, .var 266), (3514, .var 268), (3515, .var 269), (3517, .var 272)]

end Lachesis.MegaMhc
