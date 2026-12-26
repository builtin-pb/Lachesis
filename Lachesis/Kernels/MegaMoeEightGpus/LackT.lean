import Kernels.MegaMoeEightGpus.Others2

/-! # The work loops' lines, counted against each other: the tables

Written by `notes/h/hang/genl.py`. A warp elects one lane, always the same, which makes the warp's arrivals (`Kernels/MegaMoeEightGpus/Sole.lean`); behind them the whole warp meets. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

/-- Wherever a thread of a role of `m` meets its warp or stands for good, the table gives no less than `-d`. -/
def overOk (m d : Nat) (l : List (Nat × Nat × Int)) : Bool := (List.range len).all fun q => Nat.beq (Nat.land (roleAt q) m) 0 || !((line q).2.mask.isSome || standLs.any (Nat.beq q)) || match tab l q with | some x => decide (-(d : Int) ≤ x) | none => false
/-- Lines `Ls` against lines `Bs` that count the other way. -/
def vs (Ls Bs : List Nat) : List (Nat × Int) := Ls.map (·, 1) ++ Bs.map (·, -1)

/-- The branches that the lane elected of the tokens' loader does not take. -/
def laShun : List (Nat × Nat) := [(1403, 1419), (1436, 1443)]
/-- The branches that the lane elected of the weights' loader does not take. -/
def lbShun : List (Nat × Nat) := [(1719, 1757), (1778, 1818), (1839, 1879), (1900, 1940)]
/-- The branches that the lane elected of the matrix unit does not take. -/
def mmShun : List (Nat × Nat) := [(2190, 2243), (2252, 2256), (2265, 2268), (2289, 2340), (2349, 2353), (2362, 2365)]
/-- The branches that the lane elected of the relay does not take. -/
def reShun : List (Nat × Nat) := [(2527, 2534), (2554, 2561), (2581, 2588), (2608, 2615)]
/-- How many more arrivals at the lines [1418] than meetings behind them the lane elected of the tokens' loader has made. -/
def laArr0 : List (Nat × Nat × Int) := [(0, 27, 0), (117, 122, 0), (138, 143, 0), (277, 286, 0), (1088, 1092, 0), (1211, 1419, 0), (1419, 1420, 1), (1420, 1450, 0), (6486, 6487, 0)]
theorem laArr0_ok : tabX 768 laShun laArr0 (vs [1418] [1419]) = true ∧ overOk 768 0 laArr0 = true := by decide +kernel
/-- How many more arrivals at the lines [1413] than meetings behind them the lane elected of the tokens' loader has made. -/
def laArr3 : List (Nat × Nat × Int) := [(0, 27, 0), (117, 122, 0), (138, 143, 0), (277, 286, 0), (1088, 1092, 0), (1211, 1414, 0), (1414, 1420, 1), (1420, 1450, 0), (6486, 6487, 0)]
theorem laArr3_ok : tabX 768 laShun laArr3 (vs [1413] [1419]) = true ∧ overOk 768 0 laArr3 = true := by decide +kernel
/-- How many more arrivals at the lines [1417] than meetings behind them the lane elected of the tokens' loader has made. -/
def laArr4 : List (Nat × Nat × Int) := [(0, 27, 0), (117, 122, 0), (138, 143, 0), (277, 286, 0), (1088, 1092, 0), (1211, 1418, 0), (1418, 1420, 1), (1420, 1450, 0), (6486, 6487, 0)]
theorem laArr4_ok : tabX 768 laShun laArr4 (vs [1417] [1419]) = true ∧ overOk 768 0 laArr4 = true := by decide +kernel
/-- How many more arrivals at the lines [1756, 1817, 1878, 1939, 1738, 1798, 1859, 1920] than meetings behind them the lane elected of the weights' loader has made. -/
def lbArr1 : List (Nat × Nat × Int) := [(0, 27, 0), (117, 122, 0), (138, 143, 0), (277, 286, 0), (1088, 1094, 0), (1095, 1102, 0), (1450, 1739, 0), (1739, 1740, 1), (1740, 1757, 0), (1757, 1758, 1), (1758, 1799, 0), (1799, 1800, 1), (1800, 1818, 0), (1818, 1819, 1), (1819, 1860, 0), (1860, 1861, 1), (1861, 1879, 0), (1879, 1880, 1), (1880, 1921, 0), (1921, 1922, 1), (1922, 1940, 0), (1940, 1941, 1), (1941, 1952, 0), (6483, 6487, 0)]
theorem lbArr1_ok : tabX 3072 lbShun lbArr1 (vs [1756, 1817, 1878, 1939, 1738, 1798, 1859, 1920] [1757, 1818, 1879, 1940]) = true ∧ overOk 3072 0 lbArr1 = true := by decide +kernel
/-- How many more arrivals at the lines [1749, 1810, 1871, 1932, 1731, 1791, 1852, 1913] than meetings behind them the lane elected of the weights' loader has made. -/
def lbArr5 : List (Nat × Nat × Int) := [(0, 27, 0), (117, 122, 0), (138, 143, 0), (277, 286, 0), (1088, 1094, 0), (1095, 1102, 0), (1450, 1732, 0), (1732, 1740, 1), (1740, 1750, 0), (1750, 1758, 1), (1758, 1792, 0), (1792, 1800, 1), (1800, 1811, 0), (1811, 1819, 1), (1819, 1853, 0), (1853, 1861, 1), (1861, 1872, 0), (1872, 1880, 1), (1880, 1914, 0), (1914, 1922, 1), (1922, 1933, 0), (1933, 1941, 1), (1941, 1952, 0), (6483, 6487, 0)]
theorem lbArr5_ok : tabX 3072 lbShun lbArr5 (vs [1749, 1810, 1871, 1932, 1731, 1791, 1852, 1913] [1757, 1818, 1879, 1940]) = true ∧ overOk 3072 0 lbArr5 = true := by decide +kernel
/-- How many more arrivals at the lines [1754, 1815, 1876, 1937, 1736, 1796, 1857, 1918] than meetings behind them the lane elected of the weights' loader has made. -/
def lbArr6 : List (Nat × Nat × Int) := [(0, 27, 0), (117, 122, 0), (138, 143, 0), (277, 286, 0), (1088, 1094, 0), (1095, 1102, 0), (1450, 1737, 0), (1737, 1740, 1), (1740, 1755, 0), (1755, 1758, 1), (1758, 1797, 0), (1797, 1800, 1), (1800, 1816, 0), (1816, 1819, 1), (1819, 1858, 0), (1858, 1861, 1), (1861, 1877, 0), (1877, 1880, 1), (1880, 1919, 0), (1919, 1922, 1), (1922, 1938, 0), (1938, 1941, 1), (1941, 1952, 0), (6483, 6487, 0)]
theorem lbArr6_ok : tabX 3072 lbShun lbArr6 (vs [1754, 1815, 1876, 1937, 1736, 1796, 1857, 1918] [1757, 1818, 1879, 1940]) = true ∧ overOk 3072 0 lbArr6 = true := by decide +kernel
/-- How many more arrivals at the lines [2531, 2558, 2585, 2612] than meetings behind them the lane elected of the relay has made. -/
def reArr2 : List (Nat × Nat × Int) := [(0, 27, 0), (117, 122, 0), (138, 143, 0), (277, 286, 0), (1088, 1090, 0), (1102, 1104, 0), (1952, 1959, 0), (2390, 2532, 0), (2532, 2535, 1), (2535, 2559, 0), (2559, 2562, 1), (2562, 2586, 0), (2586, 2589, 1), (2589, 2613, 0), (2613, 2616, 1), (2616, 2626, 0), (6486, 6487, 0)]
theorem reArr2_ok : tabX 8192 reShun reArr2 (vs [2531, 2558, 2585, 2612] [2534, 2561, 2588, 2615]) = true ∧ overOk 8192 0 reArr2 = true := by decide +kernel
/-- How many more arrivals at the lines [2533, 2560, 2587, 2614] than meetings behind them the lane elected of the relay has made. -/
def reArr7 : List (Nat × Nat × Int) := [(0, 27, 0), (117, 122, 0), (138, 143, 0), (277, 286, 0), (1088, 1090, 0), (1102, 1104, 0), (1952, 1959, 0), (2390, 2534, 0), (2534, 2535, 1), (2535, 2561, 0), (2561, 2562, 1), (2562, 2588, 0), (2588, 2589, 1), (2589, 2615, 0), (2615, 2616, 1), (2616, 2626, 0), (6486, 6487, 0)]
theorem reArr7_ok : tabX 8192 reShun reArr7 (vs [2533, 2560, 2587, 2614] [2534, 2561, 2588, 2615]) = true ∧ overOk 8192 0 reArr7 = true := by decide +kernel
/-- How many more arrivals at the lines [2255, 2352] than meetings behind them the lane elected of the matrix unit has made. -/
def mmArr8 : List (Nat × Nat × Int) := [(0, 27, 0), (117, 122, 0), (138, 143, 0), (277, 286, 0), (1088, 1090, 0), (1102, 1104, 0), (1952, 1954, 0), (1959, 2256, 0), (2256, 2269, 1), (2269, 2353, 0), (2353, 2366, 1), (2366, 2394, 0), (6486, 6487, 0)]
theorem mmArr8_ok : tabX 4096 mmShun mmArr8 (vs [2255, 2352] [2268, 2365]) = true ∧ overOk 4096 0 mmArr8 = true := by decide +kernel
/-- The same of the tokens' loader's arrival at a round's end. -/
def laEnd : List (Nat × Nat × Int) := [(0, 27, 0), (117, 122, 0), (138, 143, 0), (277, 286, 0), (1088, 1092, 0), (1211, 1443, 0), (1443, 1444, 1), (1444, 1450, 0), (6486, 6487, 0)]
theorem laEnd_ok : tabX 768 laShun laEnd (vs [1442] [1443]) = true ∧ overOk 768 0 laEnd = true := by decide +kernel
/-- How many more meetings behind its steps than waits for a stage a lane of the tokens' loader has made, by its line. -/
def laMet : List (Nat × Nat × Int) := [(0, 27, 0), (117, 122, 0), (138, 143, 0), (277, 286, 0), (1088, 1092, 0), (1211, 1234, 0), (1234, 1244, -1), (1244, 1254, -2), (1254, 1264, -3), (1264, 1274, -4), (1274, 1284, -5), (1284, 1288, -6), (1288, 1396, 0), (1396, 1420, -1), (1420, 1450, 0), (6486, 6487, -6)]
theorem laMet_ok : tabX 768 [] laMet (vs [1419] [1233, 1243, 1253, 1263, 1273, 1283, 1395]) = true := by decide +kernel
/-- How many more elections for a step than waits for a stage a lane of the tokens' loader has made, by its line. -/
def laElect : List (Nat × Nat × Int) := [(0, 27, 0), (117, 122, 0), (138, 143, 0), (277, 286, 0), (1088, 1092, 0), (1211, 1234, 0), (1234, 1244, -1), (1244, 1254, -2), (1254, 1264, -3), (1264, 1274, -4), (1274, 1284, -5), (1284, 1288, -6), (1288, 1396, 0), (1396, 1400, -1), (1400, 1450, 0), (6486, 6487, -6)]
theorem laElect_ok : tabX 768 [] laElect (vs [1399] [1233, 1243, 1253, 1263, 1273, 1283, 1395]) = true := by decide +kernel
/-- How many more meetings behind its steps than waits for a stage a lane of the weights' loader has made, by its line. -/
def lbMet : List (Nat × Nat × Int) := [(0, 27, 0), (117, 122, 0), (138, 143, 0), (277, 286, 0), (1088, 1094, 0), (1095, 1102, 0), (1450, 1712, 0), (1712, 1758, -1), (1758, 1771, 0), (1771, 1819, -1), (1819, 1832, 0), (1832, 1880, -1), (1880, 1893, 0), (1893, 1941, -1), (1941, 1952, 0), (6483, 6487, 0)]
theorem lbMet_ok : tabX 3072 [] lbMet (vs [1757, 1818, 1879, 1940] [1711, 1770, 1831, 1892]) = true := by decide +kernel
/-- How many more elections for a step than waits for a stage a lane of the weights' loader has made, by its line. -/
def lbElect : List (Nat × Nat × Int) := [(0, 27, 0), (117, 122, 0), (138, 143, 0), (277, 286, 0), (1088, 1094, 0), (1095, 1102, 0), (1450, 1712, 0), (1712, 1716, -1), (1716, 1771, 0), (1771, 1775, -1), (1775, 1832, 0), (1832, 1836, -1), (1836, 1893, 0), (1893, 1897, -1), (1897, 1952, 0), (6483, 6487, 0)]
theorem lbElect_ok : tabX 3072 [] lbElect (vs [1715, 1774, 1835, 1896] [1711, 1770, 1831, 1892]) = true := by decide +kernel
/-- How many more meetings behind its steps than waits for a stage a lane of the matrix unit has made, by its line. -/
def mmMet : List (Nat × Nat × Int) := [(0, 27, 0), (117, 122, 0), (138, 143, 0), (277, 286, 0), (1088, 1090, 0), (1102, 1104, 0), (1952, 1954, 0), (1959, 2182, 0), (2182, 2269, -1), (2269, 2281, 0), (2281, 2366, -1), (2366, 2394, 0), (6486, 6487, 0)]
theorem mmMet_ok : tabX 4096 [] mmMet (vs [2268, 2365] [2181, 2280]) = true := by decide +kernel
/-- How many more elections for a step than waits for a stage a lane of the matrix unit has made, by its line. -/
def mmElect : List (Nat × Nat × Int) := [(0, 27, 0), (117, 122, 0), (138, 143, 0), (277, 286, 0), (1088, 1090, 0), (1102, 1104, 0), (1952, 1954, 0), (1959, 2182, 0), (2182, 2249, -1), (2249, 2281, 0), (2281, 2346, -1), (2346, 2394, 0), (6486, 6487, 0)]
theorem mmElect_ok : tabX 4096 [] mmElect (vs [2248, 2345] [2181, 2280]) = true := by decide +kernel
/-- How many more meetings behind its steps than waits for a stage a lane of the relay has made, by its line. -/
def reMet : List (Nat × Nat × Int) := [(0, 27, 0), (117, 122, 0), (138, 143, 0), (277, 286, 0), (1088, 1090, 0), (1102, 1104, 0), (1952, 1959, 0), (2390, 2520, 0), (2520, 2535, -1), (2535, 2547, 0), (2547, 2562, -1), (2562, 2574, 0), (2574, 2589, -1), (2589, 2601, 0), (2601, 2616, -1), (2616, 2626, 0), (6486, 6487, 0)]
theorem reMet_ok : tabX 8192 [] reMet (vs [2534, 2561, 2588, 2615] [2519, 2546, 2573, 2600]) = true := by decide +kernel
/-- How many more elections for a step than waits for a stage a lane of the relay has made, by its line. -/
def reElect : List (Nat × Nat × Int) := [(0, 27, 0), (117, 122, 0), (138, 143, 0), (277, 286, 0), (1088, 1090, 0), (1102, 1104, 0), (1952, 1959, 0), (2390, 2520, 0), (2520, 2524, -1), (2524, 2547, 0), (2547, 2551, -1), (2551, 2574, 0), (2574, 2578, -1), (2578, 2601, 0), (2601, 2605, -1), (2605, 2626, 0), (6486, 6487, 0)]
theorem reElect_ok : tabX 8192 [] reElect (vs [2523, 2550, 2577, 2604] [2519, 2546, 2573, 2600]) = true := by decide +kernel
/-- How many more times a lane of the epilogue has given an accumulator back than waited for a letter, by its line. -/
def epBack : List (Nat × Nat × Int) := [(0, 27, 0), (117, 122, 0), (138, 143, 0), (277, 283, 0), (284, 286, 0), (1088, 1090, 0), (1102, 1107, 0), (3249, 3437, 0), (3437, 4912, -1), (4912, 5189, 0), (5189, 5686, -1), (5686, 5767, 0), (5767, 6483, -1), (6486, 6487, -1), (6492, 6496, -1), (6496, 6497, 0), (6497, 6501, -1), (6501, 6502, 0)]
theorem epBack_ok : tabX 4294901760 [] epBack (vs [4911, 5685, 6495, 6500] [3436]) = true ∧ overOk 4294901760 1 epBack = true := by decide +kernel
/-- How many more rounds a lane of the tokens' loader has ended than letters waited for, by its line. -/
def laRnd : List (Nat × Nat × Int) := [(0, 27, 0), (117, 122, 0), (138, 143, 0), (277, 286, 0), (1088, 1092, 0), (1211, 1222, 0), (1222, 1444, -1), (1444, 1450, 0), (6486, 6487, -1)]
theorem laRnd_ok : tabX 768 [] laRnd (vs [1443] [1221]) = true := by decide +kernel
/-- How many more times a scheduler's lane that tells has been at the lines [1192, 3102, 3196, 3223] than met behind them. -/
def schedA : List (Nat × Nat × Int) := [(0, 27, 0), (117, 122, 0), (138, 143, 0), (277, 286, 0), (1088, 1090, 0), (1102, 1106, 0), (1107, 1193, 0), (1193, 1205, 1), (1205, 1211, 0), (2626, 3103, 0), (3103, 3111, 1), (3111, 3197, 0), (3197, 3209, 1), (3209, 3224, 0), (3224, 3233, 1), (3233, 3249, 0), (6486, 6487, 0)]
theorem schedA_ok : tabX 16384 [(2627, 2628), (1186, 1204), (3095, 3110), (3190, 3208), (3216, 3232)] schedA (vs [1192, 3102, 3196, 3223] [1204, 3110, 3208, 3232]) = true ∧ overOk 16384 0 schedA = true := by decide +kernel
/-- How many more times a scheduler's lane that tells has been at the lines [1199, 3107, 3203, 3229] than met behind them. -/
def schedF : List (Nat × Nat × Int) := [(0, 27, 0), (117, 122, 0), (138, 143, 0), (277, 286, 0), (1088, 1090, 0), (1102, 1106, 0), (1107, 1200, 0), (1200, 1205, 1), (1205, 1211, 0), (2626, 3108, 0), (3108, 3111, 1), (3111, 3204, 0), (3204, 3209, 1), (3209, 3230, 0), (3230, 3233, 1), (3233, 3249, 0), (6486, 6487, 0)]
theorem schedF_ok : tabX 16384 [(2627, 2628), (1186, 1204), (3095, 3110), (3190, 3208), (3216, 3232)] schedF (vs [1199, 3107, 3203, 3229] [1204, 3110, 3208, 3232]) = true ∧ overOk 16384 0 schedF = true := by decide +kernel
/-- How many more times a scheduler's lane that tells has been at the lines [1203, 3109, 3207, 3231] than met behind them. -/
def schedH : List (Nat × Nat × Int) := [(0, 27, 0), (117, 122, 0), (138, 143, 0), (277, 286, 0), (1088, 1090, 0), (1102, 1106, 0), (1107, 1204, 0), (1204, 1205, 1), (1205, 1211, 0), (2626, 3110, 0), (3110, 3111, 1), (3111, 3208, 0), (3208, 3209, 1), (3209, 3232, 0), (3232, 3233, 1), (3233, 3249, 0), (6486, 6487, 0)]
theorem schedH_ok : tabX 16384 [(2627, 2628), (1186, 1204), (3095, 3110), (3190, 3208), (3216, 3232)] schedH (vs [1203, 3109, 3207, 3231] [1204, 3110, 3208, 3232]) = true ∧ overOk 16384 0 schedH = true := by decide +kernel
/-- How many more meetings behind its tellings than turns ended a scheduler's lane has made. -/
def schedT : List (Nat × Nat × Int) := [(0, 27, 0), (117, 122, 0), (138, 143, 0), (277, 286, 0), (1088, 1090, 0), (1102, 1106, 0), (1107, 1205, 0), (1205, 1211, 1), (2626, 3111, 0), (3111, 3118, 1), (3118, 3209, 0), (3209, 3215, 1), (3215, 3233, 0), (3233, 3245, 1)]
theorem schedT_ok : tabX 16384 [(2627, 2628)] schedT (vs [1204, 3110, 3208, 3232] [1210, 3117, 3214]) = true := by decide +kernel
/-- How many more letters a lane of the warp has waited for than looked at, by its line. -/
def laSeen : List (Nat × Nat × Int) := [(0, 27, 0), (117, 122, 0), (138, 143, 0), (277, 286, 0), (1088, 1092, 0), (1211, 1222, 0), (1222, 1227, 1), (1227, 1450, 0), (6486, 6487, 0)]
theorem laSeen_ok : tabX 768 [] laSeen (vs [1221] [1226]) = true := by decide +kernel
/-- That a lane that waits for a letter has not left the loop. -/
def laOut : List (Nat × Nat × Int) := [(0, 27, 0), (117, 122, 0), (138, 143, 0), (277, 286, 0), (1088, 1092, 0), (1211, 1228, 0), (1228, 1288, 1), (1288, 1450, 0), (6486, 6487, 1)]
theorem laOut_ok : tabX 768 [] laOut (vs [1227] []) = true := by decide +kernel
/-- How many more letters a lane of the warp has waited for than looked at, by its line. -/
def lbSeen : List (Nat × Nat × Int) := [(0, 27, 0), (117, 122, 0), (138, 143, 0), (277, 286, 0), (1088, 1094, 0), (1095, 1102, 0), (1450, 1637, 0), (1637, 1642, 1), (1642, 1952, 0), (6483, 6487, 0)]
theorem lbSeen_ok : tabX 3072 [] lbSeen (vs [1636] [1641]) = true := by decide +kernel
/-- That a lane that waits for a letter has not left the loop. -/
def lbOut : List (Nat × Nat × Int) := [(0, 27, 0), (117, 122, 0), (138, 143, 0), (277, 286, 0), (1088, 1094, 0), (1095, 1102, 0), (1450, 1952, 0), (6483, 6484, 0), (6484, 6487, 1)]
theorem lbOut_ok : tabX 3072 [] lbOut (vs [6483] []) = true := by decide +kernel
/-- How many more letters a lane of the warp has waited for than looked at, by its line. -/
def mmSeen : List (Nat × Nat × Int) := [(0, 27, 0), (117, 122, 0), (138, 143, 0), (277, 286, 0), (1088, 1090, 0), (1102, 1104, 0), (1952, 1954, 0), (1959, 2100, 0), (2100, 2104, 1), (2104, 2394, 0), (6486, 6487, 0)]
theorem mmSeen_ok : tabX 4096 [] mmSeen (vs [2099] [2103]) = true := by decide +kernel
/-- That a lane that waits for a letter has not left the loop. -/
def mmOut : List (Nat × Nat × Int) := [(0, 27, 0), (117, 122, 0), (138, 143, 0), (277, 286, 0), (1088, 1090, 0), (1102, 1104, 0), (1952, 1954, 0), (1959, 2378, 0), (2378, 2394, 1), (6486, 6487, 1)]
theorem mmOut_ok : tabX 4096 [] mmOut (vs [2377] []) = true := by decide +kernel
/-- How many more letters a lane of the warp has waited for than looked at, by its line. -/
def reSeen : List (Nat × Nat × Int) := [(0, 27, 0), (117, 122, 0), (138, 143, 0), (277, 286, 0), (1088, 1090, 0), (1102, 1104, 0), (1952, 1959, 0), (2390, 2491, 0), (2491, 2495, 1), (2495, 2626, 0), (6486, 6487, 0)]
theorem reSeen_ok : tabX 8192 [] reSeen (vs [2490] [2494]) = true := by decide +kernel
/-- That a lane that waits for a letter has not left the loop. -/
def reOut : List (Nat × Nat × Int) := [(0, 27, 0), (117, 122, 0), (138, 143, 0), (277, 286, 0), (1088, 1090, 0), (1102, 1104, 0), (1952, 1959, 0), (2390, 2391, 0), (2391, 2394, 1), (2394, 2626, 0), (6486, 6487, 1)]
theorem reOut_ok : tabX 8192 [] reOut (vs [2390] []) = true := by decide +kernel
/-- How many more letters a lane of the warp has waited for than looked at, by its line. -/
def epSeen : List (Nat × Nat × Int) := [(0, 27, 0), (117, 122, 0), (138, 143, 0), (277, 283, 0), (284, 286, 0), (1088, 1090, 0), (1102, 1107, 0), (3249, 3437, 0), (3437, 3442, 1), (3442, 6483, 0), (6486, 6487, 0), (6492, 6502, 0)]
theorem epSeen_ok : tabX 4294901760 [] epSeen (vs [3436] [3441]) = true := by decide +kernel
/-- That a lane that waits for a letter has not left the loop. -/
def epOut : List (Nat × Nat × Int) := [(0, 27, 0), (117, 122, 0), (138, 143, 0), (277, 283, 0), (284, 286, 0), (1088, 1090, 0), (1102, 1107, 0), (3249, 5768, 0), (5768, 6483, 1), (6486, 6487, 1), (6492, 6502, 0)]
theorem epOut_ok : tabX 4294901760 [] epOut (vs [5767] []) = true := by decide +kernel
end Lachesis.MegaMoeEightGpus
