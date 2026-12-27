import Kernels.GatedDelta.BlockCut
import Kernels.GatedDelta.ProtocolTrace

/-! # Warps 0 to 3 invert the diagonal blocks: what they do for a pair of chunks

Thread `p < 128`, chunks `n` and `n+1`, `n` even. A thread holds row
`row p` and the sixteen columns from `col p`, and those from `col p + 32`,
of a 64 by 64 matrix. -/

namespace Lachesis.GatedDelta
open Front Flow
namespace Inverse

def row (p : Nat) := 16*(p/32) + p%16
def col (p : Nat) := 16*(p/16%2)

/-- Entry `(i, j)` of the matrix at `m`: two bytes, the columns of a row interleaved for `ldmatrix`. -/
def cell (m i j : Nat) : Nat := let a := m + 2*(64*i + j); a ^^^ ((a/8) &&& 112)
/-- The stage of the inverse of chunk `n+u`, and of its weights. -/
def inv (n u : Nat) := 148480 + 8192*((n+u)%3)
def wei (u : Nat) := 173056 + 8192*u
def gate (n i : Nat) := 222208 + 256*(n%5) + 4*i
def beta (n i : Nat) := 224768 + 256*(n%5) + 4*i
/-- The lane `s` of the lane's own eight. -/
def lane (p s : Nat) := p%32/8*8 + s

def hold (x : Channel) (back : Bool) (i n u r : Nat) : Op := .wait (x.word back n) (x.turn i n u + if back then 0 else 1) r
def tell (x : Channel) (back : Bool) (i n u p r : Nat) : Op := .arrive (x.word back n) (x.turn i n u) p r

/-- The logarithms' prefixes at this row, for both chunks. -/
def gates (p i n : Nat) : List Code :=
  [.run (List.range' 558 4) [],
   .op 562 (hold .gate false i n 0 483),
   .run (List.range' 563 9) [],
   .op 572 (.ld 4 (gate n (row p)) [493]),
   .run (List.range' 573 3) [],
   .op 576 (hold .gate false i (n+1) 0 497),
   .run (List.range' 577 8) [579, 581],
   .op 585 (.ld 4 (gate (n+1) (row p)) [504]),
   .run (List.range' 586 6) []]
/-- The decays' products from a column to this row: one exponential for each of the columns left of it, a zero for the others. -/
def powers (p n : Nat) : List Code :=
  (if col p ≤ row p then
    [.op 592 (.ld 4 (gate n (col p)) [510]), .run [593,594] [], .op 595 (.ld 4 (gate (n+1) (col p)) [512]), .run [596,597] []]
  else []) ++
  (List.range 62).flatMap fun k =>
    let c := col p + (1 + k/2) + if 16 ≤ 1 + k/2 then 16 else 0
    .run [598+6*k, 599+6*k, 600+6*k] [] ::
      if c ≤ row p then [.op (601+6*k) (.ld 4 (gate (n+k%2) c) [516+4*k]), .run [602+6*k, 603+6*k] []] else []
/-- The gates' return, and the two weights at this row. -/
def betas (p i n : Nat) : List Code :=
  [.run (List.range' 970 15) [],
   .op 985 (tell .gate true i n 0 p 777),
   .op 986 (tell .gate true i (n+1) 0 p 778),
   .run (List.range' 987 3) [],
   .op 990 (hold .beta false i n 0 782),
   .run (List.range' 991 9) [],
   .op 1000 (.ld 4 (beta n (row p)) [792]),
   .run (List.range' 1001 3) [],
   .op 1004 (hold .beta false i (n+1) 0 796),
   .run (List.range' 1005 9) [1007, 1009],
   .op 1014 (.ld 4 (beta (n+1) (row p)) [804])]
/-- The two products of keys, scaled by the decays and the weights. -/
def scaled (p i n : Nat) : List Code :=
  [.run (List.range' 1015 3) [],
   .op 1018 (hold .inverse true i n 0 808),
   .run (List.range' 1019 6) [],
   .op 1025 (hold .kk false i n 0 815),
   .op 1026 (.fence .tcAfter),
   .op 1027 (.tcLd .s16x32bx2 16 0 256 [816, 817, 818, 819, 820, 821, 822, 823, 824, 825, 826, 827, 828, 829, 830, 831]),
   .run (List.range' 1028 8) [],
   .op 1036 (.tcLd .s16x32bx2 16 0 288 [840, 841, 842, 843, 844, 845, 846, 847, 848, 849, 850, 851, 852, 853, 854, 855]),
   .run (List.range' 1037 8) [],
   .op 1045 (.tcWait false),
   .op 1046 (.fence .tcBefore),
   .op 1047 (tell .kk true i n 0 p 864),
   .run (List.range' 1048 47) [],
   .op 1095 (.st 4 (cell (inv n 0) (row p) (col p)) [913, 910, 907, 904]),
   .run (List.range' 1096 4) [],
   .op 1100 (.st 4 (cell (inv n 0) (row p) (col p + 8)) [901, 898, 895, 892]),
   .run (List.range' 1101 44) [],
   .op 1145 (.st 4 (cell (inv n 0) (row p) (col p + 32)) [971, 968, 965, 962]),
   .run (List.range' 1146 4) [],
   .op 1150 (.st 4 (cell (inv n 0) (row p) (col p + 40)) [959, 956, 953, 950]),
   .run (List.range' 1151 3) [],
   .op 1154 (hold .inverse true i (n+1) 0 983),
   .run (List.range' 1155 5) [1157, 1159],
   .op 1160 (.fence (.proxy (.sp .shared))),
   .op 1161 (hold .kk false i (n+1) 0 987),
   .op 1162 (.fence .tcAfter),
   .op 1163 (.tcLd .s16x32bx2 16 0 320 [988, 989, 990, 991, 992, 993, 994, 995, 996, 997, 998, 999, 1000, 1001, 1002, 1003]),
   .run (List.range' 1164 8) [],
   .op 1172 (.tcLd .s16x32bx2 16 0 352 [1012, 1013, 1014, 1015, 1016, 1017, 1018, 1019, 1020, 1021, 1022, 1023, 1024, 1025, 1026, 1027]),
   .run (List.range' 1173 8) [],
   .op 1181 (.tcWait false),
   .op 1182 (.fence .tcBefore),
   .op 1183 (tell .kk true i (n+1) 0 p 1036),
   .run (List.range' 1184 47) [],
   .op 1231 (.st 4 (cell (inv n 1) (row p) (col p)) [1085, 1082, 1079, 1076]),
   .run (List.range' 1232 4) [],
   .op 1236 (.st 4 (cell (inv n 1) (row p) (col p + 8)) [1073, 1070, 1067, 1064]),
   .run (List.range' 1237 44) [],
   .op 1281 (.st 4 (cell (inv n 1) (row p) (col p + 32)) [1143, 1140, 1137, 1134]),
   .run (List.range' 1282 4) [],
   .op 1286 (.st 4 (cell (inv n 1) (row p) (col p + 40)) [1131, 1128, 1125, 1122])]
/-- The eight-by-eight diagonal inverses. -/
def diagonal (p n : Nat) : List Code :=
  [.run (List.range' 1287 1) [],
   .op 1288 (.bar .inverse),
   .run (List.range' 1289 2) [],
   .op 1291 (.ld 4 (cell (inv n (p/64)) (p%64) (8*(p%64/8))) [1155, 1156, 1157, 1158]),
   .run (List.range' 1292 22) [],
   .op 1314 (.shfl (lane p 1) 1183 1185 1186),
   .run (List.range' 1315 5) [],
   .op 1320 (.shfl (lane p 2) 1189 1192 1193),
   .run (List.range' 1321 3) [],
   .op 1324 (.shfl (lane p 2) 1190 1197 1198),
   .run (List.range' 1325 5) [],
   .op 1330 (.shfl (lane p 3) 1196 1204 1205),
   .run (List.range' 1331 3) [],
   .op 1334 (.shfl (lane p 3) 1201 1209 1210),
   .run (List.range' 1335 3) [],
   .op 1338 (.shfl (lane p 3) 1202 1214 1215),
   .run (List.range' 1339 5) [],
   .op 1344 (.shfl (lane p 4) 1208 1221 1222),
   .run (List.range' 1345 3) [],
   .op 1348 (.shfl (lane p 4) 1213 1226 1227),
   .run (List.range' 1349 3) [],
   .op 1352 (.shfl (lane p 4) 1218 1231 1232),
   .run (List.range' 1353 3) [],
   .op 1356 (.shfl (lane p 4) 1219 1236 1237),
   .run (List.range' 1357 5) [],
   .op 1362 (.shfl (lane p 5) 1225 1243 1244),
   .run (List.range' 1363 3) [],
   .op 1366 (.shfl (lane p 5) 1230 1248 1249),
   .run (List.range' 1367 3) [],
   .op 1370 (.shfl (lane p 5) 1235 1253 1254),
   .run (List.range' 1371 3) [],
   .op 1374 (.shfl (lane p 5) 1240 1258 1259),
   .run (List.range' 1375 3) [],
   .op 1378 (.shfl (lane p 5) 1241 1263 1264),
   .run (List.range' 1379 5) [],
   .op 1384 (.shfl (lane p 6) 1247 1270 1271),
   .run (List.range' 1385 3) [],
   .op 1388 (.shfl (lane p 6) 1252 1275 1276),
   .run (List.range' 1389 3) [],
   .op 1392 (.shfl (lane p 6) 1257 1280 1281),
   .run (List.range' 1393 3) [],
   .op 1396 (.shfl (lane p 6) 1262 1285 1286),
   .run (List.range' 1397 3) [],
   .op 1400 (.shfl (lane p 6) 1267 1290 1291),
   .run (List.range' 1401 3) [],
   .op 1404 (.shfl (lane p 6) 1268 1295 1296),
   .run (List.range' 1405 8) [],
   .op 1413 (.st 4 (cell (inv n (p/64)) (p%64) (8*(p%64/8))) [1301, 1302, 1303, 1304])]
/-- The three rounds that join them. -/
def joined (p n : Nat) : List Code :=
  [.op 1414 (.bar .inverse),
   .run (List.range' 1415 8) [],
   .op 1423 (.ldm false (cell (inv n 0) (16*(p/32) + 8 + p%8) (16*(p/32) + 8)) [1313]),
   .run (List.range' 1424 3) [],
   .op 1427 (.ldm true (cell (inv n 0) (16*(p/32) + 8 + p%8) (16*(p/32))) [1317]),
   .run (List.range' 1428 1) [],
   .op 1429 (.dot 8 [1319, 1320, 1321, 1322] [1313, 1313, 1317] [1318, 1318, 1318, 1318]),
   .run (List.range' 1430 11) [],
   .op 1441 (.ldm true (cell (inv n 0) (16*(p/32) + p%8) (16*(p/32))) [1336]),
   .run (List.range' 1442 1) [],
   .op 1443 (.dot 8 [1339, 1340, 1341, 1342] [1337, 1338, 1336] [1318, 1318, 1318, 1318]),
   .run (List.range' 1444 1) [],
   .op 1445 (.barWarp),
   .op 1446 (.stm false (cell (inv n 0) (16*(p/32) + 8 + p%8) (16*(p/32))) [1343]),
   .run (List.range' 1447 7) [],
   .op 1454 (.ldm false (cell (inv n 1) (16*(p/32) + 8 + p%8) (16*(p/32) + 8)) [1351]),
   .run (List.range' 1455 3) [],
   .op 1458 (.ldm true (cell (inv n 1) (16*(p/32) + 8 + p%8) (16*(p/32))) [1355]),
   .op 1459 (.dot 8 [1356, 1357, 1358, 1359] [1351, 1351, 1355] [1318, 1318, 1318, 1318]),
   .run (List.range' 1460 10) [],
   .op 1470 (.ldm true (cell (inv n 1) (16*(p/32) + p%8) (16*(p/32))) [1372]),
   .run (List.range' 1471 1) [],
   .op 1472 (.dot 8 [1375, 1376, 1377, 1378] [1373, 1374, 1372] [1318, 1318, 1318, 1318]),
   .run (List.range' 1473 1) [],
   .op 1474 (.barWarp),
   .op 1475 (.stm false (cell (inv n 1) (16*(p/32) + 8 + p%8) (16*(p/32))) [1379]),
   .op 1476 (.bar .inverse),
   .run (List.range' 1477 8) [],
   .op 1485 (.ldm false (cell (inv n (p/64)) (32*(p/32%2) + 16 + p%16) (32*(p/32%2) + 16 + 8*(p/16%2))) [1388, 1389, 1390, 1391]),
   .run (List.range' 1486 3) [],
   .op 1489 (.ldm true (cell (inv n (p/64)) (32*(p/32%2) + 16 + p%16) (32*(p/32%2) + 8*(p/16%2))) [1395, 1396, 1397, 1398]),
   .op 1490 (.dot 16 [1399, 1400, 1401, 1402] [1388, 1389, 1390, 1391, 1395, 1396] [1318, 1318, 1318, 1318]),
   .op 1491 (.dot 16 [1403, 1404, 1405, 1406] [1388, 1389, 1390, 1391, 1397, 1398] [1318, 1318, 1318, 1318]),
   .run (List.range' 1492 1) [],
   .op 1493 (.ldm true (cell (inv n (p/64)) (32*(p/32%2) + p%16) (32*(p/32%2) + 8*(p/16%2))) [1408, 1409, 1410, 1411]),
   .run (List.range' 1494 12) [],
   .op 1506 (.dot 16 [1426, 1427, 1428, 1429] [1424, 1425, 1422, 1423, 1408, 1409] [1318, 1318, 1318, 1318]),
   .op 1507 (.dot 16 [1430, 1431, 1432, 1433] [1424, 1425, 1422, 1423, 1410, 1411] [1318, 1318, 1318, 1318]),
   .run (List.range' 1508 6) [],
   .op 1514 (.barWarp),
   .run (List.range' 1515 2) [],
   .op 1517 (.stm false (cell (inv n (p/64)) (32*(p/32%2) + 16 + p%16) (32*(p/32%2) + 8*(p/16%2))) [1440, 1441, 1442, 1443]),
   .op 1518 (.bar .inverse),
   .run (List.range' 1519 7) [],
   .op 1526 (.ldm false (cell (inv n (p/64)) (32 + 16*(p/32%2) + p%16) (32 + 8*(p/16%2))) [1451, 1452, 1453, 1454]),
   .run (List.range' 1527 5) [],
   .op 1532 (.ldm false (cell (inv n (p/64)) (32 + 16*(p/32%2) + p%16) (48 + 8*(p/16%2))) [1460, 1461, 1462, 1463]),
   .run (List.range' 1533 3) [],
   .op 1536 (.ldm true (cell (inv n (p/64)) (32 + p%16) (8*(p/16%2))) [1467, 1468, 1469, 1470]),
   .run (List.range' 1537 4) [],
   .op 1541 (.ldm true (cell (inv n (p/64)) (32 + p%16) (16 + 8*(p/16%2))) [1475, 1476, 1477, 1478]),
   .op 1542 (.ldm true (cell (inv n (p/64)) (48 + p%16) (8*(p/16%2))) [1479, 1480, 1481, 1482]),
   .op 1543 (.ldm true (cell (inv n (p/64)) (48 + p%16) (16 + 8*(p/16%2))) [1483, 1484, 1485, 1486]),
   .op 1544 (.dot 16 [1487, 1488, 1489, 1490] [1451, 1452, 1453, 1454, 1467, 1468] [1318, 1318, 1318, 1318]),
   .op 1545 (.dot 16 [1491, 1492, 1493, 1494] [1451, 1452, 1453, 1454, 1469, 1470] [1318, 1318, 1318, 1318]),
   .op 1546 (.dot 16 [1495, 1496, 1497, 1498] [1451, 1452, 1453, 1454, 1475, 1476] [1318, 1318, 1318, 1318]),
   .op 1547 (.dot 16 [1499, 1500, 1501, 1502] [1451, 1452, 1453, 1454, 1477, 1478] [1318, 1318, 1318, 1318]),
   .op 1548 (.dot 16 [1503, 1504, 1505, 1506] [1460, 1461, 1462, 1463, 1479, 1480] [1487, 1488, 1489, 1490]),
   .op 1549 (.dot 16 [1507, 1508, 1509, 1510] [1460, 1461, 1462, 1463, 1481, 1482] [1491, 1492, 1493, 1494]),
   .op 1550 (.dot 16 [1511, 1512, 1513, 1514] [1460, 1461, 1462, 1463, 1483, 1484] [1495, 1496, 1497, 1498]),
   .op 1551 (.dot 16 [1515, 1516, 1517, 1518] [1460, 1461, 1462, 1463, 1485, 1486] [1499, 1500, 1501, 1502]),
   .run (List.range' 1552 17) [],
   .op 1569 (.ldm true (cell (inv n (p/64)) (p%16) (8*(p/16%2))) [1536, 1537, 1538, 1539]),
   .run (List.range' 1570 1) [],
   .op 1571 (.ldm true (cell (inv n (p/64)) (p%16) (16 + 8*(p/16%2))) [1541, 1542, 1543, 1544]),
   .op 1572 (.ldm true (cell (inv n (p/64)) (16 + p%16) (8*(p/16%2))) [1545, 1546, 1547, 1548]),
   .op 1573 (.ldm true (cell (inv n (p/64)) (16 + p%16) (16 + 8*(p/16%2))) [1549, 1550, 1551, 1552]),
   .run (List.range' 1574 4) [],
   .op 1578 (.dot 16 [1559, 1560, 1561, 1562] [1557, 1558, 1555, 1556, 1536, 1537] [1318, 1318, 1318, 1318]),
   .op 1579 (.dot 16 [1563, 1564, 1565, 1566] [1557, 1558, 1555, 1556, 1538, 1539] [1318, 1318, 1318, 1318]),
   .op 1580 (.dot 16 [1567, 1568, 1569, 1570] [1557, 1558, 1555, 1556, 1541, 1542] [1318, 1318, 1318, 1318]),
   .op 1581 (.dot 16 [1571, 1572, 1573, 1574] [1557, 1558, 1555, 1556, 1543, 1544] [1318, 1318, 1318, 1318]),
   .run (List.range' 1582 4) [],
   .op 1586 (.dot 16 [1581, 1582, 1583, 1584] [1579, 1580, 1577, 1578, 1545, 1546] [1559, 1560, 1561, 1562]),
   .op 1587 (.dot 16 [1585, 1586, 1587, 1588] [1579, 1580, 1577, 1578, 1547, 1548] [1563, 1564, 1565, 1566]),
   .op 1588 (.dot 16 [1589, 1590, 1591, 1592] [1579, 1580, 1577, 1578, 1549, 1550] [1567, 1568, 1569, 1570]),
   .op 1589 (.dot 16 [1593, 1594, 1595, 1596] [1579, 1580, 1577, 1578, 1551, 1552] [1571, 1572, 1573, 1574]),
   .run (List.range' 1590 8) [],
   .op 1598 (.bar .inverse),
   .run (List.range' 1599 5) [],
   .op 1604 (.stm false (cell (inv n (p/64)) (32 + 16*(p/32%2) + p%16) (8*(p/16%2))) [1607, 1608, 1609, 1610]),
   .run (List.range' 1605 5) [],
   .op 1610 (.stm false (cell (inv n (p/64)) (32 + 16*(p/32%2) + p%16) (16 + 8*(p/16%2))) [1614, 1615, 1616, 1617])]
/-- The inverses times the weights, and their hand-over. -/
def kept (p i n : Nat) : List Code :=
  [.op 1611 (.bar .inverse),
   .run (List.range' 1612 3) [],
   .op 1615 (.ld 8 (beta n (col p)) [1622, 1623]),
   .op 1616 (.ld 8 (beta n (col p + 4)) [1624, 1625]),
   .op 1617 (.ld 8 (beta n (col p + 8)) [1626, 1627]),
   .op 1618 (.ld 8 (beta n (col p + 12)) [1628, 1629]),
   .op 1619 (.ld 8 (beta n (col p + 32)) [1630, 1631]),
   .op 1620 (.ld 8 (beta n (col p + 36)) [1632, 1633]),
   .op 1621 (.ld 8 (beta n (col p + 40)) [1634, 1635]),
   .op 1622 (.ld 8 (beta n (col p + 44)) [1636, 1637]),
   .run (List.range' 1623 1) [],
   .op 1624 (.ld 4 (cell (inv n 0) (row p) (col p)) [1639, 1640, 1641, 1642]),
   .run (List.range' 1625 1) [],
   .op 1626 (.ld 4 (cell (inv n 0) (row p) (col p + 8)) [1644, 1645, 1646, 1647]),
   .run (List.range' 1627 1) [],
   .op 1628 (.ld 4 (cell (inv n 0) (row p) (col p + 32)) [1649, 1650, 1651, 1652]),
   .run (List.range' 1629 1) [],
   .op 1630 (.ld 4 (cell (inv n 0) (row p) (col p + 40)) [1654, 1655, 1656, 1657]),
   .run (List.range' 1631 113) [],
   .op 1744 (.st 4 (cell (inv n 0) (row p) (col p)) [1801, 1798, 1795, 1792]),
   .run (List.range' 1745 1) [],
   .op 1746 (.st 4 (cell (inv n 0) (row p) (col p + 8)) [1789, 1786, 1783, 1780]),
   .run (List.range' 1747 1) [],
   .op 1748 (.st 4 (cell (inv n 0) (row p) (col p + 32)) [1777, 1774, 1771, 1768]),
   .run (List.range' 1749 1) [],
   .op 1750 (.st 4 (cell (inv n 0) (row p) (col p + 40)) [1765, 1762, 1759, 1756]),
   .op 1751 (.fence (.proxy (.sp .shared))),
   .op 1752 (tell .inverse false i n 0 p 1806),
   .op 1753 (tell .beta true i n 0 p 1807),
   .run (List.range' 1754 3) [],
   .op 1757 (.ld 8 (beta (n+1) (col p)) [1811, 1812]),
   .op 1758 (.ld 8 (beta (n+1) (col p + 4)) [1813, 1814]),
   .op 1759 (.ld 8 (beta (n+1) (col p + 8)) [1815, 1816]),
   .op 1760 (.ld 8 (beta (n+1) (col p + 12)) [1817, 1818]),
   .op 1761 (.ld 8 (beta (n+1) (col p + 32)) [1819, 1820]),
   .op 1762 (.ld 8 (beta (n+1) (col p + 36)) [1821, 1822]),
   .op 1763 (.ld 8 (beta (n+1) (col p + 40)) [1823, 1824]),
   .op 1764 (.ld 8 (beta (n+1) (col p + 44)) [1825, 1826]),
   .run (List.range' 1765 1) [],
   .op 1766 (.ld 4 (cell (inv n 1) (row p) (col p)) [1828, 1829, 1830, 1831]),
   .run (List.range' 1767 1) [],
   .op 1768 (.ld 4 (cell (inv n 1) (row p) (col p + 8)) [1833, 1834, 1835, 1836]),
   .run (List.range' 1769 1) [],
   .op 1770 (.ld 4 (cell (inv n 1) (row p) (col p + 32)) [1838, 1839, 1840, 1841]),
   .run (List.range' 1771 1) [],
   .op 1772 (.ld 4 (cell (inv n 1) (row p) (col p + 40)) [1843, 1844, 1845, 1846]),
   .run (List.range' 1773 113) [],
   .op 1886 (.st 4 (cell (inv n 1) (row p) (col p)) [1990, 1987, 1984, 1981]),
   .run (List.range' 1887 1) [],
   .op 1888 (.st 4 (cell (inv n 1) (row p) (col p + 8)) [1978, 1975, 1972, 1969]),
   .run (List.range' 1889 1) [],
   .op 1890 (.st 4 (cell (inv n 1) (row p) (col p + 32)) [1966, 1963, 1960, 1957]),
   .run (List.range' 1891 1) [],
   .op 1892 (.st 4 (cell (inv n 1) (row p) (col p + 40)) [1954, 1951, 1948, 1945]),
   .op 1893 (.fence (.proxy (.sp .shared))),
   .op 1894 (tell .inverse false i (n+1) 0 p 1995),
   .op 1895 (tell .beta true i (n+1) 0 p 1996)]
/-- The products of queries and keys, scaled. -/
def weighed (p i n : Nat) : List Code :=
  [.op 1896 (hold .weights true i n 0 1997),
   .op 1897 (.fence (.proxy (.sp .shared))),
   .op 1898 (hold .kk false i n 1 1998),
   .op 1899 (.fence .tcAfter),
   .op 1900 (.tcLd .s16x32bx2 16 0 256 [1999, 2000, 2001, 2002, 2003, 2004, 2005, 2006, 2007, 2008, 2009, 2010, 2011, 2012, 2013, 2014]),
   .run (List.range' 1901 40) [],
   .op 1941 (.st 4 (cell (wei 0) (row p) (col p)) [2062, 2059, 2056, 2053]),
   .op 1942 (.st 4 (cell (wei 0) (row p) (col p + 8)) [2050, 2047, 2044, 2041]),
   .op 1943 (.tcLd .s16x32bx2 16 0 288 [2063, 2064, 2065, 2066, 2067, 2068, 2069, 2070, 2071, 2072, 2073, 2074, 2075, 2076, 2077, 2078]),
   .run (List.range' 1944 40) [],
   .op 1984 (.st 4 (cell (wei 0) (row p) (col p + 32)) [2126, 2123, 2120, 2117]),
   .op 1985 (.st 4 (cell (wei 0) (row p) (col p + 40)) [2114, 2111, 2108, 2105]),
   .op 1986 (.fence (.proxy (.sp .shared))),
   .op 1987 (.tcWait false),
   .op 1988 (.fence .tcBefore),
   .op 1989 (tell .kk true i n 1 p 2127),
   .op 1990 (tell .weights false i n 0 p 2128),
   .op 1991 (hold .weights true i (n+1) 0 2129),
   .run (List.range' 1992 1) [1992],
   .op 1993 (.fence (.proxy (.sp .shared))),
   .op 1994 (hold .kk false i (n+1) 1 2130),
   .op 1995 (.fence .tcAfter),
   .op 1996 (.tcLd .s16x32bx2 16 0 320 [2131, 2132, 2133, 2134, 2135, 2136, 2137, 2138, 2139, 2140, 2141, 2142, 2143, 2144, 2145, 2146]),
   .run (List.range' 1997 40) [],
   .op 2037 (.st 4 (cell (wei 1) (row p) (col p)) [2194, 2191, 2188, 2185]),
   .op 2038 (.st 4 (cell (wei 1) (row p) (col p + 8)) [2182, 2179, 2176, 2173]),
   .op 2039 (.tcLd .s16x32bx2 16 0 352 [2195, 2196, 2197, 2198, 2199, 2200, 2201, 2202, 2203, 2204, 2205, 2206, 2207, 2208, 2209, 2210]),
   .run (List.range' 2040 40) [],
   .op 2080 (.st 4 (cell (wei 1) (row p) (col p + 32)) [2258, 2255, 2252, 2249]),
   .op 2081 (.st 4 (cell (wei 1) (row p) (col p + 40)) [2246, 2243, 2240, 2237]),
   .op 2082 (.fence (.proxy (.sp .shared))),
   .op 2083 (.tcWait false),
   .op 2084 (.fence .tcBefore),
   .op 2085 (tell .kk true i (n+1) 1 p 2259),
   .op 2086 (tell .weights false i (n+1) 0 p 2260)]

/-- The lane's fixed numbers. The two exclusive ors with bit 4 and bit 6 of a column are sums. -/
def fixed (p : Nat) : Regs :=
  [(95, 1024), (222, 1456), (234, 1472), (319, 2097152*(p/32) + 256),
   (321, col p), (324, row p), (332, 1024 + 2*(64*row p + col p)), (334, p%8),
   (335, 64*(p%8)), (349, 1024 + cell 0 (row p) (col p)), (384, 1480), (390, 1368),
   (391, 1384), (400, 1024 + 2080*(p/32)), (407, 1024 + 4160*(p/32%2)), (408, 128*(p%16) + 16*(p/16%2)),
   (416, 2097152*(p/32) + 320), (417, 2097152*(p/32) + 288), (418, 2097152*(p/32) + 352), (421, 1024 + cell 148480 (row p) (col p)),
   (425, 1024 + cell 148480 (row p) (col p + 8)), (429, 1024 + cell 148480 (row p) (col p + 32)), (433, 1024 + cell 148480 (row p) (col p + 40)), (434, if p%2 = 0 then 16 else 4294967280),
   (435, 1024 + cell 0 (row p) (col p + 8)), (436, if p/4%2 = 0 then 64 else 4294967232), (437, 1024 + cell 0 (row p) (col p + 32)), (438, 1024 + cell 0 (row p) (col p + 40)),
   (439, 1464), (442, 1024 + cell 148480 (p%16) (16 + 8*(p/16%2))), (445, 1024 + cell 148480 (p%16) (8*(p/16%2))), (448, 1024 + cell 148480 (32*(p/32%2) + p%16) (32*(p/32%2) + 8*(p/16%2))),
   (451, 1024 + cell 148480 (16*(p/32) + p%8) (16*(p/32))), (454, 1024 + cell 148480 (p%64) (8*(p%64/8))), (455, 64*(p/64%2)), (456, 2048*(p/32%2))] ++
  (List.range 14).map (fun j => (350 + j, col p + 2 + j)) ++ (List.range 16).map fun j => (364 + j, col p + 32 + j)

/-- The next stages: of the gates `g` and the weights `b`; of the inverses `s`, `n` being the pair's; of the products `w`. -/
def fives (g b : Nat) : Regs := [(293,g%5), (294,g/5%2), (460,b%5), (459,b/5%2)]
def threes (n s : Nat) : Regs := [(387,s%3), (386,1-s/3%2), (478,n%3)]
def twos (w : Nat) : Regs := [(388,1-w/2%2)]

/-- The numbers that cross the three cuts of a pair: from the first piece, by fifths; from the second, by thirds. -/
def ones (p : Nat) : Regs := [(775,1-p/64%2), (776,1)]
def byFive (n : Nat) : Regs :=
  [(780,1024+8*(n%5)), (788,64*(n%5)), (794,1024+8*((n+1)%5)), (800,64*((n+1)%5))] ++ fives (n+2) (n+2)
def byThree (n : Nat) : Regs :=
  [(806,1024+8*(n%3)), (814,1360), (914,8192*(n%3)), (981,1024+8*((n+1)%3)), (1086,8192*((n+1)%3))] ++ threes n (n+2)

/-- The registers that a pair leaves alone, whatever they hold. -/
def others : List Nat := [5,6,66,82,83,86,93,101,103,104,105,298,299,300,306,307,314,415,457,458,475,477]
/-- The registers that cross them. -/
def data1 : List Nat := [508,509,792,804] ++ (List.range 62).map (515+4*·) ++ List.range' 762 13
def data2 : List Nat := [866,924,1038,1096].flatMap fun r => (List.range 8).map (r+3*·)

def part1 (p i n : Nat) := gates p i n ++ powers p n ++ betas p i n
def part2 (p i n : Nat) := scaled p i n ++ diagonal p n ++ joined p n
def pair (p i n : Nat) : List Code := part1 p i n ++ part2 p i n ++ kept p i n ++ weighed p i n

noncomputable def check1 (p i n : Nat) := piece (p/32) (p%32) 558 1015 (fives n n ++ fixed p) (byFive n ++ ones p ++ fixed p)
  (bits1 (keys (twos n ++ threes n n)) (bits1 others 0)) (bits1 (data1 ++ keys (twos n ++ threes n n)) (bits1 others 0)) (bits1 (others ++ keys (twos n ++ threes n n)) 0) (part1 p i n)
noncomputable def check2 (p i n : Nat) := piece (p/32) (p%32) 1015 1611 (threes n n ++ ones p ++ fixed p) (byThree n ++ [(776,1)] ++ fixed p)
  (bits1 (data1 ++ keys (twos n ++ byFive n)) (bits1 others 0)) (bits1 (data2 ++ keys (twos n ++ byFive n)) (bits1 others 0)) (bits1 (others ++ keys (twos n ++ byFive n)) 0) (part2 p i n)
noncomputable def check3 (p i n : Nat) := piece (p/32) (p%32) 1611 1896 (byThree n ++ byFive n ++ [(776,1)] ++ fixed p)
  ([(814,1360)] ++ fives (n+2) (n+2) ++ threes n (n+2) ++ [(776,1)] ++ fixed p)
  (bits1 (data2 ++ keys (twos n)) (bits1 others 0)) (bits1 (data2 ++ keys (twos n)) (bits1 others 0)) (bits1 (others ++ keys (twos n)) 0) (kept p i n)
noncomputable def check4 (p i n : Nat) := piece (p/32) (p%32) 1896 2087 ([(814,1360)] ++ twos n ++ [(776,1)] ++ fixed p) (twos (n+2) ++ fixed p)
  (bits1 (data2 ++ keys (fives (n+2) (n+2) ++ threes n (n+2))) (bits1 others 0)) (bits1 (keys (fives (n+2) (n+2) ++ threes n (n+2))) (bits1 others 0))
  (bits1 (others ++ keys (fives (n+2) (n+2) ++ threes n (n+2))) 0) (weighed p i n)
end Inverse
end Lachesis.GatedDelta
