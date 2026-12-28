import Kernels.MoeGemm.Walk

/-! # A round of a warp that stores

Written by `scripts/walk3.py`. -/

namespace Lachesis.MoeGemm
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {n : Nat} {F : List Entry}

theorem w3_4e (h : Setup k d) {m : Nat} {i G it μ ρ X Y W : Nat} {e : Prop} [Decidable e] (hE : e) (he : (if W = ln t then 1 else 0) = 1) (hW : W = Elected k t.1 (wp t)) (hw : t.2.val / 32 = 4) (hi : i = t.1.val + 148 * it) (hb : i < 2 ^ 30) (hG : Here k i G) (hT : TileAt k i G μ ρ X Y) (hm : m = 5 + 12 * (8 * it + 4))
    (cont : Go k d t n 1580 (m + 12) 4 ((1336, 0) :: (5, (k.arg 1)) :: (14, 4) :: (17, 0) :: (1014, t.1) :: (1015, 0) :: (1029, 4398049132544) :: (1035, (adr t.1 (rowAt 4 (ln t)))) :: (1037, (adr t.1 ((rowAt 4 (ln t)) + 1024))) :: (1039, (adr t.1 ((rowAt 4 (ln t)) + 4096))) :: (1041, (adr t.1 ((rowAt 4 (ln t)) + 5120))) :: (1043, (pre k G)) :: (1045, it) :: (1050, G) :: (1117, (adr t.1 (8 * (it % 2)))) :: (1123, (128 * (it % 2))) :: (1125, Y) :: (1126, X) :: cnts k) F) :
    Go k d t (n + 47) 1533 m 4 ((5, (k.arg 1)) :: (14, 4) :: (17, 0) :: (1014, t.1) :: (1015, 0) :: (1029, 4398049132544) :: (1035, (adr t.1 (rowAt 4 (ln t)))) :: (1037, (adr t.1 ((rowAt 4 (ln t)) + 1024))) :: (1039, (adr t.1 ((rowAt 4 (ln t)) + 4096))) :: (1041, (adr t.1 ((rowAt 4 (ln t)) + 5120))) :: (1043, (pre k G)) :: (1045, it) :: (1050, G) :: (1117, (adr t.1 (8 * (it % 2)))) :: (1123, (128 * (it % 2))) :: (1125, Y) :: (1126, X) :: (1294, 0) :: cnts k) (step3 k t.1 4 e (8 * it + 4) ++ F) := by
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  have hG1 := hG.lt; have hG2 := hT.low; have hG3 := hT.yb; have hG4 := roomM h; have hG5 := hT.eY; have hG6 := h.host.room; have hG9 := hT.eX; have hB9 : G * k.arg 1 = G * M k := rfl; have hB4 := hT.q
  have hr0 : rowAt 4 (ln t) + 16 ≤ 4096 := (rowAt_lt hl).1
  have hx : tileX k (t.1 + 148 * it) = X := by rw [← hi]; exact hT.x
  have hy : tileY k (t.1 + 148 * it) = Y := by rw [← hi]; exact hT.y
  have e0 : (8 * it + 4) % 8 = 4 := by omega
  have e1 : (8 * it + 4) / 8 = it := by omega
  have e2 : ((4 : Nat) = 7) = False := eq_false (by decide)
  have e3 : ((4 : Nat) = 0) = False := eq_false (by decide)
  simp only [step3, only, hE, hx, hy, e0, e1, e2, e3, List.cons_append, List.nil_append, List.append_nil, List.append_assoc, ↓reduceIte]
  refine Go.past (pc := 1533) (h.text t) rfl rfl rfl rfl ?_
  refine Go.waitRead (pc := 1534) h rfl rfl (by first | rfl | omega) ?_
  refine Go.fence (pc := 1535) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 1536) (ns := [0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1537) (ns := [8]) (w := 8) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1538) (ns := [128]) (w := 128) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.bar (pc := 1539) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.alu (pc := 1540) (ns := [(128 * (it % 2)), 64]) (w := (128 * (it % 2) + 64)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1541) (row := (32 * 0)) (col := (128 * (it % 2) + 64)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1299 v1300 v1301 v1302 => ?_
  refine Go.alu (pc := 1542) (ns := [(128 * (it % 2)), 1048640]) (w := (128 * (it % 2) + 1048640)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1543) (row := (32 * 0 + 16)) (col := (128 * (it % 2) + 64)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1304 v1305 v1306 v1307 => ?_
  refine Go.tcwait (pc := 1544) h rfl rfl (by first | rfl | omega) rfl ?_
  refine Go.any (pc := 1545) (ns := [v1300, v1299]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1308 _ => ?_
  refine Go.any (pc := 1546) (ns := [v1302, v1301]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1309 _ => ?_
  refine Go.any (pc := 1547) (ns := [v1305, v1304]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1310 _ => ?_
  refine Go.any (pc := 1548) (ns := [v1307, v1306]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1311 _ => ?_
  refine Go.stmat (pc := 1549) (f := fun q => 0 + rowAt 4 q) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) (by omega)) rfl rfl rfl rfl (stmat_ok (by omega) (by omega)) (funext fun q => by omega) ?_
  refine Go.alu (pc := 1550) (ns := [(128 * (it % 2)), 72]) (w := (128 * (it % 2) + 72)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1551) (row := (32 * 0)) (col := (128 * (it % 2) + 72)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1313 v1314 v1315 v1316 => ?_
  refine Go.alu (pc := 1552) (ns := [(128 * (it % 2)), 1048648]) (w := (128 * (it % 2) + 1048648)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1553) (row := (32 * 0 + 16)) (col := (128 * (it % 2) + 72)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1318 v1319 v1320 v1321 => ?_
  refine Go.tcwait (pc := 1554) h rfl rfl (by first | rfl | omega) rfl ?_
  refine Go.any (pc := 1555) (ns := [v1314, v1313]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1322 _ => ?_
  refine Go.any (pc := 1556) (ns := [v1316, v1315]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1323 _ => ?_
  refine Go.sel (b' := ((1323, v1323) :: (1322, v1322) :: (1321, v1321) :: (1320, v1320) :: (1319, v1319) :: (1318, v1318) :: (1297, 128) :: (1296, 8) :: (1295, 0) :: (5, (k.arg 1)) :: (14, 4) :: (17, 0) :: (1014, t.1) :: (1015, 0) :: (1029, 4398049132544) :: (1035, (adr t.1 (rowAt 4 (ln t)))) :: (1037, (adr t.1 ((rowAt 4 (ln t)) + 1024))) :: (1039, (adr t.1 ((rowAt 4 (ln t)) + 4096))) :: (1041, (adr t.1 ((rowAt 4 (ln t)) + 5120))) :: (1043, (pre k G)) :: (1045, it) :: (1050, G) :: (1117, (adr t.1 (8 * (it % 2)))) :: (1123, (128 * (it % 2))) :: (1125, Y) :: (1126, X) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.any (pc := 1557) (ns := [v1319, v1318]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1324 _ => ?_
  refine Go.any (pc := 1558) (ns := [v1321, v1320]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1325 _ => ?_
  refine Go.stmat (pc := 1559) (f := fun q => 1024 + rowAt 4 q) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) (by omega)) rfl rfl rfl rfl (stmat_ok (by omega) (by omega)) (funext fun q => by omega) ?_
  refine Go.fence (pc := 1560) h rfl rfl (by first | rfl | omega) ?_
  refine Go.bar (pc := 1561) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.past (pc := 1562) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1563) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1564) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1565) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 1566) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 1567) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1568) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1569) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1570) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1571) (ns := [Y, 64]) (w := (Y + 64)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1572) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.store (pc := 1573) (o := 0) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (Within.cast (within_out h hG hT (j := 4) (c := 0) (by decide) (by decide)) (by omega) (by omega)) (by omega) (by omega) (by omega) (by unfold smBytes; omega) (by decide) ?_
  refine Go.alu (pc := 1574) (ns := [X, 64]) (w := (X + 64)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1575) (ns := [(adr t.1 0), 2048]) (w := (adr t.1 2048)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.store (pc := 1576) (o := 2048) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (Within.cast (within_out h hG hT (j := 4) (c := 1) (by decide) (by decide)) (by omega) (by omega)) (by omega) (by omega) (by omega) (by unfold smBytes; omega) (by decide) ?_
  refine Go.commitG (pc := 1577) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 1578) (ns := [0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wbar (pc := 1579) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := ((1336, 0) :: (5, (k.arg 1)) :: (14, 4) :: (17, 0) :: (1014, t.1) :: (1015, 0) :: (1029, 4398049132544) :: (1035, (adr t.1 (rowAt 4 (ln t)))) :: (1037, (adr t.1 ((rowAt 4 (ln t)) + 1024))) :: (1039, (adr t.1 ((rowAt 4 (ln t)) + 4096))) :: (1041, (adr t.1 ((rowAt 4 (ln t)) + 5120))) :: (1043, (pre k G)) :: (1045, it) :: (1050, G) :: (1117, (adr t.1 (8 * (it % 2)))) :: (1123, (128 * (it % 2))) :: (1125, Y) :: (1126, X) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

theorem w3_5e (h : Setup k d) {m : Nat} {i G it μ ρ X Y W : Nat} {e : Prop} [Decidable e] (hE : e) (he : (if W = ln t then 1 else 0) = 1) (hW : W = Elected k t.1 (wp t)) (hw : t.2.val / 32 = 4) (hi : i = t.1.val + 148 * it) (hb : i < 2 ^ 30) (hG : Here k i G) (hT : TileAt k i G μ ρ X Y) (hm : m = 5 + 12 * (8 * it + 5))
    (cont : Go k d t n 1628 (m + 12) 4 ((1379, 0) :: (5, (k.arg 1)) :: (14, 4) :: (17, 0) :: (1014, t.1) :: (1015, 0) :: (1029, 4398049132544) :: (1035, (adr t.1 (rowAt 4 (ln t)))) :: (1037, (adr t.1 ((rowAt 4 (ln t)) + 1024))) :: (1039, (adr t.1 ((rowAt 4 (ln t)) + 4096))) :: (1041, (adr t.1 ((rowAt 4 (ln t)) + 5120))) :: (1043, (pre k G)) :: (1045, it) :: (1050, G) :: (1117, (adr t.1 (8 * (it % 2)))) :: (1123, (128 * (it % 2))) :: (1125, Y) :: (1126, X) :: cnts k) F) :
    Go k d t (n + 48) 1580 m 4 ((5, (k.arg 1)) :: (14, 4) :: (17, 0) :: (1014, t.1) :: (1015, 0) :: (1029, 4398049132544) :: (1035, (adr t.1 (rowAt 4 (ln t)))) :: (1037, (adr t.1 ((rowAt 4 (ln t)) + 1024))) :: (1039, (adr t.1 ((rowAt 4 (ln t)) + 4096))) :: (1041, (adr t.1 ((rowAt 4 (ln t)) + 5120))) :: (1043, (pre k G)) :: (1045, it) :: (1050, G) :: (1117, (adr t.1 (8 * (it % 2)))) :: (1123, (128 * (it % 2))) :: (1125, Y) :: (1126, X) :: (1336, 0) :: cnts k) (step3 k t.1 4 e (8 * it + 5) ++ F) := by
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  have hG1 := hG.lt; have hG2 := hT.low; have hG3 := hT.yb; have hG4 := roomM h; have hG5 := hT.eY; have hG6 := h.host.room; have hG9 := hT.eX; have hB9 : G * k.arg 1 = G * M k := rfl; have hB4 := hT.q
  have hr0 : rowAt 4 (ln t) + 16 ≤ 4096 := (rowAt_lt hl).1
  have hx : tileX k (t.1 + 148 * it) = X := by rw [← hi]; exact hT.x
  have hy : tileY k (t.1 + 148 * it) = Y := by rw [← hi]; exact hT.y
  have e0 : (8 * it + 5) % 8 = 5 := by omega
  have e1 : (8 * it + 5) / 8 = it := by omega
  have e2 : ((5 : Nat) = 7) = False := eq_false (by decide)
  have e3 : ((5 : Nat) = 0) = False := eq_false (by decide)
  simp only [step3, only, hE, hx, hy, e0, e1, e2, e3, List.cons_append, List.nil_append, List.append_nil, List.append_assoc, ↓reduceIte]
  refine Go.past (pc := 1580) (h.text t) rfl rfl rfl rfl ?_
  refine Go.waitRead (pc := 1581) h rfl rfl (by first | rfl | omega) ?_
  refine Go.fence (pc := 1582) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 1583) (ns := [0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1584) (ns := [8]) (w := 8) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1585) (ns := [128]) (w := 128) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.bar (pc := 1586) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.alu (pc := 1587) (ns := [(128 * (it % 2)), 80]) (w := (128 * (it % 2) + 80)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1588) (row := (32 * 0)) (col := (128 * (it % 2) + 80)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1341 v1342 v1343 v1344 => ?_
  refine Go.alu (pc := 1589) (ns := [(128 * (it % 2)), 1048656]) (w := (128 * (it % 2) + 1048656)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1590) (row := (32 * 0 + 16)) (col := (128 * (it % 2) + 80)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1346 v1347 v1348 v1349 => ?_
  refine Go.tcwait (pc := 1591) h rfl rfl (by first | rfl | omega) rfl ?_
  refine Go.any (pc := 1592) (ns := [v1342, v1341]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1350 _ => ?_
  refine Go.any (pc := 1593) (ns := [v1344, v1343]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1351 _ => ?_
  refine Go.any (pc := 1594) (ns := [v1347, v1346]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1352 _ => ?_
  refine Go.any (pc := 1595) (ns := [v1349, v1348]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1353 _ => ?_
  refine Go.stmat (pc := 1596) (f := fun q => 4096 + rowAt 4 q) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) (by omega)) rfl rfl rfl rfl (stmat_ok (by omega) (by omega)) (funext fun q => by omega) ?_
  refine Go.alu (pc := 1597) (ns := [(128 * (it % 2)), 88]) (w := (128 * (it % 2) + 88)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1598) (row := (32 * 0)) (col := (128 * (it % 2) + 88)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1355 v1356 v1357 v1358 => ?_
  refine Go.alu (pc := 1599) (ns := [(128 * (it % 2)), 1048664]) (w := (128 * (it % 2) + 1048664)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1600) (row := (32 * 0 + 16)) (col := (128 * (it % 2) + 88)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1360 v1361 v1362 v1363 => ?_
  refine Go.tcwait (pc := 1601) h rfl rfl (by first | rfl | omega) rfl ?_
  refine Go.any (pc := 1602) (ns := [v1356, v1355]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1364 _ => ?_
  refine Go.any (pc := 1603) (ns := [v1358, v1357]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1365 _ => ?_
  refine Go.sel (b' := ((1365, v1365) :: (1364, v1364) :: (1363, v1363) :: (1362, v1362) :: (1361, v1361) :: (1360, v1360) :: (1339, 128) :: (1338, 8) :: (1337, 0) :: (5, (k.arg 1)) :: (14, 4) :: (17, 0) :: (1014, t.1) :: (1015, 0) :: (1029, 4398049132544) :: (1035, (adr t.1 (rowAt 4 (ln t)))) :: (1037, (adr t.1 ((rowAt 4 (ln t)) + 1024))) :: (1039, (adr t.1 ((rowAt 4 (ln t)) + 4096))) :: (1041, (adr t.1 ((rowAt 4 (ln t)) + 5120))) :: (1043, (pre k G)) :: (1045, it) :: (1050, G) :: (1117, (adr t.1 (8 * (it % 2)))) :: (1123, (128 * (it % 2))) :: (1125, Y) :: (1126, X) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.any (pc := 1604) (ns := [v1361, v1360]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1366 _ => ?_
  refine Go.any (pc := 1605) (ns := [v1363, v1362]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1367 _ => ?_
  refine Go.stmat (pc := 1606) (f := fun q => 5120 + rowAt 4 q) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) (by omega)) rfl rfl rfl rfl (stmat_ok (by omega) (by omega)) (funext fun q => by omega) ?_
  refine Go.fence (pc := 1607) h rfl rfl (by first | rfl | omega) ?_
  refine Go.bar (pc := 1608) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.past (pc := 1609) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1610) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1611) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1612) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 1613) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 1614) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1615) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1616) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1617) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1618) (ns := [Y, 80]) (w := (Y + 80)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1619) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 1620) (ns := [(adr t.1 0), 4096]) (w := (adr t.1 4096)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.store (pc := 1621) (o := 4096) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (Within.cast (within_out h hG hT (j := 5) (c := 0) (by decide) (by decide)) (by omega) (by omega)) (by omega) (by omega) (by omega) (by unfold smBytes; omega) (by decide) ?_
  refine Go.alu (pc := 1622) (ns := [X, 64]) (w := (X + 64)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1623) (ns := [(adr t.1 0), 6144]) (w := (adr t.1 6144)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.store (pc := 1624) (o := 6144) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (Within.cast (within_out h hG hT (j := 5) (c := 1) (by decide) (by decide)) (by omega) (by omega)) (by omega) (by omega) (by omega) (by unfold smBytes; omega) (by decide) ?_
  refine Go.commitG (pc := 1625) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 1626) (ns := [0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wbar (pc := 1627) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := ((1379, 0) :: (5, (k.arg 1)) :: (14, 4) :: (17, 0) :: (1014, t.1) :: (1015, 0) :: (1029, 4398049132544) :: (1035, (adr t.1 (rowAt 4 (ln t)))) :: (1037, (adr t.1 ((rowAt 4 (ln t)) + 1024))) :: (1039, (adr t.1 ((rowAt 4 (ln t)) + 4096))) :: (1041, (adr t.1 ((rowAt 4 (ln t)) + 5120))) :: (1043, (pre k G)) :: (1045, it) :: (1050, G) :: (1117, (adr t.1 (8 * (it % 2)))) :: (1123, (128 * (it % 2))) :: (1125, Y) :: (1126, X) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

theorem w3_6e (h : Setup k d) {m : Nat} {i G it μ ρ X Y W : Nat} {e : Prop} [Decidable e] (hE : e) (he : (if W = ln t then 1 else 0) = 1) (hW : W = Elected k t.1 (wp t)) (hw : t.2.val / 32 = 4) (hi : i = t.1.val + 148 * it) (hb : i < 2 ^ 30) (hG : Here k i G) (hT : TileAt k i G μ ρ X Y) (hm : m = 5 + 12 * (8 * it + 6))
    (cont : Go k d t n 1675 (m + 12) 4 ((1421, 0) :: (5, (k.arg 1)) :: (14, 4) :: (17, 0) :: (1014, t.1) :: (1015, 0) :: (1029, 4398049132544) :: (1035, (adr t.1 (rowAt 4 (ln t)))) :: (1037, (adr t.1 ((rowAt 4 (ln t)) + 1024))) :: (1039, (adr t.1 ((rowAt 4 (ln t)) + 4096))) :: (1041, (adr t.1 ((rowAt 4 (ln t)) + 5120))) :: (1043, (pre k G)) :: (1045, it) :: (1050, G) :: (1117, (adr t.1 (8 * (it % 2)))) :: (1123, (128 * (it % 2))) :: (1125, Y) :: (1126, X) :: cnts k) F) :
    Go k d t (n + 47) 1628 m 4 ((5, (k.arg 1)) :: (14, 4) :: (17, 0) :: (1014, t.1) :: (1015, 0) :: (1029, 4398049132544) :: (1035, (adr t.1 (rowAt 4 (ln t)))) :: (1037, (adr t.1 ((rowAt 4 (ln t)) + 1024))) :: (1039, (adr t.1 ((rowAt 4 (ln t)) + 4096))) :: (1041, (adr t.1 ((rowAt 4 (ln t)) + 5120))) :: (1043, (pre k G)) :: (1045, it) :: (1050, G) :: (1117, (adr t.1 (8 * (it % 2)))) :: (1123, (128 * (it % 2))) :: (1125, Y) :: (1126, X) :: (1379, 0) :: cnts k) (step3 k t.1 4 e (8 * it + 6) ++ F) := by
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  have hG1 := hG.lt; have hG2 := hT.low; have hG3 := hT.yb; have hG4 := roomM h; have hG5 := hT.eY; have hG6 := h.host.room; have hG9 := hT.eX; have hB9 : G * k.arg 1 = G * M k := rfl; have hB4 := hT.q
  have hr0 : rowAt 4 (ln t) + 16 ≤ 4096 := (rowAt_lt hl).1
  have hx : tileX k (t.1 + 148 * it) = X := by rw [← hi]; exact hT.x
  have hy : tileY k (t.1 + 148 * it) = Y := by rw [← hi]; exact hT.y
  have e0 : (8 * it + 6) % 8 = 6 := by omega
  have e1 : (8 * it + 6) / 8 = it := by omega
  have e2 : ((6 : Nat) = 7) = False := eq_false (by decide)
  have e3 : ((6 : Nat) = 0) = False := eq_false (by decide)
  simp only [step3, only, hE, hx, hy, e0, e1, e2, e3, List.cons_append, List.nil_append, List.append_nil, List.append_assoc, ↓reduceIte]
  refine Go.past (pc := 1628) (h.text t) rfl rfl rfl rfl ?_
  refine Go.waitRead (pc := 1629) h rfl rfl (by first | rfl | omega) ?_
  refine Go.fence (pc := 1630) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 1631) (ns := [0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1632) (ns := [8]) (w := 8) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1633) (ns := [128]) (w := 128) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.bar (pc := 1634) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.alu (pc := 1635) (ns := [(128 * (it % 2)), 96]) (w := (128 * (it % 2) + 96)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1636) (row := (32 * 0)) (col := (128 * (it % 2) + 96)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1384 v1385 v1386 v1387 => ?_
  refine Go.alu (pc := 1637) (ns := [(128 * (it % 2)), 1048672]) (w := (128 * (it % 2) + 1048672)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1638) (row := (32 * 0 + 16)) (col := (128 * (it % 2) + 96)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1389 v1390 v1391 v1392 => ?_
  refine Go.tcwait (pc := 1639) h rfl rfl (by first | rfl | omega) rfl ?_
  refine Go.any (pc := 1640) (ns := [v1385, v1384]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1393 _ => ?_
  refine Go.any (pc := 1641) (ns := [v1387, v1386]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1394 _ => ?_
  refine Go.any (pc := 1642) (ns := [v1390, v1389]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1395 _ => ?_
  refine Go.any (pc := 1643) (ns := [v1392, v1391]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1396 _ => ?_
  refine Go.stmat (pc := 1644) (f := fun q => 0 + rowAt 4 q) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) (by omega)) rfl rfl rfl rfl (stmat_ok (by omega) (by omega)) (funext fun q => by omega) ?_
  refine Go.alu (pc := 1645) (ns := [(128 * (it % 2)), 104]) (w := (128 * (it % 2) + 104)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1646) (row := (32 * 0)) (col := (128 * (it % 2) + 104)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1398 v1399 v1400 v1401 => ?_
  refine Go.alu (pc := 1647) (ns := [(128 * (it % 2)), 1048680]) (w := (128 * (it % 2) + 1048680)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1648) (row := (32 * 0 + 16)) (col := (128 * (it % 2) + 104)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1403 v1404 v1405 v1406 => ?_
  refine Go.tcwait (pc := 1649) h rfl rfl (by first | rfl | omega) rfl ?_
  refine Go.any (pc := 1650) (ns := [v1399, v1398]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1407 _ => ?_
  refine Go.any (pc := 1651) (ns := [v1401, v1400]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1408 _ => ?_
  refine Go.sel (b' := ((1408, v1408) :: (1407, v1407) :: (1406, v1406) :: (1405, v1405) :: (1404, v1404) :: (1403, v1403) :: (1382, 128) :: (1381, 8) :: (1380, 0) :: (5, (k.arg 1)) :: (14, 4) :: (17, 0) :: (1014, t.1) :: (1015, 0) :: (1029, 4398049132544) :: (1035, (adr t.1 (rowAt 4 (ln t)))) :: (1037, (adr t.1 ((rowAt 4 (ln t)) + 1024))) :: (1039, (adr t.1 ((rowAt 4 (ln t)) + 4096))) :: (1041, (adr t.1 ((rowAt 4 (ln t)) + 5120))) :: (1043, (pre k G)) :: (1045, it) :: (1050, G) :: (1117, (adr t.1 (8 * (it % 2)))) :: (1123, (128 * (it % 2))) :: (1125, Y) :: (1126, X) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.any (pc := 1652) (ns := [v1404, v1403]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1409 _ => ?_
  refine Go.any (pc := 1653) (ns := [v1406, v1405]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1410 _ => ?_
  refine Go.stmat (pc := 1654) (f := fun q => 1024 + rowAt 4 q) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) (by omega)) rfl rfl rfl rfl (stmat_ok (by omega) (by omega)) (funext fun q => by omega) ?_
  refine Go.fence (pc := 1655) h rfl rfl (by first | rfl | omega) ?_
  refine Go.bar (pc := 1656) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.past (pc := 1657) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1658) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1659) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1660) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 1661) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 1662) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1663) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1664) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1665) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1666) (ns := [Y, 96]) (w := (Y + 96)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1667) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.store (pc := 1668) (o := 0) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (Within.cast (within_out h hG hT (j := 6) (c := 0) (by decide) (by decide)) (by omega) (by omega)) (by omega) (by omega) (by omega) (by unfold smBytes; omega) (by decide) ?_
  refine Go.alu (pc := 1669) (ns := [X, 64]) (w := (X + 64)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1670) (ns := [(adr t.1 0), 2048]) (w := (adr t.1 2048)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.store (pc := 1671) (o := 2048) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (Within.cast (within_out h hG hT (j := 6) (c := 1) (by decide) (by decide)) (by omega) (by omega)) (by omega) (by omega) (by omega) (by unfold smBytes; omega) (by decide) ?_
  refine Go.commitG (pc := 1672) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 1673) (ns := [0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wbar (pc := 1674) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := ((1421, 0) :: (5, (k.arg 1)) :: (14, 4) :: (17, 0) :: (1014, t.1) :: (1015, 0) :: (1029, 4398049132544) :: (1035, (adr t.1 (rowAt 4 (ln t)))) :: (1037, (adr t.1 ((rowAt 4 (ln t)) + 1024))) :: (1039, (adr t.1 ((rowAt 4 (ln t)) + 4096))) :: (1041, (adr t.1 ((rowAt 4 (ln t)) + 5120))) :: (1043, (pre k G)) :: (1045, it) :: (1050, G) :: (1117, (adr t.1 (8 * (it % 2)))) :: (1123, (128 * (it % 2))) :: (1125, Y) :: (1126, X) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

theorem w3_7e (h : Setup k d) {m : Nat} {i G it μ ρ X Y W : Nat} {e : Prop} [Decidable e] (hE : e) (he : (if W = ln t then 1 else 0) = 1) (hW : W = Elected k t.1 (wp t)) (hw : t.2.val / 32 = 4) (hi : i = t.1.val + 148 * it) (hb : i < 2 ^ 30) (hG : Here k i G) (hT : TileAt k i G μ ρ X Y) (hm : m = 5 + 12 * (8 * it + 7))
    (cont : Go k d t n 1727 (m + 12) 4 ((5, (k.arg 1)) :: (14, 4) :: (17, 0) :: (1014, t.1) :: (1015, 0) :: (1029, 4398049132544) :: (1035, (adr t.1 (rowAt 4 (ln t)))) :: (1037, (adr t.1 ((rowAt 4 (ln t)) + 1024))) :: (1039, (adr t.1 ((rowAt 4 (ln t)) + 4096))) :: (1041, (adr t.1 ((rowAt 4 (ln t)) + 5120))) :: (1043, (pre k G)) :: (1045, it) :: (1050, G) :: cnts k) F) :
    Go k d t (n + 52) 1675 m 4 ((5, (k.arg 1)) :: (14, 4) :: (17, 0) :: (1014, t.1) :: (1015, 0) :: (1029, 4398049132544) :: (1035, (adr t.1 (rowAt 4 (ln t)))) :: (1037, (adr t.1 ((rowAt 4 (ln t)) + 1024))) :: (1039, (adr t.1 ((rowAt 4 (ln t)) + 4096))) :: (1041, (adr t.1 ((rowAt 4 (ln t)) + 5120))) :: (1043, (pre k G)) :: (1045, it) :: (1050, G) :: (1117, (adr t.1 (8 * (it % 2)))) :: (1123, (128 * (it % 2))) :: (1125, Y) :: (1126, X) :: (1421, 0) :: cnts k) (step3 k t.1 4 e (8 * it + 7) ++ F) := by
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  have hG1 := hG.lt; have hG2 := hT.low; have hG3 := hT.yb; have hG4 := roomM h; have hG5 := hT.eY; have hG6 := h.host.room; have hG9 := hT.eX; have hB9 : G * k.arg 1 = G * M k := rfl; have hB4 := hT.q
  have hr0 : rowAt 4 (ln t) + 16 ≤ 4096 := (rowAt_lt hl).1
  have hx : tileX k (t.1 + 148 * it) = X := by rw [← hi]; exact hT.x
  have hy : tileY k (t.1 + 148 * it) = Y := by rw [← hi]; exact hT.y
  have e0 : (8 * it + 7) % 8 = 7 := by omega
  have e1 : (8 * it + 7) / 8 = it := by omega
  have e2 : ((7 : Nat) = 7) = True := eq_true rfl
  have e3 : ((7 : Nat) = 0) = False := eq_false (by decide)
  simp only [step3, only, hE, hx, hy, e0, e1, e2, e3, List.cons_append, List.nil_append, List.append_nil, List.append_assoc, ↓reduceIte]
  refine Go.past (pc := 1675) (h.text t) rfl rfl rfl rfl ?_
  refine Go.waitRead (pc := 1676) h rfl rfl (by first | rfl | omega) ?_
  refine Go.fence (pc := 1677) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 1678) (ns := [(adr t.1 (8 * (it % 2))), 213200]) (w := (adr t.1 (8 * (it % 2) + 213200))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 1679) (ns := [0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1680) (ns := [8]) (w := 8) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1681) (ns := [128]) (w := 128) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.bar (pc := 1682) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.alu (pc := 1683) (ns := [(128 * (it % 2)), 112]) (w := (128 * (it % 2) + 112)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1684) (row := (32 * 0)) (col := (128 * (it % 2) + 112)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1427 v1428 v1429 v1430 => ?_
  refine Go.alu (pc := 1685) (ns := [(128 * (it % 2)), 1048688]) (w := (128 * (it % 2) + 1048688)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1686) (row := (32 * 0 + 16)) (col := (128 * (it % 2) + 112)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1432 v1433 v1434 v1435 => ?_
  refine Go.tcwait (pc := 1687) h rfl rfl (by first | rfl | omega) rfl ?_
  refine Go.any (pc := 1688) (ns := [v1428, v1427]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1436 _ => ?_
  refine Go.any (pc := 1689) (ns := [v1430, v1429]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1437 _ => ?_
  refine Go.any (pc := 1690) (ns := [v1433, v1432]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1438 _ => ?_
  refine Go.any (pc := 1691) (ns := [v1435, v1434]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1439 _ => ?_
  refine Go.stmat (pc := 1692) (f := fun q => 4096 + rowAt 4 q) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) (by omega)) rfl rfl rfl rfl (stmat_ok (by omega) (by omega)) (funext fun q => by omega) ?_
  refine Go.alu (pc := 1693) (ns := [(128 * (it % 2)), 120]) (w := (128 * (it % 2) + 120)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1694) (row := (32 * 0)) (col := (128 * (it % 2) + 120)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1441 v1442 v1443 v1444 => ?_
  refine Go.alu (pc := 1695) (ns := [(128 * (it % 2)), 1048696]) (w := (128 * (it % 2) + 1048696)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1696) (row := (32 * 0 + 16)) (col := (128 * (it % 2) + 120)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1446 v1447 v1448 v1449 => ?_
  refine Go.tcwait (pc := 1697) h rfl rfl (by first | rfl | omega) rfl ?_
  refine Go.fence (pc := 1698) h rfl rfl (by first | rfl | omega) ?_
  refine Go.sel (b' := ((1449, v1449) :: (1448, v1448) :: (1447, v1447) :: (1446, v1446) :: (1444, v1444) :: (1443, v1443) :: (1442, v1442) :: (1441, v1441) :: (1425, 128) :: (1424, 8) :: (1423, 0) :: (1422, (adr t.1 (8 * (it % 2) + 213200))) :: (5, (k.arg 1)) :: (14, 4) :: (17, 0) :: (1014, t.1) :: (1015, 0) :: (1029, 4398049132544) :: (1035, (adr t.1 (rowAt 4 (ln t)))) :: (1037, (adr t.1 ((rowAt 4 (ln t)) + 1024))) :: (1039, (adr t.1 ((rowAt 4 (ln t)) + 4096))) :: (1041, (adr t.1 ((rowAt 4 (ln t)) + 5120))) :: (1043, (pre k G)) :: (1045, it) :: (1050, G) :: (1125, Y) :: (1126, X) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 1699) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 1700) (v := (adr t.1 (8 * (it % 2) + 213200))) (v' := (adr (ld t.1) (8 * (it % 2) + 213200))) h rfl rfl rfl rfl (mapaLead h (by omega)) ?_
  refine Go.arrive (pc := 1701) (c := (ld t.1)) (o := (8 * (it % 2) + 213200)) (tx := 0) h rfl rfl (by first | rfl | omega) (.inr ⟨rfl, ld_ld _⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v1452 => ?_
  refine Go.any (pc := 1702) (ns := [v1442, v1441]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1453 _ => ?_
  refine Go.any (pc := 1703) (ns := [v1444, v1443]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1454 _ => ?_
  refine Go.any (pc := 1704) (ns := [v1447, v1446]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1455 _ => ?_
  refine Go.any (pc := 1705) (ns := [v1449, v1448]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1456 _ => ?_
  refine Go.stmat (pc := 1706) (f := fun q => 5120 + rowAt 4 q) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) (by omega)) rfl rfl rfl rfl (stmat_ok (by omega) (by omega)) (funext fun q => by omega) ?_
  refine Go.fence (pc := 1707) h rfl rfl (by first | rfl | omega) ?_
  refine Go.bar (pc := 1708) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.past (pc := 1709) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1710) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1711) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1712) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 1713) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 1714) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1715) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1716) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1717) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1718) (ns := [Y, 112]) (w := (Y + 112)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1719) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 1720) (ns := [(adr t.1 0), 4096]) (w := (adr t.1 4096)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.store (pc := 1721) (o := 4096) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (Within.cast (within_out h hG hT (j := 7) (c := 0) (by decide) (by decide)) (by omega) (by omega)) (by omega) (by omega) (by omega) (by unfold smBytes; omega) (by decide) ?_
  refine Go.alu (pc := 1722) (ns := [X, 64]) (w := (X + 64)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.sel (b' := ((1466, (X + 64)) :: (1464, (adr t.1 0)) :: (1463, (Y + 112)) :: (5, (k.arg 1)) :: (14, 4) :: (17, 0) :: (1014, t.1) :: (1015, 0) :: (1029, 4398049132544) :: (1035, (adr t.1 (rowAt 4 (ln t)))) :: (1037, (adr t.1 ((rowAt 4 (ln t)) + 1024))) :: (1039, (adr t.1 ((rowAt 4 (ln t)) + 4096))) :: (1041, (adr t.1 ((rowAt 4 (ln t)) + 5120))) :: (1043, (pre k G)) :: (1045, it) :: (1050, G) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 1723) (ns := [(adr t.1 0), 6144]) (w := (adr t.1 6144)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.store (pc := 1724) (o := 6144) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (Within.cast (within_out h hG hT (j := 7) (c := 1) (by decide) (by decide)) (by omega) (by omega)) (by omega) (by omega) (by omega) (by unfold smBytes; omega) (by decide) ?_
  refine Go.commitG (pc := 1725) h rfl rfl (by first | rfl | omega) ?_
  refine Go.wbar (pc := 1726) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := ((5, (k.arg 1)) :: (14, 4) :: (17, 0) :: (1014, t.1) :: (1015, 0) :: (1029, 4398049132544) :: (1035, (adr t.1 (rowAt 4 (ln t)))) :: (1037, (adr t.1 ((rowAt 4 (ln t)) + 1024))) :: (1039, (adr t.1 ((rowAt 4 (ln t)) + 4096))) :: (1041, (adr t.1 ((rowAt 4 (ln t)) + 5120))) :: (1043, (pre k G)) :: (1045, it) :: (1050, G) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

end
end Lachesis.MoeGemm
