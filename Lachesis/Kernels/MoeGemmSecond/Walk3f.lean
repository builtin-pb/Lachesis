import Kernels.MoeGemmSecond.Walk

/-! # A round of a warp that stores

Written by `scripts/walk3.py`. -/

namespace Lachesis.MoeGemmSecond
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {n : Nat} {F : List Entry}

theorem w3_4o (h : Setup k d) {m : Nat} {w : Nat} {i G it μ ρ ω X Y : Nat} {e : Prop} [Decidable e]  (hw : t.2.val / 32 = w) (hw5 : 4 < w ∧ w < 8) (hi : i = t.1.val + 148 * it) (hb : i < 2 ^ 30) (hG : Here k i G) (hT : TileAt k i G μ ρ ω X Y) (hm : m = 5 + 11 * (8 * it + 4))
    (cont : Go k d t n 1577 (m + 11) 4 ((1333, 1) :: (5, (k.arg 1)) :: (14, w) :: (17, (w - 4)) :: (1012, t.1) :: (1013, (2097152 * (w - 4))) :: (1027, 4398049132544) :: (1033, (adr t.1 (rowAt w (ln t)))) :: (1035, (adr t.1 ((rowAt w (ln t)) + 1024))) :: (1037, (adr t.1 ((rowAt w (ln t)) + 4096))) :: (1039, (adr t.1 ((rowAt w (ln t)) + 5120))) :: (1041, (pre k G)) :: (1043, it) :: (1048, G) :: (1114, (adr t.1 (8 * (it % 2)))) :: (1120, (128 * (it % 2) + 2097152 * (w - 4))) :: (1122, Y) :: (1123, X) :: cnts k) F) :
    Go k d t (n + 30) 1530 m 4 ((5, (k.arg 1)) :: (14, w) :: (17, (w - 4)) :: (1012, t.1) :: (1013, (2097152 * (w - 4))) :: (1027, 4398049132544) :: (1033, (adr t.1 (rowAt w (ln t)))) :: (1035, (adr t.1 ((rowAt w (ln t)) + 1024))) :: (1037, (adr t.1 ((rowAt w (ln t)) + 4096))) :: (1039, (adr t.1 ((rowAt w (ln t)) + 5120))) :: (1041, (pre k G)) :: (1043, it) :: (1048, G) :: (1114, (adr t.1 (8 * (it % 2)))) :: (1120, (128 * (it % 2) + 2097152 * (w - 4))) :: (1122, Y) :: (1123, X) :: (1291, 1) :: cnts k) (step3 k t.1 w e (8 * it + 4) ++ F) := by
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  have hG1 := hG.lt; have hG2 := hT.low; have hG3 := hT.yb; have hG4 := roomM h; have hG5 := hT.eY; have hG6 := h.host.room; have hG9 := hT.eX; have hB9 : G * k.arg 1 = G * M k := rfl; have hB4 := hT.q
  have hr0 : rowAt w (ln t) + 16 ≤ 4096 := (rowAt_lt hl).1
  have hx : tileX k (t.1 + 148 * it) = X := by rw [← hi]; exact hT.x
  have hy : tileY k (t.1 + 148 * it) = Y := by rw [← hi]; exact hT.y
  have e0 : (8 * it + 4) % 8 = 4 := by omega
  have e1 : (8 * it + 4) / 8 = it := by omega
  have e2 : ((4 : Nat) = 7) = False := eq_false (by decide)
  have e3 : ((4 : Nat) = 0) = False := eq_false (by decide)
  have e4 : (w = 4) = False := eq_false (by omega)
  simp only [step3, only, hx, hy, e0, e1, e2, e3, e4, List.cons_append, List.nil_append, List.append_nil, List.append_assoc, ↓reduceIte]
  refine Go.taken (pc := 1530) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1533) (ns := [(w - 4), 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.alu (pc := 1534) (ns := [8]) (w := 8) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1535) (ns := [128]) (w := 128) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.bar (pc := 1536) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.alu (pc := 1537) (ns := [(128 * (it % 2) + 2097152 * (w - 4)), 64]) (w := (128 * (it % 2) + 2097152 * (w - 4) + 64)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1538) (row := (32 * (w - 4))) (col := (128 * (it % 2) + 64)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1296 v1297 v1298 v1299 => ?_
  refine Go.alu (pc := 1539) (ns := [(128 * (it % 2) + 2097152 * (w - 4)), 1048640]) (w := (128 * (it % 2) + 2097152 * (w - 4) + 1048640)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1540) (row := (32 * (w - 4) + 16)) (col := (128 * (it % 2) + 64)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1301 v1302 v1303 v1304 => ?_
  refine Go.tcwait (pc := 1541) h rfl rfl (by first | rfl | omega) rfl ?_
  refine Go.any (pc := 1542) (ns := [v1297, v1296]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1305 _ => ?_
  refine Go.any (pc := 1543) (ns := [v1299, v1298]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1306 _ => ?_
  refine Go.any (pc := 1544) (ns := [v1302, v1301]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1307 _ => ?_
  refine Go.any (pc := 1545) (ns := [v1304, v1303]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1308 _ => ?_
  refine Go.stmat (pc := 1546) (f := fun q => 0 + rowAt w q) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) (by omega)) rfl rfl rfl rfl (stmat_ok (by omega) (by omega)) (funext fun q => by omega) ?_
  refine Go.alu (pc := 1547) (ns := [(128 * (it % 2) + 2097152 * (w - 4)), 72]) (w := (128 * (it % 2) + 2097152 * (w - 4) + 72)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1548) (row := (32 * (w - 4))) (col := (128 * (it % 2) + 72)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1310 v1311 v1312 v1313 => ?_
  refine Go.alu (pc := 1549) (ns := [(128 * (it % 2) + 2097152 * (w - 4)), 1048648]) (w := (128 * (it % 2) + 2097152 * (w - 4) + 1048648)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1550) (row := (32 * (w - 4) + 16)) (col := (128 * (it % 2) + 72)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1315 v1316 v1317 v1318 => ?_
  refine Go.tcwait (pc := 1551) h rfl rfl (by first | rfl | omega) rfl ?_
  refine Go.any (pc := 1552) (ns := [v1311, v1310]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1319 _ => ?_
  refine Go.any (pc := 1553) (ns := [v1313, v1312]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1320 _ => ?_
  refine Go.any (pc := 1554) (ns := [v1316, v1315]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1321 _ => ?_
  refine Go.any (pc := 1555) (ns := [v1318, v1317]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1322 _ => ?_
  refine Go.sel (b' := ((1322, v1322) :: (1321, v1321) :: (1320, v1320) :: (1319, v1319) :: (1294, 128) :: (1293, 8) :: (1292, 1) :: (5, (k.arg 1)) :: (14, w) :: (17, (w - 4)) :: (1012, t.1) :: (1013, (2097152 * (w - 4))) :: (1027, 4398049132544) :: (1033, (adr t.1 (rowAt w (ln t)))) :: (1035, (adr t.1 ((rowAt w (ln t)) + 1024))) :: (1037, (adr t.1 ((rowAt w (ln t)) + 4096))) :: (1039, (adr t.1 ((rowAt w (ln t)) + 5120))) :: (1041, (pre k G)) :: (1043, it) :: (1048, G) :: (1114, (adr t.1 (8 * (it % 2)))) :: (1120, (128 * (it % 2) + 2097152 * (w - 4))) :: (1122, Y) :: (1123, X) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.stmat (pc := 1556) (f := fun q => 1024 + rowAt w q) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) (by omega)) rfl rfl rfl rfl (stmat_ok (by omega) (by omega)) (funext fun q => by omega) ?_
  refine Go.fence (pc := 1557) h rfl rfl (by first | rfl | omega) ?_
  refine Go.bar (pc := 1558) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.taken (pc := 1559) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1575) (ns := [(w - 4), 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.wbar (pc := 1576) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := ((1333, 1) :: (5, (k.arg 1)) :: (14, w) :: (17, (w - 4)) :: (1012, t.1) :: (1013, (2097152 * (w - 4))) :: (1027, 4398049132544) :: (1033, (adr t.1 (rowAt w (ln t)))) :: (1035, (adr t.1 ((rowAt w (ln t)) + 1024))) :: (1037, (adr t.1 ((rowAt w (ln t)) + 4096))) :: (1039, (adr t.1 ((rowAt w (ln t)) + 5120))) :: (1041, (pre k G)) :: (1043, it) :: (1048, G) :: (1114, (adr t.1 (8 * (it % 2)))) :: (1120, (128 * (it % 2) + 2097152 * (w - 4))) :: (1122, Y) :: (1123, X) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

theorem w3_5o (h : Setup k d) {m : Nat} {w : Nat} {i G it μ ρ ω X Y : Nat} {e : Prop} [Decidable e]  (hw : t.2.val / 32 = w) (hw5 : 4 < w ∧ w < 8) (hi : i = t.1.val + 148 * it) (hb : i < 2 ^ 30) (hG : Here k i G) (hT : TileAt k i G μ ρ ω X Y) (hm : m = 5 + 11 * (8 * it + 5))
    (cont : Go k d t n 1625 (m + 11) 4 ((1376, 1) :: (5, (k.arg 1)) :: (14, w) :: (17, (w - 4)) :: (1012, t.1) :: (1013, (2097152 * (w - 4))) :: (1027, 4398049132544) :: (1033, (adr t.1 (rowAt w (ln t)))) :: (1035, (adr t.1 ((rowAt w (ln t)) + 1024))) :: (1037, (adr t.1 ((rowAt w (ln t)) + 4096))) :: (1039, (adr t.1 ((rowAt w (ln t)) + 5120))) :: (1041, (pre k G)) :: (1043, it) :: (1048, G) :: (1114, (adr t.1 (8 * (it % 2)))) :: (1120, (128 * (it % 2) + 2097152 * (w - 4))) :: (1122, Y) :: (1123, X) :: cnts k) F) :
    Go k d t (n + 30) 1577 m 4 ((5, (k.arg 1)) :: (14, w) :: (17, (w - 4)) :: (1012, t.1) :: (1013, (2097152 * (w - 4))) :: (1027, 4398049132544) :: (1033, (adr t.1 (rowAt w (ln t)))) :: (1035, (adr t.1 ((rowAt w (ln t)) + 1024))) :: (1037, (adr t.1 ((rowAt w (ln t)) + 4096))) :: (1039, (adr t.1 ((rowAt w (ln t)) + 5120))) :: (1041, (pre k G)) :: (1043, it) :: (1048, G) :: (1114, (adr t.1 (8 * (it % 2)))) :: (1120, (128 * (it % 2) + 2097152 * (w - 4))) :: (1122, Y) :: (1123, X) :: (1333, 1) :: cnts k) (step3 k t.1 w e (8 * it + 5) ++ F) := by
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  have hG1 := hG.lt; have hG2 := hT.low; have hG3 := hT.yb; have hG4 := roomM h; have hG5 := hT.eY; have hG6 := h.host.room; have hG9 := hT.eX; have hB9 : G * k.arg 1 = G * M k := rfl; have hB4 := hT.q
  have hr0 : rowAt w (ln t) + 16 ≤ 4096 := (rowAt_lt hl).1
  have hx : tileX k (t.1 + 148 * it) = X := by rw [← hi]; exact hT.x
  have hy : tileY k (t.1 + 148 * it) = Y := by rw [← hi]; exact hT.y
  have e0 : (8 * it + 5) % 8 = 5 := by omega
  have e1 : (8 * it + 5) / 8 = it := by omega
  have e2 : ((5 : Nat) = 7) = False := eq_false (by decide)
  have e3 : ((5 : Nat) = 0) = False := eq_false (by decide)
  have e4 : (w = 4) = False := eq_false (by omega)
  simp only [step3, only, hx, hy, e0, e1, e2, e3, e4, List.cons_append, List.nil_append, List.append_nil, List.append_assoc, ↓reduceIte]
  refine Go.taken (pc := 1577) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1580) (ns := [(w - 4), 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.alu (pc := 1581) (ns := [8]) (w := 8) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1582) (ns := [128]) (w := 128) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.bar (pc := 1583) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.alu (pc := 1584) (ns := [(128 * (it % 2) + 2097152 * (w - 4)), 80]) (w := (128 * (it % 2) + 2097152 * (w - 4) + 80)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1585) (row := (32 * (w - 4))) (col := (128 * (it % 2) + 80)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1338 v1339 v1340 v1341 => ?_
  refine Go.alu (pc := 1586) (ns := [(128 * (it % 2) + 2097152 * (w - 4)), 1048656]) (w := (128 * (it % 2) + 2097152 * (w - 4) + 1048656)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1587) (row := (32 * (w - 4) + 16)) (col := (128 * (it % 2) + 80)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1343 v1344 v1345 v1346 => ?_
  refine Go.tcwait (pc := 1588) h rfl rfl (by first | rfl | omega) rfl ?_
  refine Go.any (pc := 1589) (ns := [v1339, v1338]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1347 _ => ?_
  refine Go.any (pc := 1590) (ns := [v1341, v1340]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1348 _ => ?_
  refine Go.any (pc := 1591) (ns := [v1344, v1343]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1349 _ => ?_
  refine Go.any (pc := 1592) (ns := [v1346, v1345]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1350 _ => ?_
  refine Go.stmat (pc := 1593) (f := fun q => 4096 + rowAt w q) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) (by omega)) rfl rfl rfl rfl (stmat_ok (by omega) (by omega)) (funext fun q => by omega) ?_
  refine Go.alu (pc := 1594) (ns := [(128 * (it % 2) + 2097152 * (w - 4)), 88]) (w := (128 * (it % 2) + 2097152 * (w - 4) + 88)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1595) (row := (32 * (w - 4))) (col := (128 * (it % 2) + 88)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1352 v1353 v1354 v1355 => ?_
  refine Go.alu (pc := 1596) (ns := [(128 * (it % 2) + 2097152 * (w - 4)), 1048664]) (w := (128 * (it % 2) + 2097152 * (w - 4) + 1048664)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1597) (row := (32 * (w - 4) + 16)) (col := (128 * (it % 2) + 88)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1357 v1358 v1359 v1360 => ?_
  refine Go.tcwait (pc := 1598) h rfl rfl (by first | rfl | omega) rfl ?_
  refine Go.any (pc := 1599) (ns := [v1353, v1352]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1361 _ => ?_
  refine Go.any (pc := 1600) (ns := [v1355, v1354]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1362 _ => ?_
  refine Go.any (pc := 1601) (ns := [v1358, v1357]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1363 _ => ?_
  refine Go.any (pc := 1602) (ns := [v1360, v1359]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1364 _ => ?_
  refine Go.sel (b' := ((1364, v1364) :: (1363, v1363) :: (1362, v1362) :: (1361, v1361) :: (1336, 128) :: (1335, 8) :: (1334, 1) :: (5, (k.arg 1)) :: (14, w) :: (17, (w - 4)) :: (1012, t.1) :: (1013, (2097152 * (w - 4))) :: (1027, 4398049132544) :: (1033, (adr t.1 (rowAt w (ln t)))) :: (1035, (adr t.1 ((rowAt w (ln t)) + 1024))) :: (1037, (adr t.1 ((rowAt w (ln t)) + 4096))) :: (1039, (adr t.1 ((rowAt w (ln t)) + 5120))) :: (1041, (pre k G)) :: (1043, it) :: (1048, G) :: (1114, (adr t.1 (8 * (it % 2)))) :: (1120, (128 * (it % 2) + 2097152 * (w - 4))) :: (1122, Y) :: (1123, X) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.stmat (pc := 1603) (f := fun q => 5120 + rowAt w q) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) (by omega)) rfl rfl rfl rfl (stmat_ok (by omega) (by omega)) (funext fun q => by omega) ?_
  refine Go.fence (pc := 1604) h rfl rfl (by first | rfl | omega) ?_
  refine Go.bar (pc := 1605) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.taken (pc := 1606) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1623) (ns := [(w - 4), 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.wbar (pc := 1624) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := ((1376, 1) :: (5, (k.arg 1)) :: (14, w) :: (17, (w - 4)) :: (1012, t.1) :: (1013, (2097152 * (w - 4))) :: (1027, 4398049132544) :: (1033, (adr t.1 (rowAt w (ln t)))) :: (1035, (adr t.1 ((rowAt w (ln t)) + 1024))) :: (1037, (adr t.1 ((rowAt w (ln t)) + 4096))) :: (1039, (adr t.1 ((rowAt w (ln t)) + 5120))) :: (1041, (pre k G)) :: (1043, it) :: (1048, G) :: (1114, (adr t.1 (8 * (it % 2)))) :: (1120, (128 * (it % 2) + 2097152 * (w - 4))) :: (1122, Y) :: (1123, X) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

theorem w3_6o (h : Setup k d) {m : Nat} {w : Nat} {i G it μ ρ ω X Y : Nat} {e : Prop} [Decidable e]  (hw : t.2.val / 32 = w) (hw5 : 4 < w ∧ w < 8) (hi : i = t.1.val + 148 * it) (hb : i < 2 ^ 30) (hG : Here k i G) (hT : TileAt k i G μ ρ ω X Y) (hm : m = 5 + 11 * (8 * it + 6))
    (cont : Go k d t n 1672 (m + 11) 4 ((1418, 1) :: (5, (k.arg 1)) :: (14, w) :: (17, (w - 4)) :: (1012, t.1) :: (1013, (2097152 * (w - 4))) :: (1027, 4398049132544) :: (1033, (adr t.1 (rowAt w (ln t)))) :: (1035, (adr t.1 ((rowAt w (ln t)) + 1024))) :: (1037, (adr t.1 ((rowAt w (ln t)) + 4096))) :: (1039, (adr t.1 ((rowAt w (ln t)) + 5120))) :: (1041, (pre k G)) :: (1043, it) :: (1048, G) :: (1114, (adr t.1 (8 * (it % 2)))) :: (1120, (128 * (it % 2) + 2097152 * (w - 4))) :: (1122, Y) :: (1123, X) :: cnts k) F) :
    Go k d t (n + 30) 1625 m 4 ((5, (k.arg 1)) :: (14, w) :: (17, (w - 4)) :: (1012, t.1) :: (1013, (2097152 * (w - 4))) :: (1027, 4398049132544) :: (1033, (adr t.1 (rowAt w (ln t)))) :: (1035, (adr t.1 ((rowAt w (ln t)) + 1024))) :: (1037, (adr t.1 ((rowAt w (ln t)) + 4096))) :: (1039, (adr t.1 ((rowAt w (ln t)) + 5120))) :: (1041, (pre k G)) :: (1043, it) :: (1048, G) :: (1114, (adr t.1 (8 * (it % 2)))) :: (1120, (128 * (it % 2) + 2097152 * (w - 4))) :: (1122, Y) :: (1123, X) :: (1376, 1) :: cnts k) (step3 k t.1 w e (8 * it + 6) ++ F) := by
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  have hG1 := hG.lt; have hG2 := hT.low; have hG3 := hT.yb; have hG4 := roomM h; have hG5 := hT.eY; have hG6 := h.host.room; have hG9 := hT.eX; have hB9 : G * k.arg 1 = G * M k := rfl; have hB4 := hT.q
  have hr0 : rowAt w (ln t) + 16 ≤ 4096 := (rowAt_lt hl).1
  have hx : tileX k (t.1 + 148 * it) = X := by rw [← hi]; exact hT.x
  have hy : tileY k (t.1 + 148 * it) = Y := by rw [← hi]; exact hT.y
  have e0 : (8 * it + 6) % 8 = 6 := by omega
  have e1 : (8 * it + 6) / 8 = it := by omega
  have e2 : ((6 : Nat) = 7) = False := eq_false (by decide)
  have e3 : ((6 : Nat) = 0) = False := eq_false (by decide)
  have e4 : (w = 4) = False := eq_false (by omega)
  simp only [step3, only, hx, hy, e0, e1, e2, e3, e4, List.cons_append, List.nil_append, List.append_nil, List.append_assoc, ↓reduceIte]
  refine Go.taken (pc := 1625) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1628) (ns := [(w - 4), 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.alu (pc := 1629) (ns := [8]) (w := 8) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1630) (ns := [128]) (w := 128) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.bar (pc := 1631) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.alu (pc := 1632) (ns := [(128 * (it % 2) + 2097152 * (w - 4)), 96]) (w := (128 * (it % 2) + 2097152 * (w - 4) + 96)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1633) (row := (32 * (w - 4))) (col := (128 * (it % 2) + 96)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1381 v1382 v1383 v1384 => ?_
  refine Go.alu (pc := 1634) (ns := [(128 * (it % 2) + 2097152 * (w - 4)), 1048672]) (w := (128 * (it % 2) + 2097152 * (w - 4) + 1048672)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1635) (row := (32 * (w - 4) + 16)) (col := (128 * (it % 2) + 96)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1386 v1387 v1388 v1389 => ?_
  refine Go.tcwait (pc := 1636) h rfl rfl (by first | rfl | omega) rfl ?_
  refine Go.any (pc := 1637) (ns := [v1382, v1381]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1390 _ => ?_
  refine Go.any (pc := 1638) (ns := [v1384, v1383]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1391 _ => ?_
  refine Go.any (pc := 1639) (ns := [v1387, v1386]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1392 _ => ?_
  refine Go.any (pc := 1640) (ns := [v1389, v1388]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1393 _ => ?_
  refine Go.stmat (pc := 1641) (f := fun q => 0 + rowAt w q) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) (by omega)) rfl rfl rfl rfl (stmat_ok (by omega) (by omega)) (funext fun q => by omega) ?_
  refine Go.alu (pc := 1642) (ns := [(128 * (it % 2) + 2097152 * (w - 4)), 104]) (w := (128 * (it % 2) + 2097152 * (w - 4) + 104)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1643) (row := (32 * (w - 4))) (col := (128 * (it % 2) + 104)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1395 v1396 v1397 v1398 => ?_
  refine Go.alu (pc := 1644) (ns := [(128 * (it % 2) + 2097152 * (w - 4)), 1048680]) (w := (128 * (it % 2) + 2097152 * (w - 4) + 1048680)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1645) (row := (32 * (w - 4) + 16)) (col := (128 * (it % 2) + 104)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1400 v1401 v1402 v1403 => ?_
  refine Go.tcwait (pc := 1646) h rfl rfl (by first | rfl | omega) rfl ?_
  refine Go.any (pc := 1647) (ns := [v1396, v1395]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1404 _ => ?_
  refine Go.any (pc := 1648) (ns := [v1398, v1397]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1405 _ => ?_
  refine Go.any (pc := 1649) (ns := [v1401, v1400]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1406 _ => ?_
  refine Go.any (pc := 1650) (ns := [v1403, v1402]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1407 _ => ?_
  refine Go.sel (b' := ((1407, v1407) :: (1406, v1406) :: (1405, v1405) :: (1404, v1404) :: (1379, 128) :: (1378, 8) :: (1377, 1) :: (5, (k.arg 1)) :: (14, w) :: (17, (w - 4)) :: (1012, t.1) :: (1013, (2097152 * (w - 4))) :: (1027, 4398049132544) :: (1033, (adr t.1 (rowAt w (ln t)))) :: (1035, (adr t.1 ((rowAt w (ln t)) + 1024))) :: (1037, (adr t.1 ((rowAt w (ln t)) + 4096))) :: (1039, (adr t.1 ((rowAt w (ln t)) + 5120))) :: (1041, (pre k G)) :: (1043, it) :: (1048, G) :: (1114, (adr t.1 (8 * (it % 2)))) :: (1120, (128 * (it % 2) + 2097152 * (w - 4))) :: (1122, Y) :: (1123, X) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.stmat (pc := 1651) (f := fun q => 1024 + rowAt w q) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) (by omega)) rfl rfl rfl rfl (stmat_ok (by omega) (by omega)) (funext fun q => by omega) ?_
  refine Go.fence (pc := 1652) h rfl rfl (by first | rfl | omega) ?_
  refine Go.bar (pc := 1653) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.taken (pc := 1654) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1670) (ns := [(w - 4), 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.wbar (pc := 1671) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := ((1418, 1) :: (5, (k.arg 1)) :: (14, w) :: (17, (w - 4)) :: (1012, t.1) :: (1013, (2097152 * (w - 4))) :: (1027, 4398049132544) :: (1033, (adr t.1 (rowAt w (ln t)))) :: (1035, (adr t.1 ((rowAt w (ln t)) + 1024))) :: (1037, (adr t.1 ((rowAt w (ln t)) + 4096))) :: (1039, (adr t.1 ((rowAt w (ln t)) + 5120))) :: (1041, (pre k G)) :: (1043, it) :: (1048, G) :: (1114, (adr t.1 (8 * (it % 2)))) :: (1120, (128 * (it % 2) + 2097152 * (w - 4))) :: (1122, Y) :: (1123, X) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

theorem w3_7o (h : Setup k d) {m : Nat} {w : Nat} {i G it μ ρ ω X Y : Nat} {e : Prop} [Decidable e]  (hw : t.2.val / 32 = w) (hw5 : 4 < w ∧ w < 8) (hi : i = t.1.val + 148 * it) (hb : i < 2 ^ 30) (hG : Here k i G) (hT : TileAt k i G μ ρ ω X Y) (hm : m = 5 + 11 * (8 * it + 7))
    (cont : Go k d t n 1724 (m + 11) 4 ((5, (k.arg 1)) :: (14, w) :: (17, (w - 4)) :: (1012, t.1) :: (1013, (2097152 * (w - 4))) :: (1027, 4398049132544) :: (1033, (adr t.1 (rowAt w (ln t)))) :: (1035, (adr t.1 ((rowAt w (ln t)) + 1024))) :: (1037, (adr t.1 ((rowAt w (ln t)) + 4096))) :: (1039, (adr t.1 ((rowAt w (ln t)) + 5120))) :: (1041, (pre k G)) :: (1043, it) :: (1048, G) :: cnts k) F) :
    Go k d t (n + 34) 1672 m 4 ((5, (k.arg 1)) :: (14, w) :: (17, (w - 4)) :: (1012, t.1) :: (1013, (2097152 * (w - 4))) :: (1027, 4398049132544) :: (1033, (adr t.1 (rowAt w (ln t)))) :: (1035, (adr t.1 ((rowAt w (ln t)) + 1024))) :: (1037, (adr t.1 ((rowAt w (ln t)) + 4096))) :: (1039, (adr t.1 ((rowAt w (ln t)) + 5120))) :: (1041, (pre k G)) :: (1043, it) :: (1048, G) :: (1114, (adr t.1 (8 * (it % 2)))) :: (1120, (128 * (it % 2) + 2097152 * (w - 4))) :: (1122, Y) :: (1123, X) :: (1418, 1) :: cnts k) (step3 k t.1 w e (8 * it + 7) ++ F) := by
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  have hG1 := hG.lt; have hG2 := hT.low; have hG3 := hT.yb; have hG4 := roomM h; have hG5 := hT.eY; have hG6 := h.host.room; have hG9 := hT.eX; have hB9 : G * k.arg 1 = G * M k := rfl; have hB4 := hT.q
  have hr0 : rowAt w (ln t) + 16 ≤ 4096 := (rowAt_lt hl).1
  have hx : tileX k (t.1 + 148 * it) = X := by rw [← hi]; exact hT.x
  have hy : tileY k (t.1 + 148 * it) = Y := by rw [← hi]; exact hT.y
  have e0 : (8 * it + 7) % 8 = 7 := by omega
  have e1 : (8 * it + 7) / 8 = it := by omega
  have e2 : ((7 : Nat) = 7) = True := eq_true rfl
  have e3 : ((7 : Nat) = 0) = False := eq_false (by decide)
  have e4 : (w = 4) = False := eq_false (by omega)
  simp only [step3, only, hx, hy, e0, e1, e2, e3, e4, List.cons_append, List.nil_append, List.append_nil, List.append_assoc, ↓reduceIte]
  refine Go.taken (pc := 1672) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1675) (ns := [(adr t.1 (8 * (it % 2))), 213200]) (w := (adr t.1 (8 * (it % 2) + 213200))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 1676) (ns := [(w - 4), 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.alu (pc := 1677) (ns := [8]) (w := 8) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1678) (ns := [128]) (w := 128) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.bar (pc := 1679) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.alu (pc := 1680) (ns := [(128 * (it % 2) + 2097152 * (w - 4)), 112]) (w := (128 * (it % 2) + 2097152 * (w - 4) + 112)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1681) (row := (32 * (w - 4))) (col := (128 * (it % 2) + 112)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1424 v1425 v1426 v1427 => ?_
  refine Go.alu (pc := 1682) (ns := [(128 * (it % 2) + 2097152 * (w - 4)), 1048688]) (w := (128 * (it % 2) + 2097152 * (w - 4) + 1048688)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1683) (row := (32 * (w - 4) + 16)) (col := (128 * (it % 2) + 112)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1429 v1430 v1431 v1432 => ?_
  refine Go.tcwait (pc := 1684) h rfl rfl (by first | rfl | omega) rfl ?_
  refine Go.any (pc := 1685) (ns := [v1425, v1424]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1433 _ => ?_
  refine Go.any (pc := 1686) (ns := [v1427, v1426]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1434 _ => ?_
  refine Go.any (pc := 1687) (ns := [v1430, v1429]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1435 _ => ?_
  refine Go.any (pc := 1688) (ns := [v1432, v1431]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1436 _ => ?_
  refine Go.stmat (pc := 1689) (f := fun q => 4096 + rowAt w q) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) (by omega)) rfl rfl rfl rfl (stmat_ok (by omega) (by omega)) (funext fun q => by omega) ?_
  refine Go.alu (pc := 1690) (ns := [(128 * (it % 2) + 2097152 * (w - 4)), 120]) (w := (128 * (it % 2) + 2097152 * (w - 4) + 120)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1691) (row := (32 * (w - 4))) (col := (128 * (it % 2) + 120)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1438 v1439 v1440 v1441 => ?_
  refine Go.alu (pc := 1692) (ns := [(128 * (it % 2) + 2097152 * (w - 4)), 1048696]) (w := (128 * (it % 2) + 2097152 * (w - 4) + 1048696)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1693) (row := (32 * (w - 4) + 16)) (col := (128 * (it % 2) + 120)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1443 v1444 v1445 v1446 => ?_
  refine Go.tcwait (pc := 1694) h rfl rfl (by first | rfl | omega) rfl ?_
  refine Go.fence (pc := 1695) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 1696) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 1697) (v := (adr t.1 (8 * (it % 2) + 213200))) (v' := (adr (ld t.1) (8 * (it % 2) + 213200))) h rfl rfl rfl rfl (mapaLead h (by omega)) ?_
  refine Go.sel (b' := ((1448, (adr (ld t.1) (8 * (it % 2) + 213200))) :: (1446, v1446) :: (1445, v1445) :: (1444, v1444) :: (1443, v1443) :: (1441, v1441) :: (1440, v1440) :: (1439, v1439) :: (1438, v1438) :: (1422, 128) :: (1421, 8) :: (1420, 1) :: (5, (k.arg 1)) :: (14, w) :: (17, (w - 4)) :: (1012, t.1) :: (1013, (2097152 * (w - 4))) :: (1027, 4398049132544) :: (1033, (adr t.1 (rowAt w (ln t)))) :: (1035, (adr t.1 ((rowAt w (ln t)) + 1024))) :: (1037, (adr t.1 ((rowAt w (ln t)) + 4096))) :: (1039, (adr t.1 ((rowAt w (ln t)) + 5120))) :: (1041, (pre k G)) :: (1043, it) :: (1048, G) :: (1122, Y) :: (1123, X) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.arrive (pc := 1698) (c := (ld t.1)) (o := (8 * (it % 2) + 213200)) (tx := 0) h rfl rfl (by first | rfl | omega) (.inr ⟨rfl, ld_ld _⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v1449 => ?_
  refine Go.any (pc := 1699) (ns := [v1439, v1438]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1450 _ => ?_
  refine Go.any (pc := 1700) (ns := [v1441, v1440]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1451 _ => ?_
  refine Go.any (pc := 1701) (ns := [v1444, v1443]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1452 _ => ?_
  refine Go.any (pc := 1702) (ns := [v1446, v1445]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1453 _ => ?_
  refine Go.stmat (pc := 1703) (f := fun q => 5120 + rowAt w q) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) (by omega)) rfl rfl rfl rfl (stmat_ok (by omega) (by omega)) (funext fun q => by omega) ?_
  refine Go.fence (pc := 1704) h rfl rfl (by first | rfl | omega) ?_
  refine Go.bar (pc := 1705) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.taken (pc := 1706) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.wbar (pc := 1723) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := ((5, (k.arg 1)) :: (14, w) :: (17, (w - 4)) :: (1012, t.1) :: (1013, (2097152 * (w - 4))) :: (1027, 4398049132544) :: (1033, (adr t.1 (rowAt w (ln t)))) :: (1035, (adr t.1 ((rowAt w (ln t)) + 1024))) :: (1037, (adr t.1 ((rowAt w (ln t)) + 4096))) :: (1039, (adr t.1 ((rowAt w (ln t)) + 5120))) :: (1041, (pre k G)) :: (1043, it) :: (1048, G) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

end
end Lachesis.MoeGemmSecond
