import Kernels.MoeGemmSecond.Walk

/-! # A round of a warp that stores

Written by `scripts/walk3.py`. -/

namespace Lachesis.MoeGemmSecond
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {n : Nat} {F : List Entry}

theorem w3_4e (h : Setup k d) {m : Nat} {i G it μ ρ ω X Y W : Nat} {e : Prop} [Decidable e] (hE : e) (he : (if W = ln t then 1 else 0) = 1) (hW : W = Elected k t.1 (wp t)) (hw : t.2.val / 32 = 4) (hi : i = t.1.val + 148 * it) (hb : i < 2 ^ 30) (hG : Here k i G) (hT : TileAt k i G μ ρ ω X Y) (hm : m = 5 + 12 * (8 * it + 4))
    (cont : Go k d t n 1375 (m + 12) 4 [(1122, 0), (5, (k.arg 1)), (11, (k.arg 0)), (15, 4), (18, 0), (839, t.1), (840, 0), (854, 4398049132544), (860, (adr t.1 (rowAt 4 (ln t)))), (862, (adr t.1 ((rowAt 4 (ln t)) + 1024))), (864, (adr t.1 ((rowAt 4 (ln t)) + 4096))), (866, (adr t.1 ((rowAt 4 (ln t)) + 5120))), (869, (pre k G)), (870, it), (875, G), (903, (adr t.1 (8 * (it % 2)))), (909, (128 * (it % 2))), (911, Y), (912, X)] F) :
    Go k d t (n + 47) 1328 m 4 [(5, (k.arg 1)), (11, (k.arg 0)), (15, 4), (18, 0), (839, t.1), (840, 0), (854, 4398049132544), (860, (adr t.1 (rowAt 4 (ln t)))), (862, (adr t.1 ((rowAt 4 (ln t)) + 1024))), (864, (adr t.1 ((rowAt 4 (ln t)) + 4096))), (866, (adr t.1 ((rowAt 4 (ln t)) + 5120))), (869, (pre k G)), (870, it), (875, G), (903, (adr t.1 (8 * (it % 2)))), (909, (128 * (it % 2))), (911, Y), (912, X), (1080, 0)] (step3 k t.1 4 e (8 * it + 4) ++ F) := by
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
  refine Go.past (pc := 1328) (h.text t) rfl rfl rfl rfl ?_
  refine Go.waitRead (pc := 1329) h rfl rfl (by first | rfl | omega) ?_
  refine Go.fence (pc := 1330) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 1331) (ns := [0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1332) (ns := [8]) (w := 8) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1333) (ns := [128]) (w := 128) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.bar8 (pc := 1334) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.alu (pc := 1335) (ns := [(128 * (it % 2)), 64]) (w := (128 * (it % 2) + 64)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1336) (row := (32 * 0)) (col := (128 * (it % 2) + 64)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1085 v1086 v1087 v1088 => ?_
  refine Go.alu (pc := 1337) (ns := [(128 * (it % 2)), 1048640]) (w := (128 * (it % 2) + 1048640)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1338) (row := (32 * 0 + 16)) (col := (128 * (it % 2) + 64)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1090 v1091 v1092 v1093 => ?_
  refine Go.tcwait (pc := 1339) h rfl rfl (by first | rfl | omega) rfl ?_
  refine Go.any (pc := 1340) (ns := [v1086, v1085]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1094 _ => ?_
  refine Go.any (pc := 1341) (ns := [v1088, v1087]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1095 _ => ?_
  refine Go.any (pc := 1342) (ns := [v1091, v1090]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1096 _ => ?_
  refine Go.any (pc := 1343) (ns := [v1093, v1092]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1097 _ => ?_
  refine Go.stmat (pc := 1344) (f := fun q => 0 + rowAt 4 q) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) (by omega)) rfl rfl rfl rfl (stmat_ok (by omega) (by omega)) (funext fun q => by omega) ?_
  refine Go.alu (pc := 1345) (ns := [(128 * (it % 2)), 72]) (w := (128 * (it % 2) + 72)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1346) (row := (32 * 0)) (col := (128 * (it % 2) + 72)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1099 v1100 v1101 v1102 => ?_
  refine Go.alu (pc := 1347) (ns := [(128 * (it % 2)), 1048648]) (w := (128 * (it % 2) + 1048648)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1348) (row := (32 * 0 + 16)) (col := (128 * (it % 2) + 72)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1104 v1105 v1106 v1107 => ?_
  refine Go.tcwait (pc := 1349) h rfl rfl (by first | rfl | omega) rfl ?_
  refine Go.any (pc := 1350) (ns := [v1100, v1099]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1108 _ => ?_
  refine Go.any (pc := 1351) (ns := [v1102, v1101]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1109 _ => ?_
  refine Go.sel (b' := [(1109, v1109), (1108, v1108), (1107, v1107), (1106, v1106), (1105, v1105), (1104, v1104), (1083, 128), (1082, 8), (1081, 0), (5, (k.arg 1)), (11, (k.arg 0)), (15, 4), (18, 0), (839, t.1), (840, 0), (854, 4398049132544), (860, (adr t.1 (rowAt 4 (ln t)))), (862, (adr t.1 ((rowAt 4 (ln t)) + 1024))), (864, (adr t.1 ((rowAt 4 (ln t)) + 4096))), (866, (adr t.1 ((rowAt 4 (ln t)) + 5120))), (869, (pre k G)), (870, it), (875, G), (903, (adr t.1 (8 * (it % 2)))), (909, (128 * (it % 2))), (911, Y), (912, X)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.any (pc := 1352) (ns := [v1105, v1104]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1110 _ => ?_
  refine Go.any (pc := 1353) (ns := [v1107, v1106]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1111 _ => ?_
  refine Go.stmat (pc := 1354) (f := fun q => 1024 + rowAt 4 q) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) (by omega)) rfl rfl rfl rfl (stmat_ok (by omega) (by omega)) (funext fun q => by omega) ?_
  refine Go.fence (pc := 1355) h rfl rfl (by first | rfl | omega) ?_
  refine Go.bar8 (pc := 1356) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.past (pc := 1357) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1358) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1359) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1360) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 1361) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 1362) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1363) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1364) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1365) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1366) (ns := [Y, 64]) (w := (Y + 64)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1367) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.store (pc := 1368) (o := 0) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (Within.cast (within_out h hG hT (j := 4) (c := 0) (by decide) (by decide)) (by omega) (by omega)) (by omega) (by omega) (by omega) (by unfold smBytes; omega) (by decide) ?_
  refine Go.alu (pc := 1369) (ns := [X, 64]) (w := (X + 64)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1370) (ns := [(adr t.1 0), 2048]) (w := (adr t.1 2048)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.store (pc := 1371) (o := 2048) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (Within.cast (within_out h hG hT (j := 4) (c := 1) (by decide) (by decide)) (by omega) (by omega)) (by omega) (by omega) (by omega) (by unfold smBytes; omega) (by decide) ?_
  refine Go.commitG (pc := 1372) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 1373) (ns := [0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wbar (pc := 1374) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := [(1122, 0), (5, (k.arg 1)), (11, (k.arg 0)), (15, 4), (18, 0), (839, t.1), (840, 0), (854, 4398049132544), (860, (adr t.1 (rowAt 4 (ln t)))), (862, (adr t.1 ((rowAt 4 (ln t)) + 1024))), (864, (adr t.1 ((rowAt 4 (ln t)) + 4096))), (866, (adr t.1 ((rowAt 4 (ln t)) + 5120))), (869, (pre k G)), (870, it), (875, G), (903, (adr t.1 (8 * (it % 2)))), (909, (128 * (it % 2))), (911, Y), (912, X)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem w3_5e (h : Setup k d) {m : Nat} {i G it μ ρ ω X Y W : Nat} {e : Prop} [Decidable e] (hE : e) (he : (if W = ln t then 1 else 0) = 1) (hW : W = Elected k t.1 (wp t)) (hw : t.2.val / 32 = 4) (hi : i = t.1.val + 148 * it) (hb : i < 2 ^ 30) (hG : Here k i G) (hT : TileAt k i G μ ρ ω X Y) (hm : m = 5 + 12 * (8 * it + 5))
    (cont : Go k d t n 1423 (m + 12) 4 [(1165, 0), (5, (k.arg 1)), (11, (k.arg 0)), (15, 4), (18, 0), (839, t.1), (840, 0), (854, 4398049132544), (860, (adr t.1 (rowAt 4 (ln t)))), (862, (adr t.1 ((rowAt 4 (ln t)) + 1024))), (864, (adr t.1 ((rowAt 4 (ln t)) + 4096))), (866, (adr t.1 ((rowAt 4 (ln t)) + 5120))), (869, (pre k G)), (870, it), (875, G), (903, (adr t.1 (8 * (it % 2)))), (909, (128 * (it % 2))), (911, Y), (912, X)] F) :
    Go k d t (n + 48) 1375 m 4 [(5, (k.arg 1)), (11, (k.arg 0)), (15, 4), (18, 0), (839, t.1), (840, 0), (854, 4398049132544), (860, (adr t.1 (rowAt 4 (ln t)))), (862, (adr t.1 ((rowAt 4 (ln t)) + 1024))), (864, (adr t.1 ((rowAt 4 (ln t)) + 4096))), (866, (adr t.1 ((rowAt 4 (ln t)) + 5120))), (869, (pre k G)), (870, it), (875, G), (903, (adr t.1 (8 * (it % 2)))), (909, (128 * (it % 2))), (911, Y), (912, X), (1122, 0)] (step3 k t.1 4 e (8 * it + 5) ++ F) := by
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
  refine Go.past (pc := 1375) (h.text t) rfl rfl rfl rfl ?_
  refine Go.waitRead (pc := 1376) h rfl rfl (by first | rfl | omega) ?_
  refine Go.fence (pc := 1377) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 1378) (ns := [0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1379) (ns := [8]) (w := 8) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1380) (ns := [128]) (w := 128) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.bar8 (pc := 1381) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.alu (pc := 1382) (ns := [(128 * (it % 2)), 80]) (w := (128 * (it % 2) + 80)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1383) (row := (32 * 0)) (col := (128 * (it % 2) + 80)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1127 v1128 v1129 v1130 => ?_
  refine Go.alu (pc := 1384) (ns := [(128 * (it % 2)), 1048656]) (w := (128 * (it % 2) + 1048656)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1385) (row := (32 * 0 + 16)) (col := (128 * (it % 2) + 80)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1132 v1133 v1134 v1135 => ?_
  refine Go.tcwait (pc := 1386) h rfl rfl (by first | rfl | omega) rfl ?_
  refine Go.any (pc := 1387) (ns := [v1128, v1127]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1136 _ => ?_
  refine Go.any (pc := 1388) (ns := [v1130, v1129]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1137 _ => ?_
  refine Go.any (pc := 1389) (ns := [v1133, v1132]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1138 _ => ?_
  refine Go.any (pc := 1390) (ns := [v1135, v1134]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1139 _ => ?_
  refine Go.stmat (pc := 1391) (f := fun q => 4096 + rowAt 4 q) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) (by omega)) rfl rfl rfl rfl (stmat_ok (by omega) (by omega)) (funext fun q => by omega) ?_
  refine Go.alu (pc := 1392) (ns := [(128 * (it % 2)), 88]) (w := (128 * (it % 2) + 88)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1393) (row := (32 * 0)) (col := (128 * (it % 2) + 88)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1141 v1142 v1143 v1144 => ?_
  refine Go.alu (pc := 1394) (ns := [(128 * (it % 2)), 1048664]) (w := (128 * (it % 2) + 1048664)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1395) (row := (32 * 0 + 16)) (col := (128 * (it % 2) + 88)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1146 v1147 v1148 v1149 => ?_
  refine Go.tcwait (pc := 1396) h rfl rfl (by first | rfl | omega) rfl ?_
  refine Go.any (pc := 1397) (ns := [v1142, v1141]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1150 _ => ?_
  refine Go.any (pc := 1398) (ns := [v1144, v1143]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1151 _ => ?_
  refine Go.sel (b' := [(1151, v1151), (1150, v1150), (1149, v1149), (1148, v1148), (1147, v1147), (1146, v1146), (1125, 128), (1124, 8), (1123, 0), (5, (k.arg 1)), (11, (k.arg 0)), (15, 4), (18, 0), (839, t.1), (840, 0), (854, 4398049132544), (860, (adr t.1 (rowAt 4 (ln t)))), (862, (adr t.1 ((rowAt 4 (ln t)) + 1024))), (864, (adr t.1 ((rowAt 4 (ln t)) + 4096))), (866, (adr t.1 ((rowAt 4 (ln t)) + 5120))), (869, (pre k G)), (870, it), (875, G), (903, (adr t.1 (8 * (it % 2)))), (909, (128 * (it % 2))), (911, Y), (912, X)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.any (pc := 1399) (ns := [v1147, v1146]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1152 _ => ?_
  refine Go.any (pc := 1400) (ns := [v1149, v1148]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1153 _ => ?_
  refine Go.stmat (pc := 1401) (f := fun q => 5120 + rowAt 4 q) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) (by omega)) rfl rfl rfl rfl (stmat_ok (by omega) (by omega)) (funext fun q => by omega) ?_
  refine Go.fence (pc := 1402) h rfl rfl (by first | rfl | omega) ?_
  refine Go.bar8 (pc := 1403) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.past (pc := 1404) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1405) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1406) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1407) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 1408) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 1409) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1410) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1411) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1412) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1413) (ns := [Y, 80]) (w := (Y + 80)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1414) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 1415) (ns := [(adr t.1 0), 4096]) (w := (adr t.1 4096)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.store (pc := 1416) (o := 4096) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (Within.cast (within_out h hG hT (j := 5) (c := 0) (by decide) (by decide)) (by omega) (by omega)) (by omega) (by omega) (by omega) (by unfold smBytes; omega) (by decide) ?_
  refine Go.alu (pc := 1417) (ns := [X, 64]) (w := (X + 64)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1418) (ns := [(adr t.1 0), 6144]) (w := (adr t.1 6144)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.store (pc := 1419) (o := 6144) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (Within.cast (within_out h hG hT (j := 5) (c := 1) (by decide) (by decide)) (by omega) (by omega)) (by omega) (by omega) (by omega) (by unfold smBytes; omega) (by decide) ?_
  refine Go.commitG (pc := 1420) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 1421) (ns := [0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wbar (pc := 1422) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := [(1165, 0), (5, (k.arg 1)), (11, (k.arg 0)), (15, 4), (18, 0), (839, t.1), (840, 0), (854, 4398049132544), (860, (adr t.1 (rowAt 4 (ln t)))), (862, (adr t.1 ((rowAt 4 (ln t)) + 1024))), (864, (adr t.1 ((rowAt 4 (ln t)) + 4096))), (866, (adr t.1 ((rowAt 4 (ln t)) + 5120))), (869, (pre k G)), (870, it), (875, G), (903, (adr t.1 (8 * (it % 2)))), (909, (128 * (it % 2))), (911, Y), (912, X)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem w3_6e (h : Setup k d) {m : Nat} {i G it μ ρ ω X Y W : Nat} {e : Prop} [Decidable e] (hE : e) (he : (if W = ln t then 1 else 0) = 1) (hW : W = Elected k t.1 (wp t)) (hw : t.2.val / 32 = 4) (hi : i = t.1.val + 148 * it) (hb : i < 2 ^ 30) (hG : Here k i G) (hT : TileAt k i G μ ρ ω X Y) (hm : m = 5 + 12 * (8 * it + 6))
    (cont : Go k d t n 1470 (m + 12) 4 [(1207, 0), (5, (k.arg 1)), (11, (k.arg 0)), (15, 4), (18, 0), (839, t.1), (840, 0), (854, 4398049132544), (860, (adr t.1 (rowAt 4 (ln t)))), (862, (adr t.1 ((rowAt 4 (ln t)) + 1024))), (864, (adr t.1 ((rowAt 4 (ln t)) + 4096))), (866, (adr t.1 ((rowAt 4 (ln t)) + 5120))), (869, (pre k G)), (870, it), (875, G), (903, (adr t.1 (8 * (it % 2)))), (909, (128 * (it % 2))), (911, Y), (912, X)] F) :
    Go k d t (n + 47) 1423 m 4 [(5, (k.arg 1)), (11, (k.arg 0)), (15, 4), (18, 0), (839, t.1), (840, 0), (854, 4398049132544), (860, (adr t.1 (rowAt 4 (ln t)))), (862, (adr t.1 ((rowAt 4 (ln t)) + 1024))), (864, (adr t.1 ((rowAt 4 (ln t)) + 4096))), (866, (adr t.1 ((rowAt 4 (ln t)) + 5120))), (869, (pre k G)), (870, it), (875, G), (903, (adr t.1 (8 * (it % 2)))), (909, (128 * (it % 2))), (911, Y), (912, X), (1165, 0)] (step3 k t.1 4 e (8 * it + 6) ++ F) := by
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
  refine Go.past (pc := 1423) (h.text t) rfl rfl rfl rfl ?_
  refine Go.waitRead (pc := 1424) h rfl rfl (by first | rfl | omega) ?_
  refine Go.fence (pc := 1425) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 1426) (ns := [0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1427) (ns := [8]) (w := 8) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1428) (ns := [128]) (w := 128) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.bar8 (pc := 1429) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.alu (pc := 1430) (ns := [(128 * (it % 2)), 96]) (w := (128 * (it % 2) + 96)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1431) (row := (32 * 0)) (col := (128 * (it % 2) + 96)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1170 v1171 v1172 v1173 => ?_
  refine Go.alu (pc := 1432) (ns := [(128 * (it % 2)), 1048672]) (w := (128 * (it % 2) + 1048672)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1433) (row := (32 * 0 + 16)) (col := (128 * (it % 2) + 96)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1175 v1176 v1177 v1178 => ?_
  refine Go.tcwait (pc := 1434) h rfl rfl (by first | rfl | omega) rfl ?_
  refine Go.any (pc := 1435) (ns := [v1171, v1170]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1179 _ => ?_
  refine Go.any (pc := 1436) (ns := [v1173, v1172]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1180 _ => ?_
  refine Go.any (pc := 1437) (ns := [v1176, v1175]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1181 _ => ?_
  refine Go.any (pc := 1438) (ns := [v1178, v1177]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1182 _ => ?_
  refine Go.stmat (pc := 1439) (f := fun q => 0 + rowAt 4 q) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) (by omega)) rfl rfl rfl rfl (stmat_ok (by omega) (by omega)) (funext fun q => by omega) ?_
  refine Go.alu (pc := 1440) (ns := [(128 * (it % 2)), 104]) (w := (128 * (it % 2) + 104)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1441) (row := (32 * 0)) (col := (128 * (it % 2) + 104)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1184 v1185 v1186 v1187 => ?_
  refine Go.alu (pc := 1442) (ns := [(128 * (it % 2)), 1048680]) (w := (128 * (it % 2) + 1048680)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1443) (row := (32 * 0 + 16)) (col := (128 * (it % 2) + 104)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1189 v1190 v1191 v1192 => ?_
  refine Go.tcwait (pc := 1444) h rfl rfl (by first | rfl | omega) rfl ?_
  refine Go.any (pc := 1445) (ns := [v1185, v1184]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1193 _ => ?_
  refine Go.any (pc := 1446) (ns := [v1187, v1186]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1194 _ => ?_
  refine Go.sel (b' := [(1194, v1194), (1193, v1193), (1192, v1192), (1191, v1191), (1190, v1190), (1189, v1189), (1168, 128), (1167, 8), (1166, 0), (5, (k.arg 1)), (11, (k.arg 0)), (15, 4), (18, 0), (839, t.1), (840, 0), (854, 4398049132544), (860, (adr t.1 (rowAt 4 (ln t)))), (862, (adr t.1 ((rowAt 4 (ln t)) + 1024))), (864, (adr t.1 ((rowAt 4 (ln t)) + 4096))), (866, (adr t.1 ((rowAt 4 (ln t)) + 5120))), (869, (pre k G)), (870, it), (875, G), (903, (adr t.1 (8 * (it % 2)))), (909, (128 * (it % 2))), (911, Y), (912, X)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.any (pc := 1447) (ns := [v1190, v1189]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1195 _ => ?_
  refine Go.any (pc := 1448) (ns := [v1192, v1191]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1196 _ => ?_
  refine Go.stmat (pc := 1449) (f := fun q => 1024 + rowAt 4 q) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) (by omega)) rfl rfl rfl rfl (stmat_ok (by omega) (by omega)) (funext fun q => by omega) ?_
  refine Go.fence (pc := 1450) h rfl rfl (by first | rfl | omega) ?_
  refine Go.bar8 (pc := 1451) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.past (pc := 1452) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1453) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1454) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1455) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 1456) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 1457) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1458) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1459) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1460) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1461) (ns := [Y, 96]) (w := (Y + 96)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1462) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.store (pc := 1463) (o := 0) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (Within.cast (within_out h hG hT (j := 6) (c := 0) (by decide) (by decide)) (by omega) (by omega)) (by omega) (by omega) (by omega) (by unfold smBytes; omega) (by decide) ?_
  refine Go.alu (pc := 1464) (ns := [X, 64]) (w := (X + 64)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1465) (ns := [(adr t.1 0), 2048]) (w := (adr t.1 2048)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.store (pc := 1466) (o := 2048) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (Within.cast (within_out h hG hT (j := 6) (c := 1) (by decide) (by decide)) (by omega) (by omega)) (by omega) (by omega) (by omega) (by unfold smBytes; omega) (by decide) ?_
  refine Go.commitG (pc := 1467) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 1468) (ns := [0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wbar (pc := 1469) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := [(1207, 0), (5, (k.arg 1)), (11, (k.arg 0)), (15, 4), (18, 0), (839, t.1), (840, 0), (854, 4398049132544), (860, (adr t.1 (rowAt 4 (ln t)))), (862, (adr t.1 ((rowAt 4 (ln t)) + 1024))), (864, (adr t.1 ((rowAt 4 (ln t)) + 4096))), (866, (adr t.1 ((rowAt 4 (ln t)) + 5120))), (869, (pre k G)), (870, it), (875, G), (903, (adr t.1 (8 * (it % 2)))), (909, (128 * (it % 2))), (911, Y), (912, X)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem w3_7e (h : Setup k d) {m : Nat} {i G it μ ρ ω X Y W : Nat} {e : Prop} [Decidable e] (hE : e) (he : (if W = ln t then 1 else 0) = 1) (hW : W = Elected k t.1 (wp t)) (hw : t.2.val / 32 = 4) (hi : i = t.1.val + 148 * it) (hb : i < 2 ^ 30) (hG : Here k i G) (hT : TileAt k i G μ ρ ω X Y) (hm : m = 5 + 12 * (8 * it + 7))
    (cont : Go k d t n 1522 (m + 12) 4 [(5, (k.arg 1)), (11, (k.arg 0)), (15, 4), (18, 0), (839, t.1), (840, 0), (854, 4398049132544), (860, (adr t.1 (rowAt 4 (ln t)))), (862, (adr t.1 ((rowAt 4 (ln t)) + 1024))), (864, (adr t.1 ((rowAt 4 (ln t)) + 4096))), (866, (adr t.1 ((rowAt 4 (ln t)) + 5120))), (869, (pre k G)), (870, it), (875, G)] F) :
    Go k d t (n + 52) 1470 m 4 [(5, (k.arg 1)), (11, (k.arg 0)), (15, 4), (18, 0), (839, t.1), (840, 0), (854, 4398049132544), (860, (adr t.1 (rowAt 4 (ln t)))), (862, (adr t.1 ((rowAt 4 (ln t)) + 1024))), (864, (adr t.1 ((rowAt 4 (ln t)) + 4096))), (866, (adr t.1 ((rowAt 4 (ln t)) + 5120))), (869, (pre k G)), (870, it), (875, G), (903, (adr t.1 (8 * (it % 2)))), (909, (128 * (it % 2))), (911, Y), (912, X), (1207, 0)] (step3 k t.1 4 e (8 * it + 7) ++ F) := by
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
  refine Go.past (pc := 1470) (h.text t) rfl rfl rfl rfl ?_
  refine Go.waitRead (pc := 1471) h rfl rfl (by first | rfl | omega) ?_
  refine Go.fence (pc := 1472) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 1473) (ns := [(adr t.1 (8 * (it % 2))), 213200]) (w := (adr t.1 (8 * (it % 2) + 213200))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 1474) (ns := [0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1475) (ns := [8]) (w := 8) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1476) (ns := [128]) (w := 128) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.bar8 (pc := 1477) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.alu (pc := 1478) (ns := [(128 * (it % 2)), 112]) (w := (128 * (it % 2) + 112)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1479) (row := (32 * 0)) (col := (128 * (it % 2) + 112)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1213 v1214 v1215 v1216 => ?_
  refine Go.alu (pc := 1480) (ns := [(128 * (it % 2)), 1048688]) (w := (128 * (it % 2) + 1048688)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1481) (row := (32 * 0 + 16)) (col := (128 * (it % 2) + 112)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1218 v1219 v1220 v1221 => ?_
  refine Go.tcwait (pc := 1482) h rfl rfl (by first | rfl | omega) rfl ?_
  refine Go.any (pc := 1483) (ns := [v1214, v1213]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1222 _ => ?_
  refine Go.any (pc := 1484) (ns := [v1216, v1215]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1223 _ => ?_
  refine Go.any (pc := 1485) (ns := [v1219, v1218]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1224 _ => ?_
  refine Go.any (pc := 1486) (ns := [v1221, v1220]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1225 _ => ?_
  refine Go.stmat (pc := 1487) (f := fun q => 4096 + rowAt 4 q) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) (by omega)) rfl rfl rfl rfl (stmat_ok (by omega) (by omega)) (funext fun q => by omega) ?_
  refine Go.alu (pc := 1488) (ns := [(128 * (it % 2)), 120]) (w := (128 * (it % 2) + 120)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1489) (row := (32 * 0)) (col := (128 * (it % 2) + 120)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1227 v1228 v1229 v1230 => ?_
  refine Go.alu (pc := 1490) (ns := [(128 * (it % 2)), 1048696]) (w := (128 * (it % 2) + 1048696)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1491) (row := (32 * 0 + 16)) (col := (128 * (it % 2) + 120)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1232 v1233 v1234 v1235 => ?_
  refine Go.tcwait (pc := 1492) h rfl rfl (by first | rfl | omega) rfl ?_
  refine Go.fence (pc := 1493) h rfl rfl (by first | rfl | omega) ?_
  refine Go.sel (b' := [(1235, v1235), (1234, v1234), (1233, v1233), (1232, v1232), (1230, v1230), (1229, v1229), (1228, v1228), (1227, v1227), (1211, 128), (1210, 8), (1209, 0), (1208, (adr t.1 (8 * (it % 2) + 213200))), (5, (k.arg 1)), (11, (k.arg 0)), (15, 4), (18, 0), (839, t.1), (840, 0), (854, 4398049132544), (860, (adr t.1 (rowAt 4 (ln t)))), (862, (adr t.1 ((rowAt 4 (ln t)) + 1024))), (864, (adr t.1 ((rowAt 4 (ln t)) + 4096))), (866, (adr t.1 ((rowAt 4 (ln t)) + 5120))), (869, (pre k G)), (870, it), (875, G), (911, Y), (912, X)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 1494) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 1495) (v := (adr t.1 (8 * (it % 2) + 213200))) (v' := (adr (ld t.1) (8 * (it % 2) + 213200))) h rfl rfl rfl rfl (mapaLead h (by omega)) ?_
  refine Go.arrive (pc := 1496) (c := (ld t.1)) (o := (8 * (it % 2) + 213200)) (tx := 0) h rfl rfl (by first | rfl | omega) (.inr ⟨rfl, ld_ld _⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v1238 => ?_
  refine Go.any (pc := 1497) (ns := [v1228, v1227]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1239 _ => ?_
  refine Go.any (pc := 1498) (ns := [v1230, v1229]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1240 _ => ?_
  refine Go.any (pc := 1499) (ns := [v1233, v1232]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1241 _ => ?_
  refine Go.any (pc := 1500) (ns := [v1235, v1234]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1242 _ => ?_
  refine Go.stmat (pc := 1501) (f := fun q => 5120 + rowAt 4 q) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) (by omega)) rfl rfl rfl rfl (stmat_ok (by omega) (by omega)) (funext fun q => by omega) ?_
  refine Go.fence (pc := 1502) h rfl rfl (by first | rfl | omega) ?_
  refine Go.bar8 (pc := 1503) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.past (pc := 1504) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1505) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1506) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1507) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 1508) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 1509) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1510) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1511) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1512) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1513) (ns := [Y, 112]) (w := (Y + 112)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1514) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 1515) (ns := [(adr t.1 0), 4096]) (w := (adr t.1 4096)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.store (pc := 1516) (o := 4096) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (Within.cast (within_out h hG hT (j := 7) (c := 0) (by decide) (by decide)) (by omega) (by omega)) (by omega) (by omega) (by omega) (by unfold smBytes; omega) (by decide) ?_
  refine Go.alu (pc := 1517) (ns := [X, 64]) (w := (X + 64)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.sel (b' := [(1252, (X + 64)), (1250, (adr t.1 0)), (1249, (Y + 112)), (5, (k.arg 1)), (11, (k.arg 0)), (15, 4), (18, 0), (839, t.1), (840, 0), (854, 4398049132544), (860, (adr t.1 (rowAt 4 (ln t)))), (862, (adr t.1 ((rowAt 4 (ln t)) + 1024))), (864, (adr t.1 ((rowAt 4 (ln t)) + 4096))), (866, (adr t.1 ((rowAt 4 (ln t)) + 5120))), (869, (pre k G)), (870, it), (875, G)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 1518) (ns := [(adr t.1 0), 6144]) (w := (adr t.1 6144)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.store (pc := 1519) (o := 6144) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (Within.cast (within_out h hG hT (j := 7) (c := 1) (by decide) (by decide)) (by omega) (by omega)) (by omega) (by omega) (by omega) (by unfold smBytes; omega) (by decide) ?_
  refine Go.commitG (pc := 1520) h rfl rfl (by first | rfl | omega) ?_
  refine Go.wbar (pc := 1521) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := [(5, (k.arg 1)), (11, (k.arg 0)), (15, 4), (18, 0), (839, t.1), (840, 0), (854, 4398049132544), (860, (adr t.1 (rowAt 4 (ln t)))), (862, (adr t.1 ((rowAt 4 (ln t)) + 1024))), (864, (adr t.1 ((rowAt 4 (ln t)) + 4096))), (866, (adr t.1 ((rowAt 4 (ln t)) + 5120))), (869, (pre k G)), (870, it), (875, G)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

end
end Lachesis.MoeGemmSecond
