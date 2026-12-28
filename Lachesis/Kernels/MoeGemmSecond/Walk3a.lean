import Kernels.MoeGemmSecond.Walk

/-! # A round of a warp that stores

Written by `scripts/walk3.py`. -/

namespace Lachesis.MoeGemmSecond
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {n : Nat} {F : List Entry}

theorem w3_0e (h : Setup k d) {m : Nat} {i G it μ ρ ω X Y W : Nat} {e : Prop} [Decidable e] (hE : e) (he : (if W = ln t then 1 else 0) = 1) (hW : W = Elected k t.1 (wp t)) (hw : t.2.val / 32 = 4) (hi : i = t.1.val + 148 * it) (hb : i < 2 ^ 30) (hG : Here k i G) (hT : TileAt k i G μ ρ ω X Y) (hm : m = 5 + 12 * (8 * it + 0))
    (cont : Go k d t n 1387 (m + 12) 4 ((1163, 0) :: (1123, X) :: (1122, Y) :: (1120, (128 * (it % 2))) :: (1114, (adr t.1 (8 * (it % 2)))) :: (5, (k.arg 1)) :: (14, 4) :: (17, 0) :: (1012, t.1) :: (1013, 0) :: (1027, 4398049132544) :: (1033, (adr t.1 (rowAt 4 (ln t)))) :: (1035, (adr t.1 ((rowAt 4 (ln t)) + 1024))) :: (1037, (adr t.1 ((rowAt 4 (ln t)) + 4096))) :: (1039, (adr t.1 ((rowAt 4 (ln t)) + 5120))) :: (1041, (pre k G)) :: (1043, it) :: (1048, G) :: cnts k) F) :
    Go k d t (n + 62) 1325 m 4 ((5, (k.arg 1)) :: (14, 4) :: (17, 0) :: (1012, t.1) :: (1013, 0) :: (1027, 4398049132544) :: (1033, (adr t.1 (rowAt 4 (ln t)))) :: (1035, (adr t.1 ((rowAt 4 (ln t)) + 1024))) :: (1037, (adr t.1 ((rowAt 4 (ln t)) + 4096))) :: (1039, (adr t.1 ((rowAt 4 (ln t)) + 5120))) :: (1041, (pre k G)) :: (1043, it) :: (1048, G) :: (1104, ((ρ % (16 * μ) / ω))) :: (1107, ((ρ / (16 * μ) * 16 + ρ % (16 * μ) % ω))) :: cnts k) (step3 k t.1 4 e (8 * it + 0) ++ F) := by
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  have hG1 := hG.lt; have hG2 := hT.low; have hG3 := hT.yb; have hG4 := roomM h; have hG5 := hT.eY; have hG6 := h.host.room; have hG9 := hT.eX; have hB9 : G * k.arg 1 = G * M k := rfl; have hB4 := hT.q
  have hr0 : rowAt 4 (ln t) + 16 ≤ 4096 := (rowAt_lt hl).1
  have hx : tileX k (t.1 + 148 * it) = X := by rw [← hi]; exact hT.x
  have hy : tileY k (t.1 + 148 * it) = Y := by rw [← hi]; exact hT.y
  have e0 : (8 * it + 0) % 8 = 0 := by omega
  have e1 : (8 * it + 0) / 8 = it := by omega
  have e2 : ((0 : Nat) = 7) = False := eq_false (by decide)
  have e3 : ((0 : Nat) = 0) = True := eq_true rfl
  simp only [step3, only, hE, hx, hy, e0, e1, e2, e3, List.cons_append, List.nil_append, List.append_nil, List.append_assoc, ↓reduceIte]
  refine Go.alu (pc := 1325) (ns := [0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1326) (ns := [it, 1]) (w := (it / 2)) (h.text t) rfl rfl rfl rfl rfl ((a_shr_div (P := 2) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1327) (ns := [(it / 2), 1]) (w := (it / 2 % 2)) (h.text t) rfl rfl rfl rfl rfl ((a_low (k := 1) rfl (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1328) (ns := [it, 3]) (w := (8 * it)) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1329) (ns := [(8 * it), 8]) (w := (8 * (it % 2))) (h.text t) rfl rfl rfl rfl rfl ((a_bit (k := 3) rfl (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1330) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 1331) (ns := [(adr t.1 0), (8 * (it % 2))]) (w := (adr t.1 (8 * (it % 2)))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 1332) (ns := [(adr t.1 (8 * (it % 2))), 213184]) (w := (adr t.1 (8 * (it % 2) + 213184))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 1333) (ns := [10000000]) (w := 10000000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 1334) (o := (8 * (it % 2) + 213184)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.fence (pc := 1335) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 1336) (ns := [it, 7]) (w := (128 * it)) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 128) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1337) (ns := [(128 * it), 128]) (w := (128 * (it % 2))) (h.text t) rfl rfl rfl rfl rfl ((a_bit (k := 7) rfl (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1338) (ns := [(128 * (it % 2)), 0]) (w := (128 * (it % 2))) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1339) (ns := [((ρ % (16 * μ) / ω)), 7]) (w := (128 * (ρ % (16 * μ) / ω))) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 128) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1340) (ns := [G, (k.arg 1), (128 * (ρ % (16 * μ) / ω))]) (w := Y) (h.text t) rfl rfl rfl rfl rfl ((a_mad ..).trans (by omega)) ?_
  refine Go.alu (pc := 1341) (ns := [((ρ / (16 * μ) * 16 + ρ % (16 * μ) % ω)), 7]) (w := X) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 128) (by decide)).trans (by omega)) ?_
  refine Go.past (pc := 1342) (h.text t) rfl rfl rfl rfl ?_
  refine Go.waitRead (pc := 1343) h rfl rfl (by first | rfl | omega) ?_
  refine Go.fence (pc := 1344) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 1345) (ns := [0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1346) (ns := [8]) (w := 8) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1347) (ns := [128]) (w := 128) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.bar (pc := 1348) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.sel (b' := ((1126, 128) :: (1125, 8) :: (1124, 0) :: (1123, X) :: (1122, Y) :: (1120, (128 * (it % 2))) :: (1114, (adr t.1 (8 * (it % 2)))) :: (5, (k.arg 1)) :: (14, 4) :: (17, 0) :: (1012, t.1) :: (1013, 0) :: (1027, 4398049132544) :: (1033, (adr t.1 (rowAt 4 (ln t)))) :: (1035, (adr t.1 ((rowAt 4 (ln t)) + 1024))) :: (1037, (adr t.1 ((rowAt 4 (ln t)) + 4096))) :: (1039, (adr t.1 ((rowAt 4 (ln t)) + 5120))) :: (1041, (pre k G)) :: (1043, it) :: (1048, G) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.tcld (pc := 1349) (row := (32 * 0)) (col := (128 * (it % 2))) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1127 v1128 v1129 v1130 => ?_
  refine Go.alu (pc := 1350) (ns := [(128 * (it % 2)), 1048576]) (w := (128 * (it % 2) + 1048576)) (h.text t) rfl rfl rfl rfl rfl (aOr20 (z := 0) (w := (128 * (it % 2))) (by omega) (by omega) (by omega)) ?_
  refine Go.tcld (pc := 1351) (row := (32 * 0 + 16)) (col := (128 * (it % 2))) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1132 v1133 v1134 v1135 => ?_
  refine Go.tcwait (pc := 1352) h rfl rfl (by first | rfl | omega) rfl ?_
  refine Go.any (pc := 1353) (ns := [v1128, v1127]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1136 _ => ?_
  refine Go.any (pc := 1354) (ns := [v1130, v1129]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1137 _ => ?_
  refine Go.any (pc := 1355) (ns := [v1133, v1132]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1138 _ => ?_
  refine Go.any (pc := 1356) (ns := [v1135, v1134]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1139 _ => ?_
  refine Go.stmat (pc := 1357) (f := fun q => 0 + rowAt 4 q) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) (by omega)) rfl rfl rfl rfl (stmat_ok (by omega) (by omega)) (funext fun q => by omega) ?_
  refine Go.alu (pc := 1358) (ns := [(128 * (it % 2)), 8]) (w := (128 * (it % 2) + 8)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1359) (row := (32 * 0)) (col := (128 * (it % 2) + 8)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1141 v1142 v1143 v1144 => ?_
  refine Go.alu (pc := 1360) (ns := [(128 * (it % 2)), 1048584]) (w := (128 * (it % 2) + 1048584)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1361) (row := (32 * 0 + 16)) (col := (128 * (it % 2) + 8)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1146 v1147 v1148 v1149 => ?_
  refine Go.tcwait (pc := 1362) h rfl rfl (by first | rfl | omega) rfl ?_
  refine Go.any (pc := 1363) (ns := [v1142, v1141]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1150 _ => ?_
  refine Go.any (pc := 1364) (ns := [v1144, v1143]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1151 _ => ?_
  refine Go.any (pc := 1365) (ns := [v1147, v1146]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1152 _ => ?_
  refine Go.any (pc := 1366) (ns := [v1149, v1148]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1153 _ => ?_
  refine Go.stmat (pc := 1367) (f := fun q => 1024 + rowAt 4 q) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) (by omega)) rfl rfl rfl rfl (stmat_ok (by omega) (by omega)) (funext fun q => by omega) ?_
  refine Go.fence (pc := 1368) h rfl rfl (by first | rfl | omega) ?_
  refine Go.bar (pc := 1369) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.past (pc := 1370) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1371) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1372) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := ((1155, 0) :: (1154, 4294967295) :: (1123, X) :: (1122, Y) :: (1120, (128 * (it % 2))) :: (1114, (adr t.1 (8 * (it % 2)))) :: (5, (k.arg 1)) :: (14, 4) :: (17, 0) :: (1012, t.1) :: (1013, 0) :: (1027, 4398049132544) :: (1033, (adr t.1 (rowAt 4 (ln t)))) :: (1035, (adr t.1 ((rowAt 4 (ln t)) + 1024))) :: (1037, (adr t.1 ((rowAt 4 (ln t)) + 4096))) :: (1039, (adr t.1 ((rowAt 4 (ln t)) + 5120))) :: (1041, (pre k G)) :: (1043, it) :: (1048, G) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 1373) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 1374) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 1375) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1376) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1377) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1378) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1379) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.store (pc := 1380) (o := 0) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (Within.cast (within_out h hG hT (j := 0) (c := 0) (by decide) (by decide)) (by omega) (by omega)) (by omega) (by omega) (by omega) (by unfold smBytes; omega) (by decide) ?_
  refine Go.alu (pc := 1381) (ns := [X, 64]) (w := (X + 64)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1382) (ns := [(adr t.1 0), 2048]) (w := (adr t.1 2048)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.store (pc := 1383) (o := 2048) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (Within.cast (within_out h hG hT (j := 0) (c := 1) (by decide) (by decide)) (by omega) (by omega)) (by omega) (by omega) (by omega) (by unfold smBytes; omega) (by decide) ?_
  refine Go.commitG (pc := 1384) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 1385) (ns := [0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wbar (pc := 1386) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := ((1163, 0) :: (1123, X) :: (1122, Y) :: (1120, (128 * (it % 2))) :: (1114, (adr t.1 (8 * (it % 2)))) :: (5, (k.arg 1)) :: (14, 4) :: (17, 0) :: (1012, t.1) :: (1013, 0) :: (1027, 4398049132544) :: (1033, (adr t.1 (rowAt 4 (ln t)))) :: (1035, (adr t.1 ((rowAt 4 (ln t)) + 1024))) :: (1037, (adr t.1 ((rowAt 4 (ln t)) + 4096))) :: (1039, (adr t.1 ((rowAt 4 (ln t)) + 5120))) :: (1041, (pre k G)) :: (1043, it) :: (1048, G) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

theorem w3_1e (h : Setup k d) {m : Nat} {i G it μ ρ ω X Y W : Nat} {e : Prop} [Decidable e] (hE : e) (he : (if W = ln t then 1 else 0) = 1) (hW : W = Elected k t.1 (wp t)) (hw : t.2.val / 32 = 4) (hi : i = t.1.val + 148 * it) (hb : i < 2 ^ 30) (hG : Here k i G) (hT : TileAt k i G μ ρ ω X Y) (hm : m = 5 + 12 * (8 * it + 1))
    (cont : Go k d t n 1435 (m + 12) 4 ((1206, 0) :: (5, (k.arg 1)) :: (14, 4) :: (17, 0) :: (1012, t.1) :: (1013, 0) :: (1027, 4398049132544) :: (1033, (adr t.1 (rowAt 4 (ln t)))) :: (1035, (adr t.1 ((rowAt 4 (ln t)) + 1024))) :: (1037, (adr t.1 ((rowAt 4 (ln t)) + 4096))) :: (1039, (adr t.1 ((rowAt 4 (ln t)) + 5120))) :: (1041, (pre k G)) :: (1043, it) :: (1048, G) :: (1114, (adr t.1 (8 * (it % 2)))) :: (1120, (128 * (it % 2))) :: (1122, Y) :: (1123, X) :: cnts k) F) :
    Go k d t (n + 48) 1387 m 4 ((5, (k.arg 1)) :: (14, 4) :: (17, 0) :: (1012, t.1) :: (1013, 0) :: (1027, 4398049132544) :: (1033, (adr t.1 (rowAt 4 (ln t)))) :: (1035, (adr t.1 ((rowAt 4 (ln t)) + 1024))) :: (1037, (adr t.1 ((rowAt 4 (ln t)) + 4096))) :: (1039, (adr t.1 ((rowAt 4 (ln t)) + 5120))) :: (1041, (pre k G)) :: (1043, it) :: (1048, G) :: (1114, (adr t.1 (8 * (it % 2)))) :: (1120, (128 * (it % 2))) :: (1122, Y) :: (1123, X) :: (1163, 0) :: cnts k) (step3 k t.1 4 e (8 * it + 1) ++ F) := by
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  have hG1 := hG.lt; have hG2 := hT.low; have hG3 := hT.yb; have hG4 := roomM h; have hG5 := hT.eY; have hG6 := h.host.room; have hG9 := hT.eX; have hB9 : G * k.arg 1 = G * M k := rfl; have hB4 := hT.q
  have hr0 : rowAt 4 (ln t) + 16 ≤ 4096 := (rowAt_lt hl).1
  have hx : tileX k (t.1 + 148 * it) = X := by rw [← hi]; exact hT.x
  have hy : tileY k (t.1 + 148 * it) = Y := by rw [← hi]; exact hT.y
  have e0 : (8 * it + 1) % 8 = 1 := by omega
  have e1 : (8 * it + 1) / 8 = it := by omega
  have e2 : ((1 : Nat) = 7) = False := eq_false (by decide)
  have e3 : ((1 : Nat) = 0) = False := eq_false (by decide)
  simp only [step3, only, hE, hx, hy, e0, e1, e2, e3, List.cons_append, List.nil_append, List.append_nil, List.append_assoc, ↓reduceIte]
  refine Go.past (pc := 1387) (h.text t) rfl rfl rfl rfl ?_
  refine Go.waitRead (pc := 1388) h rfl rfl (by first | rfl | omega) ?_
  refine Go.fence (pc := 1389) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 1390) (ns := [0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1391) (ns := [8]) (w := 8) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1392) (ns := [128]) (w := 128) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.bar (pc := 1393) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.alu (pc := 1394) (ns := [(128 * (it % 2)), 16]) (w := (128 * (it % 2) + 16)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1395) (row := (32 * 0)) (col := (128 * (it % 2) + 16)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1168 v1169 v1170 v1171 => ?_
  refine Go.alu (pc := 1396) (ns := [(128 * (it % 2)), 1048592]) (w := (128 * (it % 2) + 1048592)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1397) (row := (32 * 0 + 16)) (col := (128 * (it % 2) + 16)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1173 v1174 v1175 v1176 => ?_
  refine Go.tcwait (pc := 1398) h rfl rfl (by first | rfl | omega) rfl ?_
  refine Go.any (pc := 1399) (ns := [v1169, v1168]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1177 _ => ?_
  refine Go.any (pc := 1400) (ns := [v1171, v1170]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1178 _ => ?_
  refine Go.any (pc := 1401) (ns := [v1174, v1173]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1179 _ => ?_
  refine Go.any (pc := 1402) (ns := [v1176, v1175]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1180 _ => ?_
  refine Go.stmat (pc := 1403) (f := fun q => 4096 + rowAt 4 q) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) (by omega)) rfl rfl rfl rfl (stmat_ok (by omega) (by omega)) (funext fun q => by omega) ?_
  refine Go.alu (pc := 1404) (ns := [(128 * (it % 2)), 24]) (w := (128 * (it % 2) + 24)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1405) (row := (32 * 0)) (col := (128 * (it % 2) + 24)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1182 v1183 v1184 v1185 => ?_
  refine Go.alu (pc := 1406) (ns := [(128 * (it % 2)), 1048600]) (w := (128 * (it % 2) + 1048600)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1407) (row := (32 * 0 + 16)) (col := (128 * (it % 2) + 24)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1187 v1188 v1189 v1190 => ?_
  refine Go.tcwait (pc := 1408) h rfl rfl (by first | rfl | omega) rfl ?_
  refine Go.any (pc := 1409) (ns := [v1183, v1182]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1191 _ => ?_
  refine Go.any (pc := 1410) (ns := [v1185, v1184]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1192 _ => ?_
  refine Go.sel (b' := ((1192, v1192) :: (1191, v1191) :: (1190, v1190) :: (1189, v1189) :: (1188, v1188) :: (1187, v1187) :: (1166, 128) :: (1165, 8) :: (1164, 0) :: (5, (k.arg 1)) :: (14, 4) :: (17, 0) :: (1012, t.1) :: (1013, 0) :: (1027, 4398049132544) :: (1033, (adr t.1 (rowAt 4 (ln t)))) :: (1035, (adr t.1 ((rowAt 4 (ln t)) + 1024))) :: (1037, (adr t.1 ((rowAt 4 (ln t)) + 4096))) :: (1039, (adr t.1 ((rowAt 4 (ln t)) + 5120))) :: (1041, (pre k G)) :: (1043, it) :: (1048, G) :: (1114, (adr t.1 (8 * (it % 2)))) :: (1120, (128 * (it % 2))) :: (1122, Y) :: (1123, X) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.any (pc := 1411) (ns := [v1188, v1187]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1193 _ => ?_
  refine Go.any (pc := 1412) (ns := [v1190, v1189]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1194 _ => ?_
  refine Go.stmat (pc := 1413) (f := fun q => 5120 + rowAt 4 q) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) (by omega)) rfl rfl rfl rfl (stmat_ok (by omega) (by omega)) (funext fun q => by omega) ?_
  refine Go.fence (pc := 1414) h rfl rfl (by first | rfl | omega) ?_
  refine Go.bar (pc := 1415) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.past (pc := 1416) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1417) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1418) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1419) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 1420) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 1421) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1422) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1423) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1424) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1425) (ns := [Y, 16]) (w := (Y + 16)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1426) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 1427) (ns := [(adr t.1 0), 4096]) (w := (adr t.1 4096)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.store (pc := 1428) (o := 4096) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (Within.cast (within_out h hG hT (j := 1) (c := 0) (by decide) (by decide)) (by omega) (by omega)) (by omega) (by omega) (by omega) (by unfold smBytes; omega) (by decide) ?_
  refine Go.alu (pc := 1429) (ns := [X, 64]) (w := (X + 64)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1430) (ns := [(adr t.1 0), 6144]) (w := (adr t.1 6144)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.store (pc := 1431) (o := 6144) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (Within.cast (within_out h hG hT (j := 1) (c := 1) (by decide) (by decide)) (by omega) (by omega)) (by omega) (by omega) (by omega) (by unfold smBytes; omega) (by decide) ?_
  refine Go.commitG (pc := 1432) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 1433) (ns := [0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wbar (pc := 1434) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := ((1206, 0) :: (5, (k.arg 1)) :: (14, 4) :: (17, 0) :: (1012, t.1) :: (1013, 0) :: (1027, 4398049132544) :: (1033, (adr t.1 (rowAt 4 (ln t)))) :: (1035, (adr t.1 ((rowAt 4 (ln t)) + 1024))) :: (1037, (adr t.1 ((rowAt 4 (ln t)) + 4096))) :: (1039, (adr t.1 ((rowAt 4 (ln t)) + 5120))) :: (1041, (pre k G)) :: (1043, it) :: (1048, G) :: (1114, (adr t.1 (8 * (it % 2)))) :: (1120, (128 * (it % 2))) :: (1122, Y) :: (1123, X) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

theorem w3_2e (h : Setup k d) {m : Nat} {i G it μ ρ ω X Y W : Nat} {e : Prop} [Decidable e] (hE : e) (he : (if W = ln t then 1 else 0) = 1) (hW : W = Elected k t.1 (wp t)) (hw : t.2.val / 32 = 4) (hi : i = t.1.val + 148 * it) (hb : i < 2 ^ 30) (hG : Here k i G) (hT : TileAt k i G μ ρ ω X Y) (hm : m = 5 + 12 * (8 * it + 2))
    (cont : Go k d t n 1482 (m + 12) 4 ((1248, 0) :: (5, (k.arg 1)) :: (14, 4) :: (17, 0) :: (1012, t.1) :: (1013, 0) :: (1027, 4398049132544) :: (1033, (adr t.1 (rowAt 4 (ln t)))) :: (1035, (adr t.1 ((rowAt 4 (ln t)) + 1024))) :: (1037, (adr t.1 ((rowAt 4 (ln t)) + 4096))) :: (1039, (adr t.1 ((rowAt 4 (ln t)) + 5120))) :: (1041, (pre k G)) :: (1043, it) :: (1048, G) :: (1114, (adr t.1 (8 * (it % 2)))) :: (1120, (128 * (it % 2))) :: (1122, Y) :: (1123, X) :: cnts k) F) :
    Go k d t (n + 47) 1435 m 4 ((5, (k.arg 1)) :: (14, 4) :: (17, 0) :: (1012, t.1) :: (1013, 0) :: (1027, 4398049132544) :: (1033, (adr t.1 (rowAt 4 (ln t)))) :: (1035, (adr t.1 ((rowAt 4 (ln t)) + 1024))) :: (1037, (adr t.1 ((rowAt 4 (ln t)) + 4096))) :: (1039, (adr t.1 ((rowAt 4 (ln t)) + 5120))) :: (1041, (pre k G)) :: (1043, it) :: (1048, G) :: (1114, (adr t.1 (8 * (it % 2)))) :: (1120, (128 * (it % 2))) :: (1122, Y) :: (1123, X) :: (1206, 0) :: cnts k) (step3 k t.1 4 e (8 * it + 2) ++ F) := by
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  have hG1 := hG.lt; have hG2 := hT.low; have hG3 := hT.yb; have hG4 := roomM h; have hG5 := hT.eY; have hG6 := h.host.room; have hG9 := hT.eX; have hB9 : G * k.arg 1 = G * M k := rfl; have hB4 := hT.q
  have hr0 : rowAt 4 (ln t) + 16 ≤ 4096 := (rowAt_lt hl).1
  have hx : tileX k (t.1 + 148 * it) = X := by rw [← hi]; exact hT.x
  have hy : tileY k (t.1 + 148 * it) = Y := by rw [← hi]; exact hT.y
  have e0 : (8 * it + 2) % 8 = 2 := by omega
  have e1 : (8 * it + 2) / 8 = it := by omega
  have e2 : ((2 : Nat) = 7) = False := eq_false (by decide)
  have e3 : ((2 : Nat) = 0) = False := eq_false (by decide)
  simp only [step3, only, hE, hx, hy, e0, e1, e2, e3, List.cons_append, List.nil_append, List.append_nil, List.append_assoc, ↓reduceIte]
  refine Go.past (pc := 1435) (h.text t) rfl rfl rfl rfl ?_
  refine Go.waitRead (pc := 1436) h rfl rfl (by first | rfl | omega) ?_
  refine Go.fence (pc := 1437) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 1438) (ns := [0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1439) (ns := [8]) (w := 8) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1440) (ns := [128]) (w := 128) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.bar (pc := 1441) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.alu (pc := 1442) (ns := [(128 * (it % 2)), 32]) (w := (128 * (it % 2) + 32)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1443) (row := (32 * 0)) (col := (128 * (it % 2) + 32)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1211 v1212 v1213 v1214 => ?_
  refine Go.alu (pc := 1444) (ns := [(128 * (it % 2)), 1048608]) (w := (128 * (it % 2) + 1048608)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1445) (row := (32 * 0 + 16)) (col := (128 * (it % 2) + 32)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1216 v1217 v1218 v1219 => ?_
  refine Go.tcwait (pc := 1446) h rfl rfl (by first | rfl | omega) rfl ?_
  refine Go.any (pc := 1447) (ns := [v1212, v1211]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1220 _ => ?_
  refine Go.any (pc := 1448) (ns := [v1214, v1213]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1221 _ => ?_
  refine Go.any (pc := 1449) (ns := [v1217, v1216]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1222 _ => ?_
  refine Go.any (pc := 1450) (ns := [v1219, v1218]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1223 _ => ?_
  refine Go.stmat (pc := 1451) (f := fun q => 0 + rowAt 4 q) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) (by omega)) rfl rfl rfl rfl (stmat_ok (by omega) (by omega)) (funext fun q => by omega) ?_
  refine Go.alu (pc := 1452) (ns := [(128 * (it % 2)), 40]) (w := (128 * (it % 2) + 40)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1453) (row := (32 * 0)) (col := (128 * (it % 2) + 40)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1225 v1226 v1227 v1228 => ?_
  refine Go.alu (pc := 1454) (ns := [(128 * (it % 2)), 1048616]) (w := (128 * (it % 2) + 1048616)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1455) (row := (32 * 0 + 16)) (col := (128 * (it % 2) + 40)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1230 v1231 v1232 v1233 => ?_
  refine Go.tcwait (pc := 1456) h rfl rfl (by first | rfl | omega) rfl ?_
  refine Go.any (pc := 1457) (ns := [v1226, v1225]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1234 _ => ?_
  refine Go.any (pc := 1458) (ns := [v1228, v1227]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1235 _ => ?_
  refine Go.sel (b' := ((1235, v1235) :: (1234, v1234) :: (1233, v1233) :: (1232, v1232) :: (1231, v1231) :: (1230, v1230) :: (1209, 128) :: (1208, 8) :: (1207, 0) :: (5, (k.arg 1)) :: (14, 4) :: (17, 0) :: (1012, t.1) :: (1013, 0) :: (1027, 4398049132544) :: (1033, (adr t.1 (rowAt 4 (ln t)))) :: (1035, (adr t.1 ((rowAt 4 (ln t)) + 1024))) :: (1037, (adr t.1 ((rowAt 4 (ln t)) + 4096))) :: (1039, (adr t.1 ((rowAt 4 (ln t)) + 5120))) :: (1041, (pre k G)) :: (1043, it) :: (1048, G) :: (1114, (adr t.1 (8 * (it % 2)))) :: (1120, (128 * (it % 2))) :: (1122, Y) :: (1123, X) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.any (pc := 1459) (ns := [v1231, v1230]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1236 _ => ?_
  refine Go.any (pc := 1460) (ns := [v1233, v1232]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1237 _ => ?_
  refine Go.stmat (pc := 1461) (f := fun q => 1024 + rowAt 4 q) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) (by omega)) rfl rfl rfl rfl (stmat_ok (by omega) (by omega)) (funext fun q => by omega) ?_
  refine Go.fence (pc := 1462) h rfl rfl (by first | rfl | omega) ?_
  refine Go.bar (pc := 1463) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.past (pc := 1464) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1465) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1466) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1467) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 1468) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 1469) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1470) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1471) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1472) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1473) (ns := [Y, 32]) (w := (Y + 32)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1474) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.store (pc := 1475) (o := 0) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (Within.cast (within_out h hG hT (j := 2) (c := 0) (by decide) (by decide)) (by omega) (by omega)) (by omega) (by omega) (by omega) (by unfold smBytes; omega) (by decide) ?_
  refine Go.alu (pc := 1476) (ns := [X, 64]) (w := (X + 64)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1477) (ns := [(adr t.1 0), 2048]) (w := (adr t.1 2048)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.store (pc := 1478) (o := 2048) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (Within.cast (within_out h hG hT (j := 2) (c := 1) (by decide) (by decide)) (by omega) (by omega)) (by omega) (by omega) (by omega) (by unfold smBytes; omega) (by decide) ?_
  refine Go.commitG (pc := 1479) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 1480) (ns := [0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wbar (pc := 1481) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := ((1248, 0) :: (5, (k.arg 1)) :: (14, 4) :: (17, 0) :: (1012, t.1) :: (1013, 0) :: (1027, 4398049132544) :: (1033, (adr t.1 (rowAt 4 (ln t)))) :: (1035, (adr t.1 ((rowAt 4 (ln t)) + 1024))) :: (1037, (adr t.1 ((rowAt 4 (ln t)) + 4096))) :: (1039, (adr t.1 ((rowAt 4 (ln t)) + 5120))) :: (1041, (pre k G)) :: (1043, it) :: (1048, G) :: (1114, (adr t.1 (8 * (it % 2)))) :: (1120, (128 * (it % 2))) :: (1122, Y) :: (1123, X) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

theorem w3_3e (h : Setup k d) {m : Nat} {i G it μ ρ ω X Y W : Nat} {e : Prop} [Decidable e] (hE : e) (he : (if W = ln t then 1 else 0) = 1) (hW : W = Elected k t.1 (wp t)) (hw : t.2.val / 32 = 4) (hi : i = t.1.val + 148 * it) (hb : i < 2 ^ 30) (hG : Here k i G) (hT : TileAt k i G μ ρ ω X Y) (hm : m = 5 + 12 * (8 * it + 3))
    (cont : Go k d t n 1530 (m + 12) 4 ((1291, 0) :: (5, (k.arg 1)) :: (14, 4) :: (17, 0) :: (1012, t.1) :: (1013, 0) :: (1027, 4398049132544) :: (1033, (adr t.1 (rowAt 4 (ln t)))) :: (1035, (adr t.1 ((rowAt 4 (ln t)) + 1024))) :: (1037, (adr t.1 ((rowAt 4 (ln t)) + 4096))) :: (1039, (adr t.1 ((rowAt 4 (ln t)) + 5120))) :: (1041, (pre k G)) :: (1043, it) :: (1048, G) :: (1114, (adr t.1 (8 * (it % 2)))) :: (1120, (128 * (it % 2))) :: (1122, Y) :: (1123, X) :: cnts k) F) :
    Go k d t (n + 48) 1482 m 4 ((5, (k.arg 1)) :: (14, 4) :: (17, 0) :: (1012, t.1) :: (1013, 0) :: (1027, 4398049132544) :: (1033, (adr t.1 (rowAt 4 (ln t)))) :: (1035, (adr t.1 ((rowAt 4 (ln t)) + 1024))) :: (1037, (adr t.1 ((rowAt 4 (ln t)) + 4096))) :: (1039, (adr t.1 ((rowAt 4 (ln t)) + 5120))) :: (1041, (pre k G)) :: (1043, it) :: (1048, G) :: (1114, (adr t.1 (8 * (it % 2)))) :: (1120, (128 * (it % 2))) :: (1122, Y) :: (1123, X) :: (1248, 0) :: cnts k) (step3 k t.1 4 e (8 * it + 3) ++ F) := by
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  have hG1 := hG.lt; have hG2 := hT.low; have hG3 := hT.yb; have hG4 := roomM h; have hG5 := hT.eY; have hG6 := h.host.room; have hG9 := hT.eX; have hB9 : G * k.arg 1 = G * M k := rfl; have hB4 := hT.q
  have hr0 : rowAt 4 (ln t) + 16 ≤ 4096 := (rowAt_lt hl).1
  have hx : tileX k (t.1 + 148 * it) = X := by rw [← hi]; exact hT.x
  have hy : tileY k (t.1 + 148 * it) = Y := by rw [← hi]; exact hT.y
  have e0 : (8 * it + 3) % 8 = 3 := by omega
  have e1 : (8 * it + 3) / 8 = it := by omega
  have e2 : ((3 : Nat) = 7) = False := eq_false (by decide)
  have e3 : ((3 : Nat) = 0) = False := eq_false (by decide)
  simp only [step3, only, hE, hx, hy, e0, e1, e2, e3, List.cons_append, List.nil_append, List.append_nil, List.append_assoc, ↓reduceIte]
  refine Go.past (pc := 1482) (h.text t) rfl rfl rfl rfl ?_
  refine Go.waitRead (pc := 1483) h rfl rfl (by first | rfl | omega) ?_
  refine Go.fence (pc := 1484) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 1485) (ns := [0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1486) (ns := [8]) (w := 8) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1487) (ns := [128]) (w := 128) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.bar (pc := 1488) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.alu (pc := 1489) (ns := [(128 * (it % 2)), 48]) (w := (128 * (it % 2) + 48)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1490) (row := (32 * 0)) (col := (128 * (it % 2) + 48)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1253 v1254 v1255 v1256 => ?_
  refine Go.alu (pc := 1491) (ns := [(128 * (it % 2)), 1048624]) (w := (128 * (it % 2) + 1048624)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1492) (row := (32 * 0 + 16)) (col := (128 * (it % 2) + 48)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1258 v1259 v1260 v1261 => ?_
  refine Go.tcwait (pc := 1493) h rfl rfl (by first | rfl | omega) rfl ?_
  refine Go.any (pc := 1494) (ns := [v1254, v1253]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1262 _ => ?_
  refine Go.any (pc := 1495) (ns := [v1256, v1255]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1263 _ => ?_
  refine Go.any (pc := 1496) (ns := [v1259, v1258]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1264 _ => ?_
  refine Go.any (pc := 1497) (ns := [v1261, v1260]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1265 _ => ?_
  refine Go.stmat (pc := 1498) (f := fun q => 4096 + rowAt 4 q) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) (by omega)) rfl rfl rfl rfl (stmat_ok (by omega) (by omega)) (funext fun q => by omega) ?_
  refine Go.alu (pc := 1499) (ns := [(128 * (it % 2)), 56]) (w := (128 * (it % 2) + 56)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1500) (row := (32 * 0)) (col := (128 * (it % 2) + 56)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1267 v1268 v1269 v1270 => ?_
  refine Go.alu (pc := 1501) (ns := [(128 * (it % 2)), 1048632]) (w := (128 * (it % 2) + 1048632)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1502) (row := (32 * 0 + 16)) (col := (128 * (it % 2) + 56)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1272 v1273 v1274 v1275 => ?_
  refine Go.tcwait (pc := 1503) h rfl rfl (by first | rfl | omega) rfl ?_
  refine Go.any (pc := 1504) (ns := [v1268, v1267]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1276 _ => ?_
  refine Go.any (pc := 1505) (ns := [v1270, v1269]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1277 _ => ?_
  refine Go.sel (b' := ((1277, v1277) :: (1276, v1276) :: (1275, v1275) :: (1274, v1274) :: (1273, v1273) :: (1272, v1272) :: (1251, 128) :: (1250, 8) :: (1249, 0) :: (5, (k.arg 1)) :: (14, 4) :: (17, 0) :: (1012, t.1) :: (1013, 0) :: (1027, 4398049132544) :: (1033, (adr t.1 (rowAt 4 (ln t)))) :: (1035, (adr t.1 ((rowAt 4 (ln t)) + 1024))) :: (1037, (adr t.1 ((rowAt 4 (ln t)) + 4096))) :: (1039, (adr t.1 ((rowAt 4 (ln t)) + 5120))) :: (1041, (pre k G)) :: (1043, it) :: (1048, G) :: (1114, (adr t.1 (8 * (it % 2)))) :: (1120, (128 * (it % 2))) :: (1122, Y) :: (1123, X) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.any (pc := 1506) (ns := [v1273, v1272]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1278 _ => ?_
  refine Go.any (pc := 1507) (ns := [v1275, v1274]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1279 _ => ?_
  refine Go.stmat (pc := 1508) (f := fun q => 5120 + rowAt 4 q) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) (by omega)) rfl rfl rfl rfl (stmat_ok (by omega) (by omega)) (funext fun q => by omega) ?_
  refine Go.fence (pc := 1509) h rfl rfl (by first | rfl | omega) ?_
  refine Go.bar (pc := 1510) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.past (pc := 1511) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1512) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1513) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1514) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 1515) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 1516) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1517) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1518) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1519) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1520) (ns := [Y, 48]) (w := (Y + 48)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1521) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 1522) (ns := [(adr t.1 0), 4096]) (w := (adr t.1 4096)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.store (pc := 1523) (o := 4096) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (Within.cast (within_out h hG hT (j := 3) (c := 0) (by decide) (by decide)) (by omega) (by omega)) (by omega) (by omega) (by omega) (by unfold smBytes; omega) (by decide) ?_
  refine Go.alu (pc := 1524) (ns := [X, 64]) (w := (X + 64)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1525) (ns := [(adr t.1 0), 6144]) (w := (adr t.1 6144)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.store (pc := 1526) (o := 6144) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (Within.cast (within_out h hG hT (j := 3) (c := 1) (by decide) (by decide)) (by omega) (by omega)) (by omega) (by omega) (by omega) (by unfold smBytes; omega) (by decide) ?_
  refine Go.commitG (pc := 1527) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 1528) (ns := [0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wbar (pc := 1529) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := ((1291, 0) :: (5, (k.arg 1)) :: (14, 4) :: (17, 0) :: (1012, t.1) :: (1013, 0) :: (1027, 4398049132544) :: (1033, (adr t.1 (rowAt 4 (ln t)))) :: (1035, (adr t.1 ((rowAt 4 (ln t)) + 1024))) :: (1037, (adr t.1 ((rowAt 4 (ln t)) + 4096))) :: (1039, (adr t.1 ((rowAt 4 (ln t)) + 5120))) :: (1041, (pre k G)) :: (1043, it) :: (1048, G) :: (1114, (adr t.1 (8 * (it % 2)))) :: (1120, (128 * (it % 2))) :: (1122, Y) :: (1123, X) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

end
end Lachesis.MoeGemmSecond
