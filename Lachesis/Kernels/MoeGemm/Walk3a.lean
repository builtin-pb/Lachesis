import Kernels.MoeGemm.Walk

/-! # A round of a warp that stores

Written by `scripts/walk3.py`. -/

namespace Lachesis.MoeGemm
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {n : Nat} {F : List Entry}

theorem w3_0e (h : Setup k d) {m : Nat} {i G it μ ρ X Y W : Nat} {e : Prop} [Decidable e] (hE : e) (he : (if W = ln t then 1 else 0) = 1) (hW : W = Elected k t.1 (wp t)) (hw : t.2.val / 32 = 4) (hi : i = t.1.val + 148 * it) (hb : i < 2 ^ 30) (hG : Here k i G) (hT : TileAt k i G μ ρ X Y) (hm : m = 5 + 12 * (8 * it + 0))
    (cont : Go k d t n 1390 (m + 12) 4 ((1166, 0) :: (1126, X) :: (1125, Y) :: (1123, (128 * (it % 2))) :: (1117, (adr t.1 (8 * (it % 2)))) :: (5, (k.arg 1)) :: (14, 4) :: (17, 0) :: (1014, t.1) :: (1015, 0) :: (1029, 4398049132544) :: (1035, (adr t.1 (rowAt 4 (ln t)))) :: (1037, (adr t.1 ((rowAt 4 (ln t)) + 1024))) :: (1039, (adr t.1 ((rowAt 4 (ln t)) + 4096))) :: (1041, (adr t.1 ((rowAt 4 (ln t)) + 5120))) :: (1043, (pre k G)) :: (1045, it) :: (1050, G) :: cnts k) F) :
    Go k d t (n + 62) 1328 m 4 ((5, (k.arg 1)) :: (14, 4) :: (17, 0) :: (1014, t.1) :: (1015, 0) :: (1029, 4398049132544) :: (1035, (adr t.1 (rowAt 4 (ln t)))) :: (1037, (adr t.1 ((rowAt 4 (ln t)) + 1024))) :: (1039, (adr t.1 ((rowAt 4 (ln t)) + 4096))) :: (1041, (adr t.1 ((rowAt 4 (ln t)) + 5120))) :: (1043, (pre k G)) :: (1045, it) :: (1050, G) :: (1107, ((ρ % (16 * μ) / 16))) :: (1110, ((ρ / (16 * μ) * 16 + ρ % (16 * μ) % 16))) :: cnts k) (step3 k t.1 4 e (8 * it + 0) ++ F) := by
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
  refine Go.alu (pc := 1328) (ns := [0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1329) (ns := [it, 1]) (w := (it / 2)) (h.text t) rfl rfl rfl rfl rfl ((a_shr_div (P := 2) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1330) (ns := [(it / 2), 1]) (w := (it / 2 % 2)) (h.text t) rfl rfl rfl rfl rfl ((a_low (k := 1) rfl (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1331) (ns := [it, 3]) (w := (8 * it)) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1332) (ns := [(8 * it), 8]) (w := (8 * (it % 2))) (h.text t) rfl rfl rfl rfl rfl ((a_bit (k := 3) rfl (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1333) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 1334) (ns := [(adr t.1 0), (8 * (it % 2))]) (w := (adr t.1 (8 * (it % 2)))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 1335) (ns := [(adr t.1 (8 * (it % 2))), 213184]) (w := (adr t.1 (8 * (it % 2) + 213184))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 1336) (ns := [10000000]) (w := 10000000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 1337) (o := (8 * (it % 2) + 213184)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.fence (pc := 1338) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 1339) (ns := [it, 7]) (w := (128 * it)) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 128) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1340) (ns := [(128 * it), 128]) (w := (128 * (it % 2))) (h.text t) rfl rfl rfl rfl rfl ((a_bit (k := 7) rfl (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1341) (ns := [(128 * (it % 2)), 0]) (w := (128 * (it % 2))) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1342) (ns := [((ρ % (16 * μ) / 16)), 7]) (w := (128 * (ρ % (16 * μ) / 16))) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 128) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1343) (ns := [G, (k.arg 1), (128 * (ρ % (16 * μ) / 16))]) (w := Y) (h.text t) rfl rfl rfl rfl rfl ((a_mad ..).trans (by omega)) ?_
  refine Go.alu (pc := 1344) (ns := [((ρ / (16 * μ) * 16 + ρ % (16 * μ) % 16)), 7]) (w := X) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 128) (by decide)).trans (by omega)) ?_
  refine Go.past (pc := 1345) (h.text t) rfl rfl rfl rfl ?_
  refine Go.waitRead (pc := 1346) h rfl rfl (by first | rfl | omega) ?_
  refine Go.fence (pc := 1347) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 1348) (ns := [0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1349) (ns := [8]) (w := 8) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1350) (ns := [128]) (w := 128) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.bar (pc := 1351) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.sel (b' := ((1129, 128) :: (1128, 8) :: (1127, 0) :: (1126, X) :: (1125, Y) :: (1123, (128 * (it % 2))) :: (1117, (adr t.1 (8 * (it % 2)))) :: (5, (k.arg 1)) :: (14, 4) :: (17, 0) :: (1014, t.1) :: (1015, 0) :: (1029, 4398049132544) :: (1035, (adr t.1 (rowAt 4 (ln t)))) :: (1037, (adr t.1 ((rowAt 4 (ln t)) + 1024))) :: (1039, (adr t.1 ((rowAt 4 (ln t)) + 4096))) :: (1041, (adr t.1 ((rowAt 4 (ln t)) + 5120))) :: (1043, (pre k G)) :: (1045, it) :: (1050, G) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.tcld (pc := 1352) (row := (32 * 0)) (col := (128 * (it % 2))) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1130 v1131 v1132 v1133 => ?_
  refine Go.alu (pc := 1353) (ns := [(128 * (it % 2)), 1048576]) (w := (128 * (it % 2) + 1048576)) (h.text t) rfl rfl rfl rfl rfl (aOr20 (z := 0) (w := (128 * (it % 2))) (by omega) (by omega) (by omega)) ?_
  refine Go.tcld (pc := 1354) (row := (32 * 0 + 16)) (col := (128 * (it % 2))) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1135 v1136 v1137 v1138 => ?_
  refine Go.tcwait (pc := 1355) h rfl rfl (by first | rfl | omega) rfl ?_
  refine Go.any (pc := 1356) (ns := [v1131, v1130]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1139 _ => ?_
  refine Go.any (pc := 1357) (ns := [v1133, v1132]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1140 _ => ?_
  refine Go.any (pc := 1358) (ns := [v1136, v1135]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1141 _ => ?_
  refine Go.any (pc := 1359) (ns := [v1138, v1137]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1142 _ => ?_
  refine Go.stmat (pc := 1360) (f := fun q => 0 + rowAt 4 q) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) (by omega)) rfl rfl rfl rfl (stmat_ok (by omega) (by omega)) (funext fun q => by omega) ?_
  refine Go.alu (pc := 1361) (ns := [(128 * (it % 2)), 8]) (w := (128 * (it % 2) + 8)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1362) (row := (32 * 0)) (col := (128 * (it % 2) + 8)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1144 v1145 v1146 v1147 => ?_
  refine Go.alu (pc := 1363) (ns := [(128 * (it % 2)), 1048584]) (w := (128 * (it % 2) + 1048584)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1364) (row := (32 * 0 + 16)) (col := (128 * (it % 2) + 8)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1149 v1150 v1151 v1152 => ?_
  refine Go.tcwait (pc := 1365) h rfl rfl (by first | rfl | omega) rfl ?_
  refine Go.any (pc := 1366) (ns := [v1145, v1144]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1153 _ => ?_
  refine Go.any (pc := 1367) (ns := [v1147, v1146]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1154 _ => ?_
  refine Go.any (pc := 1368) (ns := [v1150, v1149]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1155 _ => ?_
  refine Go.any (pc := 1369) (ns := [v1152, v1151]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1156 _ => ?_
  refine Go.stmat (pc := 1370) (f := fun q => 1024 + rowAt 4 q) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) (by omega)) rfl rfl rfl rfl (stmat_ok (by omega) (by omega)) (funext fun q => by omega) ?_
  refine Go.fence (pc := 1371) h rfl rfl (by first | rfl | omega) ?_
  refine Go.bar (pc := 1372) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.past (pc := 1373) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1374) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1375) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := ((1158, 0) :: (1157, 4294967295) :: (1126, X) :: (1125, Y) :: (1123, (128 * (it % 2))) :: (1117, (adr t.1 (8 * (it % 2)))) :: (5, (k.arg 1)) :: (14, 4) :: (17, 0) :: (1014, t.1) :: (1015, 0) :: (1029, 4398049132544) :: (1035, (adr t.1 (rowAt 4 (ln t)))) :: (1037, (adr t.1 ((rowAt 4 (ln t)) + 1024))) :: (1039, (adr t.1 ((rowAt 4 (ln t)) + 4096))) :: (1041, (adr t.1 ((rowAt 4 (ln t)) + 5120))) :: (1043, (pre k G)) :: (1045, it) :: (1050, G) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 1376) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 1377) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 1378) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1379) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1380) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1381) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1382) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.store (pc := 1383) (o := 0) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (Within.cast (within_out h hG hT (j := 0) (c := 0) (by decide) (by decide)) (by omega) (by omega)) (by omega) (by omega) (by omega) (by unfold smBytes; omega) (by decide) ?_
  refine Go.alu (pc := 1384) (ns := [X, 64]) (w := (X + 64)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1385) (ns := [(adr t.1 0), 2048]) (w := (adr t.1 2048)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.store (pc := 1386) (o := 2048) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (Within.cast (within_out h hG hT (j := 0) (c := 1) (by decide) (by decide)) (by omega) (by omega)) (by omega) (by omega) (by omega) (by unfold smBytes; omega) (by decide) ?_
  refine Go.commitG (pc := 1387) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 1388) (ns := [0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wbar (pc := 1389) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := ((1166, 0) :: (1126, X) :: (1125, Y) :: (1123, (128 * (it % 2))) :: (1117, (adr t.1 (8 * (it % 2)))) :: (5, (k.arg 1)) :: (14, 4) :: (17, 0) :: (1014, t.1) :: (1015, 0) :: (1029, 4398049132544) :: (1035, (adr t.1 (rowAt 4 (ln t)))) :: (1037, (adr t.1 ((rowAt 4 (ln t)) + 1024))) :: (1039, (adr t.1 ((rowAt 4 (ln t)) + 4096))) :: (1041, (adr t.1 ((rowAt 4 (ln t)) + 5120))) :: (1043, (pre k G)) :: (1045, it) :: (1050, G) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

theorem w3_1e (h : Setup k d) {m : Nat} {i G it μ ρ X Y W : Nat} {e : Prop} [Decidable e] (hE : e) (he : (if W = ln t then 1 else 0) = 1) (hW : W = Elected k t.1 (wp t)) (hw : t.2.val / 32 = 4) (hi : i = t.1.val + 148 * it) (hb : i < 2 ^ 30) (hG : Here k i G) (hT : TileAt k i G μ ρ X Y) (hm : m = 5 + 12 * (8 * it + 1))
    (cont : Go k d t n 1438 (m + 12) 4 ((1209, 0) :: (5, (k.arg 1)) :: (14, 4) :: (17, 0) :: (1014, t.1) :: (1015, 0) :: (1029, 4398049132544) :: (1035, (adr t.1 (rowAt 4 (ln t)))) :: (1037, (adr t.1 ((rowAt 4 (ln t)) + 1024))) :: (1039, (adr t.1 ((rowAt 4 (ln t)) + 4096))) :: (1041, (adr t.1 ((rowAt 4 (ln t)) + 5120))) :: (1043, (pre k G)) :: (1045, it) :: (1050, G) :: (1117, (adr t.1 (8 * (it % 2)))) :: (1123, (128 * (it % 2))) :: (1125, Y) :: (1126, X) :: cnts k) F) :
    Go k d t (n + 48) 1390 m 4 ((5, (k.arg 1)) :: (14, 4) :: (17, 0) :: (1014, t.1) :: (1015, 0) :: (1029, 4398049132544) :: (1035, (adr t.1 (rowAt 4 (ln t)))) :: (1037, (adr t.1 ((rowAt 4 (ln t)) + 1024))) :: (1039, (adr t.1 ((rowAt 4 (ln t)) + 4096))) :: (1041, (adr t.1 ((rowAt 4 (ln t)) + 5120))) :: (1043, (pre k G)) :: (1045, it) :: (1050, G) :: (1117, (adr t.1 (8 * (it % 2)))) :: (1123, (128 * (it % 2))) :: (1125, Y) :: (1126, X) :: (1166, 0) :: cnts k) (step3 k t.1 4 e (8 * it + 1) ++ F) := by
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
  refine Go.past (pc := 1390) (h.text t) rfl rfl rfl rfl ?_
  refine Go.waitRead (pc := 1391) h rfl rfl (by first | rfl | omega) ?_
  refine Go.fence (pc := 1392) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 1393) (ns := [0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1394) (ns := [8]) (w := 8) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1395) (ns := [128]) (w := 128) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.bar (pc := 1396) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.alu (pc := 1397) (ns := [(128 * (it % 2)), 16]) (w := (128 * (it % 2) + 16)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1398) (row := (32 * 0)) (col := (128 * (it % 2) + 16)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1171 v1172 v1173 v1174 => ?_
  refine Go.alu (pc := 1399) (ns := [(128 * (it % 2)), 1048592]) (w := (128 * (it % 2) + 1048592)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1400) (row := (32 * 0 + 16)) (col := (128 * (it % 2) + 16)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1176 v1177 v1178 v1179 => ?_
  refine Go.tcwait (pc := 1401) h rfl rfl (by first | rfl | omega) rfl ?_
  refine Go.any (pc := 1402) (ns := [v1172, v1171]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1180 _ => ?_
  refine Go.any (pc := 1403) (ns := [v1174, v1173]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1181 _ => ?_
  refine Go.any (pc := 1404) (ns := [v1177, v1176]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1182 _ => ?_
  refine Go.any (pc := 1405) (ns := [v1179, v1178]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1183 _ => ?_
  refine Go.stmat (pc := 1406) (f := fun q => 4096 + rowAt 4 q) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) (by omega)) rfl rfl rfl rfl (stmat_ok (by omega) (by omega)) (funext fun q => by omega) ?_
  refine Go.alu (pc := 1407) (ns := [(128 * (it % 2)), 24]) (w := (128 * (it % 2) + 24)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1408) (row := (32 * 0)) (col := (128 * (it % 2) + 24)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1185 v1186 v1187 v1188 => ?_
  refine Go.alu (pc := 1409) (ns := [(128 * (it % 2)), 1048600]) (w := (128 * (it % 2) + 1048600)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1410) (row := (32 * 0 + 16)) (col := (128 * (it % 2) + 24)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1190 v1191 v1192 v1193 => ?_
  refine Go.tcwait (pc := 1411) h rfl rfl (by first | rfl | omega) rfl ?_
  refine Go.any (pc := 1412) (ns := [v1186, v1185]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1194 _ => ?_
  refine Go.any (pc := 1413) (ns := [v1188, v1187]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1195 _ => ?_
  refine Go.sel (b' := ((1195, v1195) :: (1194, v1194) :: (1193, v1193) :: (1192, v1192) :: (1191, v1191) :: (1190, v1190) :: (1169, 128) :: (1168, 8) :: (1167, 0) :: (5, (k.arg 1)) :: (14, 4) :: (17, 0) :: (1014, t.1) :: (1015, 0) :: (1029, 4398049132544) :: (1035, (adr t.1 (rowAt 4 (ln t)))) :: (1037, (adr t.1 ((rowAt 4 (ln t)) + 1024))) :: (1039, (adr t.1 ((rowAt 4 (ln t)) + 4096))) :: (1041, (adr t.1 ((rowAt 4 (ln t)) + 5120))) :: (1043, (pre k G)) :: (1045, it) :: (1050, G) :: (1117, (adr t.1 (8 * (it % 2)))) :: (1123, (128 * (it % 2))) :: (1125, Y) :: (1126, X) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.any (pc := 1414) (ns := [v1191, v1190]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1196 _ => ?_
  refine Go.any (pc := 1415) (ns := [v1193, v1192]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1197 _ => ?_
  refine Go.stmat (pc := 1416) (f := fun q => 5120 + rowAt 4 q) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) (by omega)) rfl rfl rfl rfl (stmat_ok (by omega) (by omega)) (funext fun q => by omega) ?_
  refine Go.fence (pc := 1417) h rfl rfl (by first | rfl | omega) ?_
  refine Go.bar (pc := 1418) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.past (pc := 1419) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1420) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1421) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1422) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 1423) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 1424) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1425) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1426) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1427) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1428) (ns := [Y, 16]) (w := (Y + 16)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1429) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 1430) (ns := [(adr t.1 0), 4096]) (w := (adr t.1 4096)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.store (pc := 1431) (o := 4096) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (Within.cast (within_out h hG hT (j := 1) (c := 0) (by decide) (by decide)) (by omega) (by omega)) (by omega) (by omega) (by omega) (by unfold smBytes; omega) (by decide) ?_
  refine Go.alu (pc := 1432) (ns := [X, 64]) (w := (X + 64)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1433) (ns := [(adr t.1 0), 6144]) (w := (adr t.1 6144)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.store (pc := 1434) (o := 6144) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (Within.cast (within_out h hG hT (j := 1) (c := 1) (by decide) (by decide)) (by omega) (by omega)) (by omega) (by omega) (by omega) (by unfold smBytes; omega) (by decide) ?_
  refine Go.commitG (pc := 1435) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 1436) (ns := [0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wbar (pc := 1437) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := ((1209, 0) :: (5, (k.arg 1)) :: (14, 4) :: (17, 0) :: (1014, t.1) :: (1015, 0) :: (1029, 4398049132544) :: (1035, (adr t.1 (rowAt 4 (ln t)))) :: (1037, (adr t.1 ((rowAt 4 (ln t)) + 1024))) :: (1039, (adr t.1 ((rowAt 4 (ln t)) + 4096))) :: (1041, (adr t.1 ((rowAt 4 (ln t)) + 5120))) :: (1043, (pre k G)) :: (1045, it) :: (1050, G) :: (1117, (adr t.1 (8 * (it % 2)))) :: (1123, (128 * (it % 2))) :: (1125, Y) :: (1126, X) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

theorem w3_2e (h : Setup k d) {m : Nat} {i G it μ ρ X Y W : Nat} {e : Prop} [Decidable e] (hE : e) (he : (if W = ln t then 1 else 0) = 1) (hW : W = Elected k t.1 (wp t)) (hw : t.2.val / 32 = 4) (hi : i = t.1.val + 148 * it) (hb : i < 2 ^ 30) (hG : Here k i G) (hT : TileAt k i G μ ρ X Y) (hm : m = 5 + 12 * (8 * it + 2))
    (cont : Go k d t n 1485 (m + 12) 4 ((1251, 0) :: (5, (k.arg 1)) :: (14, 4) :: (17, 0) :: (1014, t.1) :: (1015, 0) :: (1029, 4398049132544) :: (1035, (adr t.1 (rowAt 4 (ln t)))) :: (1037, (adr t.1 ((rowAt 4 (ln t)) + 1024))) :: (1039, (adr t.1 ((rowAt 4 (ln t)) + 4096))) :: (1041, (adr t.1 ((rowAt 4 (ln t)) + 5120))) :: (1043, (pre k G)) :: (1045, it) :: (1050, G) :: (1117, (adr t.1 (8 * (it % 2)))) :: (1123, (128 * (it % 2))) :: (1125, Y) :: (1126, X) :: cnts k) F) :
    Go k d t (n + 47) 1438 m 4 ((5, (k.arg 1)) :: (14, 4) :: (17, 0) :: (1014, t.1) :: (1015, 0) :: (1029, 4398049132544) :: (1035, (adr t.1 (rowAt 4 (ln t)))) :: (1037, (adr t.1 ((rowAt 4 (ln t)) + 1024))) :: (1039, (adr t.1 ((rowAt 4 (ln t)) + 4096))) :: (1041, (adr t.1 ((rowAt 4 (ln t)) + 5120))) :: (1043, (pre k G)) :: (1045, it) :: (1050, G) :: (1117, (adr t.1 (8 * (it % 2)))) :: (1123, (128 * (it % 2))) :: (1125, Y) :: (1126, X) :: (1209, 0) :: cnts k) (step3 k t.1 4 e (8 * it + 2) ++ F) := by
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
  refine Go.past (pc := 1438) (h.text t) rfl rfl rfl rfl ?_
  refine Go.waitRead (pc := 1439) h rfl rfl (by first | rfl | omega) ?_
  refine Go.fence (pc := 1440) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 1441) (ns := [0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1442) (ns := [8]) (w := 8) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1443) (ns := [128]) (w := 128) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.bar (pc := 1444) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.alu (pc := 1445) (ns := [(128 * (it % 2)), 32]) (w := (128 * (it % 2) + 32)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1446) (row := (32 * 0)) (col := (128 * (it % 2) + 32)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1214 v1215 v1216 v1217 => ?_
  refine Go.alu (pc := 1447) (ns := [(128 * (it % 2)), 1048608]) (w := (128 * (it % 2) + 1048608)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1448) (row := (32 * 0 + 16)) (col := (128 * (it % 2) + 32)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1219 v1220 v1221 v1222 => ?_
  refine Go.tcwait (pc := 1449) h rfl rfl (by first | rfl | omega) rfl ?_
  refine Go.any (pc := 1450) (ns := [v1215, v1214]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1223 _ => ?_
  refine Go.any (pc := 1451) (ns := [v1217, v1216]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1224 _ => ?_
  refine Go.any (pc := 1452) (ns := [v1220, v1219]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1225 _ => ?_
  refine Go.any (pc := 1453) (ns := [v1222, v1221]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1226 _ => ?_
  refine Go.stmat (pc := 1454) (f := fun q => 0 + rowAt 4 q) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) (by omega)) rfl rfl rfl rfl (stmat_ok (by omega) (by omega)) (funext fun q => by omega) ?_
  refine Go.alu (pc := 1455) (ns := [(128 * (it % 2)), 40]) (w := (128 * (it % 2) + 40)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1456) (row := (32 * 0)) (col := (128 * (it % 2) + 40)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1228 v1229 v1230 v1231 => ?_
  refine Go.alu (pc := 1457) (ns := [(128 * (it % 2)), 1048616]) (w := (128 * (it % 2) + 1048616)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1458) (row := (32 * 0 + 16)) (col := (128 * (it % 2) + 40)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1233 v1234 v1235 v1236 => ?_
  refine Go.tcwait (pc := 1459) h rfl rfl (by first | rfl | omega) rfl ?_
  refine Go.any (pc := 1460) (ns := [v1229, v1228]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1237 _ => ?_
  refine Go.any (pc := 1461) (ns := [v1231, v1230]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1238 _ => ?_
  refine Go.sel (b' := ((1238, v1238) :: (1237, v1237) :: (1236, v1236) :: (1235, v1235) :: (1234, v1234) :: (1233, v1233) :: (1212, 128) :: (1211, 8) :: (1210, 0) :: (5, (k.arg 1)) :: (14, 4) :: (17, 0) :: (1014, t.1) :: (1015, 0) :: (1029, 4398049132544) :: (1035, (adr t.1 (rowAt 4 (ln t)))) :: (1037, (adr t.1 ((rowAt 4 (ln t)) + 1024))) :: (1039, (adr t.1 ((rowAt 4 (ln t)) + 4096))) :: (1041, (adr t.1 ((rowAt 4 (ln t)) + 5120))) :: (1043, (pre k G)) :: (1045, it) :: (1050, G) :: (1117, (adr t.1 (8 * (it % 2)))) :: (1123, (128 * (it % 2))) :: (1125, Y) :: (1126, X) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.any (pc := 1462) (ns := [v1234, v1233]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1239 _ => ?_
  refine Go.any (pc := 1463) (ns := [v1236, v1235]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1240 _ => ?_
  refine Go.stmat (pc := 1464) (f := fun q => 1024 + rowAt 4 q) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) (by omega)) rfl rfl rfl rfl (stmat_ok (by omega) (by omega)) (funext fun q => by omega) ?_
  refine Go.fence (pc := 1465) h rfl rfl (by first | rfl | omega) ?_
  refine Go.bar (pc := 1466) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.past (pc := 1467) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1468) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1469) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1470) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 1471) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 1472) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1473) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1474) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1475) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1476) (ns := [Y, 32]) (w := (Y + 32)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1477) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.store (pc := 1478) (o := 0) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (Within.cast (within_out h hG hT (j := 2) (c := 0) (by decide) (by decide)) (by omega) (by omega)) (by omega) (by omega) (by omega) (by unfold smBytes; omega) (by decide) ?_
  refine Go.alu (pc := 1479) (ns := [X, 64]) (w := (X + 64)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1480) (ns := [(adr t.1 0), 2048]) (w := (adr t.1 2048)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.store (pc := 1481) (o := 2048) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (Within.cast (within_out h hG hT (j := 2) (c := 1) (by decide) (by decide)) (by omega) (by omega)) (by omega) (by omega) (by omega) (by unfold smBytes; omega) (by decide) ?_
  refine Go.commitG (pc := 1482) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 1483) (ns := [0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wbar (pc := 1484) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := ((1251, 0) :: (5, (k.arg 1)) :: (14, 4) :: (17, 0) :: (1014, t.1) :: (1015, 0) :: (1029, 4398049132544) :: (1035, (adr t.1 (rowAt 4 (ln t)))) :: (1037, (adr t.1 ((rowAt 4 (ln t)) + 1024))) :: (1039, (adr t.1 ((rowAt 4 (ln t)) + 4096))) :: (1041, (adr t.1 ((rowAt 4 (ln t)) + 5120))) :: (1043, (pre k G)) :: (1045, it) :: (1050, G) :: (1117, (adr t.1 (8 * (it % 2)))) :: (1123, (128 * (it % 2))) :: (1125, Y) :: (1126, X) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

theorem w3_3e (h : Setup k d) {m : Nat} {i G it μ ρ X Y W : Nat} {e : Prop} [Decidable e] (hE : e) (he : (if W = ln t then 1 else 0) = 1) (hW : W = Elected k t.1 (wp t)) (hw : t.2.val / 32 = 4) (hi : i = t.1.val + 148 * it) (hb : i < 2 ^ 30) (hG : Here k i G) (hT : TileAt k i G μ ρ X Y) (hm : m = 5 + 12 * (8 * it + 3))
    (cont : Go k d t n 1533 (m + 12) 4 ((1294, 0) :: (5, (k.arg 1)) :: (14, 4) :: (17, 0) :: (1014, t.1) :: (1015, 0) :: (1029, 4398049132544) :: (1035, (adr t.1 (rowAt 4 (ln t)))) :: (1037, (adr t.1 ((rowAt 4 (ln t)) + 1024))) :: (1039, (adr t.1 ((rowAt 4 (ln t)) + 4096))) :: (1041, (adr t.1 ((rowAt 4 (ln t)) + 5120))) :: (1043, (pre k G)) :: (1045, it) :: (1050, G) :: (1117, (adr t.1 (8 * (it % 2)))) :: (1123, (128 * (it % 2))) :: (1125, Y) :: (1126, X) :: cnts k) F) :
    Go k d t (n + 48) 1485 m 4 ((5, (k.arg 1)) :: (14, 4) :: (17, 0) :: (1014, t.1) :: (1015, 0) :: (1029, 4398049132544) :: (1035, (adr t.1 (rowAt 4 (ln t)))) :: (1037, (adr t.1 ((rowAt 4 (ln t)) + 1024))) :: (1039, (adr t.1 ((rowAt 4 (ln t)) + 4096))) :: (1041, (adr t.1 ((rowAt 4 (ln t)) + 5120))) :: (1043, (pre k G)) :: (1045, it) :: (1050, G) :: (1117, (adr t.1 (8 * (it % 2)))) :: (1123, (128 * (it % 2))) :: (1125, Y) :: (1126, X) :: (1251, 0) :: cnts k) (step3 k t.1 4 e (8 * it + 3) ++ F) := by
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
  refine Go.past (pc := 1485) (h.text t) rfl rfl rfl rfl ?_
  refine Go.waitRead (pc := 1486) h rfl rfl (by first | rfl | omega) ?_
  refine Go.fence (pc := 1487) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 1488) (ns := [0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1489) (ns := [8]) (w := 8) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1490) (ns := [128]) (w := 128) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.bar (pc := 1491) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.alu (pc := 1492) (ns := [(128 * (it % 2)), 48]) (w := (128 * (it % 2) + 48)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1493) (row := (32 * 0)) (col := (128 * (it % 2) + 48)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1256 v1257 v1258 v1259 => ?_
  refine Go.alu (pc := 1494) (ns := [(128 * (it % 2)), 1048624]) (w := (128 * (it % 2) + 1048624)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1495) (row := (32 * 0 + 16)) (col := (128 * (it % 2) + 48)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1261 v1262 v1263 v1264 => ?_
  refine Go.tcwait (pc := 1496) h rfl rfl (by first | rfl | omega) rfl ?_
  refine Go.any (pc := 1497) (ns := [v1257, v1256]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1265 _ => ?_
  refine Go.any (pc := 1498) (ns := [v1259, v1258]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1266 _ => ?_
  refine Go.any (pc := 1499) (ns := [v1262, v1261]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1267 _ => ?_
  refine Go.any (pc := 1500) (ns := [v1264, v1263]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1268 _ => ?_
  refine Go.stmat (pc := 1501) (f := fun q => 4096 + rowAt 4 q) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) (by omega)) rfl rfl rfl rfl (stmat_ok (by omega) (by omega)) (funext fun q => by omega) ?_
  refine Go.alu (pc := 1502) (ns := [(128 * (it % 2)), 56]) (w := (128 * (it % 2) + 56)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1503) (row := (32 * 0)) (col := (128 * (it % 2) + 56)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1270 v1271 v1272 v1273 => ?_
  refine Go.alu (pc := 1504) (ns := [(128 * (it % 2)), 1048632]) (w := (128 * (it % 2) + 1048632)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1505) (row := (32 * 0 + 16)) (col := (128 * (it % 2) + 56)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1275 v1276 v1277 v1278 => ?_
  refine Go.tcwait (pc := 1506) h rfl rfl (by first | rfl | omega) rfl ?_
  refine Go.any (pc := 1507) (ns := [v1271, v1270]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1279 _ => ?_
  refine Go.any (pc := 1508) (ns := [v1273, v1272]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1280 _ => ?_
  refine Go.sel (b' := ((1280, v1280) :: (1279, v1279) :: (1278, v1278) :: (1277, v1277) :: (1276, v1276) :: (1275, v1275) :: (1254, 128) :: (1253, 8) :: (1252, 0) :: (5, (k.arg 1)) :: (14, 4) :: (17, 0) :: (1014, t.1) :: (1015, 0) :: (1029, 4398049132544) :: (1035, (adr t.1 (rowAt 4 (ln t)))) :: (1037, (adr t.1 ((rowAt 4 (ln t)) + 1024))) :: (1039, (adr t.1 ((rowAt 4 (ln t)) + 4096))) :: (1041, (adr t.1 ((rowAt 4 (ln t)) + 5120))) :: (1043, (pre k G)) :: (1045, it) :: (1050, G) :: (1117, (adr t.1 (8 * (it % 2)))) :: (1123, (128 * (it % 2))) :: (1125, Y) :: (1126, X) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.any (pc := 1509) (ns := [v1276, v1275]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1281 _ => ?_
  refine Go.any (pc := 1510) (ns := [v1278, v1277]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1282 _ => ?_
  refine Go.stmat (pc := 1511) (f := fun q => 5120 + rowAt 4 q) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) (by omega)) rfl rfl rfl rfl (stmat_ok (by omega) (by omega)) (funext fun q => by omega) ?_
  refine Go.fence (pc := 1512) h rfl rfl (by first | rfl | omega) ?_
  refine Go.bar (pc := 1513) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.past (pc := 1514) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1515) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1516) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1517) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 1518) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 1519) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1520) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1521) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1522) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1523) (ns := [Y, 48]) (w := (Y + 48)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1524) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 1525) (ns := [(adr t.1 0), 4096]) (w := (adr t.1 4096)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.store (pc := 1526) (o := 4096) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (Within.cast (within_out h hG hT (j := 3) (c := 0) (by decide) (by decide)) (by omega) (by omega)) (by omega) (by omega) (by omega) (by unfold smBytes; omega) (by decide) ?_
  refine Go.alu (pc := 1527) (ns := [X, 64]) (w := (X + 64)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1528) (ns := [(adr t.1 0), 6144]) (w := (adr t.1 6144)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.store (pc := 1529) (o := 6144) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (Within.cast (within_out h hG hT (j := 3) (c := 1) (by decide) (by decide)) (by omega) (by omega)) (by omega) (by omega) (by omega) (by unfold smBytes; omega) (by decide) ?_
  refine Go.commitG (pc := 1530) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 1531) (ns := [0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wbar (pc := 1532) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := ((1294, 0) :: (5, (k.arg 1)) :: (14, 4) :: (17, 0) :: (1014, t.1) :: (1015, 0) :: (1029, 4398049132544) :: (1035, (adr t.1 (rowAt 4 (ln t)))) :: (1037, (adr t.1 ((rowAt 4 (ln t)) + 1024))) :: (1039, (adr t.1 ((rowAt 4 (ln t)) + 4096))) :: (1041, (adr t.1 ((rowAt 4 (ln t)) + 5120))) :: (1043, (pre k G)) :: (1045, it) :: (1050, G) :: (1117, (adr t.1 (8 * (it % 2)))) :: (1123, (128 * (it % 2))) :: (1125, Y) :: (1126, X) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

end
end Lachesis.MoeGemm
