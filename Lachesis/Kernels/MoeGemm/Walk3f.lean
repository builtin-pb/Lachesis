import Kernels.MoeGemm.Walk

/-! # A round of a warp that stores

Written by `scripts/walk3.py`. -/

namespace Lachesis.MoeGemm
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {n : Nat} {F : List Entry}

theorem w3_4o (h : Setup k d) {m : Nat} {w : Nat} {i G it μ ρ X Y : Nat} {e : Prop} [Decidable e]  (hw : t.2.val / 32 = w) (hw5 : 4 < w ∧ w < 8) (hi : i = t.1.val + 148 * it) (hb : i < 2 ^ 30) (hG : Here k i G) (hT : TileAt k i G μ ρ X Y) (hm : m = 5 + 11 * (8 * it + 4))
    (cont : Go k d t n 1299 (m + 11) 4 [(1069, 1), (5, (k.arg 1)), (11, (k.arg 0)), (15, w), (18, (w - 4)), (785, t.1), (786, (2097152 * (w - 4))), (800, 4398049132544), (806, (adr t.1 (rowAt w (ln t)))), (808, (adr t.1 ((rowAt w (ln t)) + 1024))), (810, (adr t.1 ((rowAt w (ln t)) + 4096))), (812, (adr t.1 ((rowAt w (ln t)) + 5120))), (815, (pre k G)), (816, it), (821, G), (850, (adr t.1 (8 * (it % 2)))), (856, (128 * (it % 2) + 2097152 * (w - 4))), (858, Y), (859, X)] F) :
    Go k d t (n + 30) 1252 m 4 [(5, (k.arg 1)), (11, (k.arg 0)), (15, w), (18, (w - 4)), (785, t.1), (786, (2097152 * (w - 4))), (800, 4398049132544), (806, (adr t.1 (rowAt w (ln t)))), (808, (adr t.1 ((rowAt w (ln t)) + 1024))), (810, (adr t.1 ((rowAt w (ln t)) + 4096))), (812, (adr t.1 ((rowAt w (ln t)) + 5120))), (815, (pre k G)), (816, it), (821, G), (850, (adr t.1 (8 * (it % 2)))), (856, (128 * (it % 2) + 2097152 * (w - 4))), (858, Y), (859, X), (1027, 1)] (step3 k t.1 w e (8 * it + 4) ++ F) := by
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
  refine Go.taken (pc := 1252) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1255) (ns := [(w - 4), 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.alu (pc := 1256) (ns := [8]) (w := 8) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1257) (ns := [128]) (w := 128) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.bar8 (pc := 1258) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.alu (pc := 1259) (ns := [(128 * (it % 2) + 2097152 * (w - 4)), 64]) (w := (128 * (it % 2) + 2097152 * (w - 4) + 64)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1260) (row := (32 * (w - 4))) (col := (128 * (it % 2) + 64)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1032 v1033 v1034 v1035 => ?_
  refine Go.alu (pc := 1261) (ns := [(128 * (it % 2) + 2097152 * (w - 4)), 1048640]) (w := (128 * (it % 2) + 2097152 * (w - 4) + 1048640)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1262) (row := (32 * (w - 4) + 16)) (col := (128 * (it % 2) + 64)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1037 v1038 v1039 v1040 => ?_
  refine Go.tcwait (pc := 1263) h rfl rfl (by first | rfl | omega) rfl ?_
  refine Go.any (pc := 1264) (ns := [v1033, v1032]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1041 _ => ?_
  refine Go.any (pc := 1265) (ns := [v1035, v1034]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1042 _ => ?_
  refine Go.any (pc := 1266) (ns := [v1038, v1037]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1043 _ => ?_
  refine Go.any (pc := 1267) (ns := [v1040, v1039]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1044 _ => ?_
  refine Go.stmat (pc := 1268) (f := fun q => 0 + rowAt w q) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) (by omega)) rfl rfl rfl rfl (stmat_ok (by omega) (by omega)) (funext fun q => by omega) ?_
  refine Go.alu (pc := 1269) (ns := [(128 * (it % 2) + 2097152 * (w - 4)), 72]) (w := (128 * (it % 2) + 2097152 * (w - 4) + 72)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1270) (row := (32 * (w - 4))) (col := (128 * (it % 2) + 72)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1046 v1047 v1048 v1049 => ?_
  refine Go.alu (pc := 1271) (ns := [(128 * (it % 2) + 2097152 * (w - 4)), 1048648]) (w := (128 * (it % 2) + 2097152 * (w - 4) + 1048648)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1272) (row := (32 * (w - 4) + 16)) (col := (128 * (it % 2) + 72)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1051 v1052 v1053 v1054 => ?_
  refine Go.tcwait (pc := 1273) h rfl rfl (by first | rfl | omega) rfl ?_
  refine Go.any (pc := 1274) (ns := [v1047, v1046]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1055 _ => ?_
  refine Go.any (pc := 1275) (ns := [v1049, v1048]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1056 _ => ?_
  refine Go.any (pc := 1276) (ns := [v1052, v1051]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1057 _ => ?_
  refine Go.any (pc := 1277) (ns := [v1054, v1053]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1058 _ => ?_
  refine Go.sel (b' := [(1058, v1058), (1057, v1057), (1056, v1056), (1055, v1055), (1030, 128), (1029, 8), (1028, 1), (5, (k.arg 1)), (11, (k.arg 0)), (15, w), (18, (w - 4)), (785, t.1), (786, (2097152 * (w - 4))), (800, 4398049132544), (806, (adr t.1 (rowAt w (ln t)))), (808, (adr t.1 ((rowAt w (ln t)) + 1024))), (810, (adr t.1 ((rowAt w (ln t)) + 4096))), (812, (adr t.1 ((rowAt w (ln t)) + 5120))), (815, (pre k G)), (816, it), (821, G), (850, (adr t.1 (8 * (it % 2)))), (856, (128 * (it % 2) + 2097152 * (w - 4))), (858, Y), (859, X)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.stmat (pc := 1278) (f := fun q => 1024 + rowAt w q) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) (by omega)) rfl rfl rfl rfl (stmat_ok (by omega) (by omega)) (funext fun q => by omega) ?_
  refine Go.fence (pc := 1279) h rfl rfl (by first | rfl | omega) ?_
  refine Go.bar8 (pc := 1280) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.taken (pc := 1281) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1297) (ns := [(w - 4), 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.wbar (pc := 1298) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := [(1069, 1), (5, (k.arg 1)), (11, (k.arg 0)), (15, w), (18, (w - 4)), (785, t.1), (786, (2097152 * (w - 4))), (800, 4398049132544), (806, (adr t.1 (rowAt w (ln t)))), (808, (adr t.1 ((rowAt w (ln t)) + 1024))), (810, (adr t.1 ((rowAt w (ln t)) + 4096))), (812, (adr t.1 ((rowAt w (ln t)) + 5120))), (815, (pre k G)), (816, it), (821, G), (850, (adr t.1 (8 * (it % 2)))), (856, (128 * (it % 2) + 2097152 * (w - 4))), (858, Y), (859, X)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem w3_5o (h : Setup k d) {m : Nat} {w : Nat} {i G it μ ρ X Y : Nat} {e : Prop} [Decidable e]  (hw : t.2.val / 32 = w) (hw5 : 4 < w ∧ w < 8) (hi : i = t.1.val + 148 * it) (hb : i < 2 ^ 30) (hG : Here k i G) (hT : TileAt k i G μ ρ X Y) (hm : m = 5 + 11 * (8 * it + 5))
    (cont : Go k d t n 1347 (m + 11) 4 [(1112, 1), (5, (k.arg 1)), (11, (k.arg 0)), (15, w), (18, (w - 4)), (785, t.1), (786, (2097152 * (w - 4))), (800, 4398049132544), (806, (adr t.1 (rowAt w (ln t)))), (808, (adr t.1 ((rowAt w (ln t)) + 1024))), (810, (adr t.1 ((rowAt w (ln t)) + 4096))), (812, (adr t.1 ((rowAt w (ln t)) + 5120))), (815, (pre k G)), (816, it), (821, G), (850, (adr t.1 (8 * (it % 2)))), (856, (128 * (it % 2) + 2097152 * (w - 4))), (858, Y), (859, X)] F) :
    Go k d t (n + 30) 1299 m 4 [(5, (k.arg 1)), (11, (k.arg 0)), (15, w), (18, (w - 4)), (785, t.1), (786, (2097152 * (w - 4))), (800, 4398049132544), (806, (adr t.1 (rowAt w (ln t)))), (808, (adr t.1 ((rowAt w (ln t)) + 1024))), (810, (adr t.1 ((rowAt w (ln t)) + 4096))), (812, (adr t.1 ((rowAt w (ln t)) + 5120))), (815, (pre k G)), (816, it), (821, G), (850, (adr t.1 (8 * (it % 2)))), (856, (128 * (it % 2) + 2097152 * (w - 4))), (858, Y), (859, X), (1069, 1)] (step3 k t.1 w e (8 * it + 5) ++ F) := by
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
  refine Go.taken (pc := 1299) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1302) (ns := [(w - 4), 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.alu (pc := 1303) (ns := [8]) (w := 8) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1304) (ns := [128]) (w := 128) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.bar8 (pc := 1305) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.alu (pc := 1306) (ns := [(128 * (it % 2) + 2097152 * (w - 4)), 80]) (w := (128 * (it % 2) + 2097152 * (w - 4) + 80)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1307) (row := (32 * (w - 4))) (col := (128 * (it % 2) + 80)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1074 v1075 v1076 v1077 => ?_
  refine Go.alu (pc := 1308) (ns := [(128 * (it % 2) + 2097152 * (w - 4)), 1048656]) (w := (128 * (it % 2) + 2097152 * (w - 4) + 1048656)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1309) (row := (32 * (w - 4) + 16)) (col := (128 * (it % 2) + 80)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1079 v1080 v1081 v1082 => ?_
  refine Go.tcwait (pc := 1310) h rfl rfl (by first | rfl | omega) rfl ?_
  refine Go.any (pc := 1311) (ns := [v1075, v1074]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1083 _ => ?_
  refine Go.any (pc := 1312) (ns := [v1077, v1076]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1084 _ => ?_
  refine Go.any (pc := 1313) (ns := [v1080, v1079]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1085 _ => ?_
  refine Go.any (pc := 1314) (ns := [v1082, v1081]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1086 _ => ?_
  refine Go.stmat (pc := 1315) (f := fun q => 4096 + rowAt w q) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) (by omega)) rfl rfl rfl rfl (stmat_ok (by omega) (by omega)) (funext fun q => by omega) ?_
  refine Go.alu (pc := 1316) (ns := [(128 * (it % 2) + 2097152 * (w - 4)), 88]) (w := (128 * (it % 2) + 2097152 * (w - 4) + 88)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1317) (row := (32 * (w - 4))) (col := (128 * (it % 2) + 88)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1088 v1089 v1090 v1091 => ?_
  refine Go.alu (pc := 1318) (ns := [(128 * (it % 2) + 2097152 * (w - 4)), 1048664]) (w := (128 * (it % 2) + 2097152 * (w - 4) + 1048664)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1319) (row := (32 * (w - 4) + 16)) (col := (128 * (it % 2) + 88)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1093 v1094 v1095 v1096 => ?_
  refine Go.tcwait (pc := 1320) h rfl rfl (by first | rfl | omega) rfl ?_
  refine Go.any (pc := 1321) (ns := [v1089, v1088]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1097 _ => ?_
  refine Go.any (pc := 1322) (ns := [v1091, v1090]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1098 _ => ?_
  refine Go.any (pc := 1323) (ns := [v1094, v1093]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1099 _ => ?_
  refine Go.any (pc := 1324) (ns := [v1096, v1095]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1100 _ => ?_
  refine Go.sel (b' := [(1100, v1100), (1099, v1099), (1098, v1098), (1097, v1097), (1072, 128), (1071, 8), (1070, 1), (5, (k.arg 1)), (11, (k.arg 0)), (15, w), (18, (w - 4)), (785, t.1), (786, (2097152 * (w - 4))), (800, 4398049132544), (806, (adr t.1 (rowAt w (ln t)))), (808, (adr t.1 ((rowAt w (ln t)) + 1024))), (810, (adr t.1 ((rowAt w (ln t)) + 4096))), (812, (adr t.1 ((rowAt w (ln t)) + 5120))), (815, (pre k G)), (816, it), (821, G), (850, (adr t.1 (8 * (it % 2)))), (856, (128 * (it % 2) + 2097152 * (w - 4))), (858, Y), (859, X)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.stmat (pc := 1325) (f := fun q => 5120 + rowAt w q) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) (by omega)) rfl rfl rfl rfl (stmat_ok (by omega) (by omega)) (funext fun q => by omega) ?_
  refine Go.fence (pc := 1326) h rfl rfl (by first | rfl | omega) ?_
  refine Go.bar8 (pc := 1327) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.taken (pc := 1328) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1345) (ns := [(w - 4), 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.wbar (pc := 1346) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := [(1112, 1), (5, (k.arg 1)), (11, (k.arg 0)), (15, w), (18, (w - 4)), (785, t.1), (786, (2097152 * (w - 4))), (800, 4398049132544), (806, (adr t.1 (rowAt w (ln t)))), (808, (adr t.1 ((rowAt w (ln t)) + 1024))), (810, (adr t.1 ((rowAt w (ln t)) + 4096))), (812, (adr t.1 ((rowAt w (ln t)) + 5120))), (815, (pre k G)), (816, it), (821, G), (850, (adr t.1 (8 * (it % 2)))), (856, (128 * (it % 2) + 2097152 * (w - 4))), (858, Y), (859, X)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem w3_6o (h : Setup k d) {m : Nat} {w : Nat} {i G it μ ρ X Y : Nat} {e : Prop} [Decidable e]  (hw : t.2.val / 32 = w) (hw5 : 4 < w ∧ w < 8) (hi : i = t.1.val + 148 * it) (hb : i < 2 ^ 30) (hG : Here k i G) (hT : TileAt k i G μ ρ X Y) (hm : m = 5 + 11 * (8 * it + 6))
    (cont : Go k d t n 1394 (m + 11) 4 [(1154, 1), (5, (k.arg 1)), (11, (k.arg 0)), (15, w), (18, (w - 4)), (785, t.1), (786, (2097152 * (w - 4))), (800, 4398049132544), (806, (adr t.1 (rowAt w (ln t)))), (808, (adr t.1 ((rowAt w (ln t)) + 1024))), (810, (adr t.1 ((rowAt w (ln t)) + 4096))), (812, (adr t.1 ((rowAt w (ln t)) + 5120))), (815, (pre k G)), (816, it), (821, G), (850, (adr t.1 (8 * (it % 2)))), (856, (128 * (it % 2) + 2097152 * (w - 4))), (858, Y), (859, X)] F) :
    Go k d t (n + 30) 1347 m 4 [(5, (k.arg 1)), (11, (k.arg 0)), (15, w), (18, (w - 4)), (785, t.1), (786, (2097152 * (w - 4))), (800, 4398049132544), (806, (adr t.1 (rowAt w (ln t)))), (808, (adr t.1 ((rowAt w (ln t)) + 1024))), (810, (adr t.1 ((rowAt w (ln t)) + 4096))), (812, (adr t.1 ((rowAt w (ln t)) + 5120))), (815, (pre k G)), (816, it), (821, G), (850, (adr t.1 (8 * (it % 2)))), (856, (128 * (it % 2) + 2097152 * (w - 4))), (858, Y), (859, X), (1112, 1)] (step3 k t.1 w e (8 * it + 6) ++ F) := by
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
  refine Go.taken (pc := 1347) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1350) (ns := [(w - 4), 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.alu (pc := 1351) (ns := [8]) (w := 8) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1352) (ns := [128]) (w := 128) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.bar8 (pc := 1353) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.alu (pc := 1354) (ns := [(128 * (it % 2) + 2097152 * (w - 4)), 96]) (w := (128 * (it % 2) + 2097152 * (w - 4) + 96)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1355) (row := (32 * (w - 4))) (col := (128 * (it % 2) + 96)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1117 v1118 v1119 v1120 => ?_
  refine Go.alu (pc := 1356) (ns := [(128 * (it % 2) + 2097152 * (w - 4)), 1048672]) (w := (128 * (it % 2) + 2097152 * (w - 4) + 1048672)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1357) (row := (32 * (w - 4) + 16)) (col := (128 * (it % 2) + 96)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1122 v1123 v1124 v1125 => ?_
  refine Go.tcwait (pc := 1358) h rfl rfl (by first | rfl | omega) rfl ?_
  refine Go.any (pc := 1359) (ns := [v1118, v1117]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1126 _ => ?_
  refine Go.any (pc := 1360) (ns := [v1120, v1119]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1127 _ => ?_
  refine Go.any (pc := 1361) (ns := [v1123, v1122]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1128 _ => ?_
  refine Go.any (pc := 1362) (ns := [v1125, v1124]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1129 _ => ?_
  refine Go.stmat (pc := 1363) (f := fun q => 0 + rowAt w q) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) (by omega)) rfl rfl rfl rfl (stmat_ok (by omega) (by omega)) (funext fun q => by omega) ?_
  refine Go.alu (pc := 1364) (ns := [(128 * (it % 2) + 2097152 * (w - 4)), 104]) (w := (128 * (it % 2) + 2097152 * (w - 4) + 104)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1365) (row := (32 * (w - 4))) (col := (128 * (it % 2) + 104)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1131 v1132 v1133 v1134 => ?_
  refine Go.alu (pc := 1366) (ns := [(128 * (it % 2) + 2097152 * (w - 4)), 1048680]) (w := (128 * (it % 2) + 2097152 * (w - 4) + 1048680)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1367) (row := (32 * (w - 4) + 16)) (col := (128 * (it % 2) + 104)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1136 v1137 v1138 v1139 => ?_
  refine Go.tcwait (pc := 1368) h rfl rfl (by first | rfl | omega) rfl ?_
  refine Go.any (pc := 1369) (ns := [v1132, v1131]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1140 _ => ?_
  refine Go.any (pc := 1370) (ns := [v1134, v1133]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1141 _ => ?_
  refine Go.any (pc := 1371) (ns := [v1137, v1136]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1142 _ => ?_
  refine Go.any (pc := 1372) (ns := [v1139, v1138]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1143 _ => ?_
  refine Go.sel (b' := [(1143, v1143), (1142, v1142), (1141, v1141), (1140, v1140), (1115, 128), (1114, 8), (1113, 1), (5, (k.arg 1)), (11, (k.arg 0)), (15, w), (18, (w - 4)), (785, t.1), (786, (2097152 * (w - 4))), (800, 4398049132544), (806, (adr t.1 (rowAt w (ln t)))), (808, (adr t.1 ((rowAt w (ln t)) + 1024))), (810, (adr t.1 ((rowAt w (ln t)) + 4096))), (812, (adr t.1 ((rowAt w (ln t)) + 5120))), (815, (pre k G)), (816, it), (821, G), (850, (adr t.1 (8 * (it % 2)))), (856, (128 * (it % 2) + 2097152 * (w - 4))), (858, Y), (859, X)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.stmat (pc := 1373) (f := fun q => 1024 + rowAt w q) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) (by omega)) rfl rfl rfl rfl (stmat_ok (by omega) (by omega)) (funext fun q => by omega) ?_
  refine Go.fence (pc := 1374) h rfl rfl (by first | rfl | omega) ?_
  refine Go.bar8 (pc := 1375) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.taken (pc := 1376) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1392) (ns := [(w - 4), 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.wbar (pc := 1393) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := [(1154, 1), (5, (k.arg 1)), (11, (k.arg 0)), (15, w), (18, (w - 4)), (785, t.1), (786, (2097152 * (w - 4))), (800, 4398049132544), (806, (adr t.1 (rowAt w (ln t)))), (808, (adr t.1 ((rowAt w (ln t)) + 1024))), (810, (adr t.1 ((rowAt w (ln t)) + 4096))), (812, (adr t.1 ((rowAt w (ln t)) + 5120))), (815, (pre k G)), (816, it), (821, G), (850, (adr t.1 (8 * (it % 2)))), (856, (128 * (it % 2) + 2097152 * (w - 4))), (858, Y), (859, X)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem w3_7o (h : Setup k d) {m : Nat} {w : Nat} {i G it μ ρ X Y : Nat} {e : Prop} [Decidable e]  (hw : t.2.val / 32 = w) (hw5 : 4 < w ∧ w < 8) (hi : i = t.1.val + 148 * it) (hb : i < 2 ^ 30) (hG : Here k i G) (hT : TileAt k i G μ ρ X Y) (hm : m = 5 + 11 * (8 * it + 7))
    (cont : Go k d t n 1446 (m + 11) 4 [(5, (k.arg 1)), (11, (k.arg 0)), (15, w), (18, (w - 4)), (785, t.1), (786, (2097152 * (w - 4))), (800, 4398049132544), (806, (adr t.1 (rowAt w (ln t)))), (808, (adr t.1 ((rowAt w (ln t)) + 1024))), (810, (adr t.1 ((rowAt w (ln t)) + 4096))), (812, (adr t.1 ((rowAt w (ln t)) + 5120))), (815, (pre k G)), (816, it), (821, G)] F) :
    Go k d t (n + 34) 1394 m 4 [(5, (k.arg 1)), (11, (k.arg 0)), (15, w), (18, (w - 4)), (785, t.1), (786, (2097152 * (w - 4))), (800, 4398049132544), (806, (adr t.1 (rowAt w (ln t)))), (808, (adr t.1 ((rowAt w (ln t)) + 1024))), (810, (adr t.1 ((rowAt w (ln t)) + 4096))), (812, (adr t.1 ((rowAt w (ln t)) + 5120))), (815, (pre k G)), (816, it), (821, G), (850, (adr t.1 (8 * (it % 2)))), (856, (128 * (it % 2) + 2097152 * (w - 4))), (858, Y), (859, X), (1154, 1)] (step3 k t.1 w e (8 * it + 7) ++ F) := by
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
  refine Go.taken (pc := 1394) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1397) (ns := [(adr t.1 (8 * (it % 2))), 213200]) (w := (adr t.1 (8 * (it % 2) + 213200))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 1398) (ns := [(w - 4), 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.alu (pc := 1399) (ns := [8]) (w := 8) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1400) (ns := [128]) (w := 128) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.bar8 (pc := 1401) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.alu (pc := 1402) (ns := [(128 * (it % 2) + 2097152 * (w - 4)), 112]) (w := (128 * (it % 2) + 2097152 * (w - 4) + 112)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1403) (row := (32 * (w - 4))) (col := (128 * (it % 2) + 112)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1160 v1161 v1162 v1163 => ?_
  refine Go.alu (pc := 1404) (ns := [(128 * (it % 2) + 2097152 * (w - 4)), 1048688]) (w := (128 * (it % 2) + 2097152 * (w - 4) + 1048688)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1405) (row := (32 * (w - 4) + 16)) (col := (128 * (it % 2) + 112)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1165 v1166 v1167 v1168 => ?_
  refine Go.tcwait (pc := 1406) h rfl rfl (by first | rfl | omega) rfl ?_
  refine Go.any (pc := 1407) (ns := [v1161, v1160]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1169 _ => ?_
  refine Go.any (pc := 1408) (ns := [v1163, v1162]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1170 _ => ?_
  refine Go.any (pc := 1409) (ns := [v1166, v1165]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1171 _ => ?_
  refine Go.any (pc := 1410) (ns := [v1168, v1167]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1172 _ => ?_
  refine Go.stmat (pc := 1411) (f := fun q => 4096 + rowAt w q) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) (by omega)) rfl rfl rfl rfl (stmat_ok (by omega) (by omega)) (funext fun q => by omega) ?_
  refine Go.alu (pc := 1412) (ns := [(128 * (it % 2) + 2097152 * (w - 4)), 120]) (w := (128 * (it % 2) + 2097152 * (w - 4) + 120)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1413) (row := (32 * (w - 4))) (col := (128 * (it % 2) + 120)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1174 v1175 v1176 v1177 => ?_
  refine Go.alu (pc := 1414) (ns := [(128 * (it % 2) + 2097152 * (w - 4)), 1048696]) (w := (128 * (it % 2) + 2097152 * (w - 4) + 1048696)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1415) (row := (32 * (w - 4) + 16)) (col := (128 * (it % 2) + 120)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1179 v1180 v1181 v1182 => ?_
  refine Go.tcwait (pc := 1416) h rfl rfl (by first | rfl | omega) rfl ?_
  refine Go.fence (pc := 1417) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 1418) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 1419) (v := (adr t.1 (8 * (it % 2) + 213200))) (v' := (adr (ld t.1) (8 * (it % 2) + 213200))) h rfl rfl rfl rfl (mapaLead h (by omega)) ?_
  refine Go.sel (b' := [(1184, (adr (ld t.1) (8 * (it % 2) + 213200))), (1182, v1182), (1181, v1181), (1180, v1180), (1179, v1179), (1177, v1177), (1176, v1176), (1175, v1175), (1174, v1174), (1158, 128), (1157, 8), (1156, 1), (5, (k.arg 1)), (11, (k.arg 0)), (15, w), (18, (w - 4)), (785, t.1), (786, (2097152 * (w - 4))), (800, 4398049132544), (806, (adr t.1 (rowAt w (ln t)))), (808, (adr t.1 ((rowAt w (ln t)) + 1024))), (810, (adr t.1 ((rowAt w (ln t)) + 4096))), (812, (adr t.1 ((rowAt w (ln t)) + 5120))), (815, (pre k G)), (816, it), (821, G), (858, Y), (859, X)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.arrive (pc := 1420) (c := (ld t.1)) (o := (8 * (it % 2) + 213200)) (tx := 0) h rfl rfl (by first | rfl | omega) (.inr ⟨rfl, ld_ld _⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v1185 => ?_
  refine Go.any (pc := 1421) (ns := [v1175, v1174]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1186 _ => ?_
  refine Go.any (pc := 1422) (ns := [v1177, v1176]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1187 _ => ?_
  refine Go.any (pc := 1423) (ns := [v1180, v1179]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1188 _ => ?_
  refine Go.any (pc := 1424) (ns := [v1182, v1181]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1189 _ => ?_
  refine Go.stmat (pc := 1425) (f := fun q => 5120 + rowAt w q) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) (by omega)) rfl rfl rfl rfl (stmat_ok (by omega) (by omega)) (funext fun q => by omega) ?_
  refine Go.fence (pc := 1426) h rfl rfl (by first | rfl | omega) ?_
  refine Go.bar8 (pc := 1427) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.taken (pc := 1428) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.wbar (pc := 1445) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := [(5, (k.arg 1)), (11, (k.arg 0)), (15, w), (18, (w - 4)), (785, t.1), (786, (2097152 * (w - 4))), (800, 4398049132544), (806, (adr t.1 (rowAt w (ln t)))), (808, (adr t.1 ((rowAt w (ln t)) + 1024))), (810, (adr t.1 ((rowAt w (ln t)) + 4096))), (812, (adr t.1 ((rowAt w (ln t)) + 5120))), (815, (pre k G)), (816, it), (821, G)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

end
end Lachesis.MoeGemm
