import Kernels.MoeGemmSecond.Walk

/-! # A round of a warp that stores

Written by `scripts/walk3.py`. -/

namespace Lachesis.MoeGemmSecond
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {n : Nat} {F : List Entry}

theorem w3_0e (h : Setup k d) {m : Nat} {i G it μ ρ ω X Y W : Nat} {e : Prop} [Decidable e] (hE : e) (he : (if W = ln t then 1 else 0) = 1) (hW : W = Elected k t.1 (wp t)) (hw : t.2.val / 32 = 4) (hi : i = t.1.val + 148 * it) (hb : i < 2 ^ 30) (hG : Here k i G) (hT : TileAt k i G μ ρ ω X Y) (hm : m = 5 + 12 * (8 * it + 0))
    (cont : Go k d t n 1185 (m + 12) 4 [(952, 0), (912, X), (911, Y), (909, (128 * (it % 2))), (903, (adr t.1 (8 * (it % 2)))), (5, (k.arg 1)), (11, (k.arg 0)), (15, 4), (18, 0), (839, t.1), (840, 0), (854, 4398049132544), (860, (adr t.1 (rowAt 4 (ln t)))), (862, (adr t.1 ((rowAt 4 (ln t)) + 1024))), (864, (adr t.1 ((rowAt 4 (ln t)) + 4096))), (866, (adr t.1 ((rowAt 4 (ln t)) + 5120))), (869, (pre k G)), (870, it), (875, G)] F) :
    Go k d t (n + 62) 1123 m 4 [(5, (k.arg 1)), (11, (k.arg 0)), (15, 4), (18, 0), (839, t.1), (840, 0), (854, 4398049132544), (860, (adr t.1 (rowAt 4 (ln t)))), (862, (adr t.1 ((rowAt 4 (ln t)) + 1024))), (864, (adr t.1 ((rowAt 4 (ln t)) + 4096))), (866, (adr t.1 ((rowAt 4 (ln t)) + 5120))), (869, (pre k G)), (870, it), (875, G), (893, ((ρ % (16 * μ) / ω))), (896, ((ρ / (16 * μ) * 16 + ρ % (16 * μ) % ω)))] (step3 k t.1 4 e (8 * it + 0) ++ F) := by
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
  refine Go.alu (pc := 1123) (ns := [0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1124) (ns := [it, 1]) (w := (it / 2)) (h.text t) rfl rfl rfl rfl rfl ((a_shr_div (P := 2) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1125) (ns := [(it / 2), 1]) (w := (it / 2 % 2)) (h.text t) rfl rfl rfl rfl rfl ((a_low (k := 1) rfl (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1126) (ns := [it, 3]) (w := (8 * it)) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1127) (ns := [(8 * it), 8]) (w := (8 * (it % 2))) (h.text t) rfl rfl rfl rfl rfl ((a_bit (k := 3) rfl (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1128) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 1129) (ns := [(adr t.1 0), (8 * (it % 2))]) (w := (adr t.1 (8 * (it % 2)))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 1130) (ns := [(adr t.1 (8 * (it % 2))), 213184]) (w := (adr t.1 (8 * (it % 2) + 213184))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 1131) (ns := [10000000]) (w := 10000000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 1132) (o := (8 * (it % 2) + 213184)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.fence (pc := 1133) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 1134) (ns := [it, 7]) (w := (128 * it)) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 128) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1135) (ns := [(128 * it), 128]) (w := (128 * (it % 2))) (h.text t) rfl rfl rfl rfl rfl ((a_bit (k := 7) rfl (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1136) (ns := [(128 * (it % 2)), 0]) (w := (128 * (it % 2))) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1137) (ns := [((ρ % (16 * μ) / ω)), 7]) (w := (128 * (ρ % (16 * μ) / ω))) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 128) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1138) (ns := [G, (k.arg 1), (128 * (ρ % (16 * μ) / ω))]) (w := Y) (h.text t) rfl rfl rfl rfl rfl ((a_mad ..).trans (by omega)) ?_
  refine Go.alu (pc := 1139) (ns := [((ρ / (16 * μ) * 16 + ρ % (16 * μ) % ω)), 7]) (w := X) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 128) (by decide)).trans (by omega)) ?_
  refine Go.past (pc := 1140) (h.text t) rfl rfl rfl rfl ?_
  refine Go.waitRead (pc := 1141) h rfl rfl (by first | rfl | omega) ?_
  refine Go.fence (pc := 1142) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 1143) (ns := [0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1144) (ns := [8]) (w := 8) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1145) (ns := [128]) (w := 128) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.bar8 (pc := 1146) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.sel (b' := [(915, 128), (914, 8), (913, 0), (912, X), (911, Y), (909, (128 * (it % 2))), (903, (adr t.1 (8 * (it % 2)))), (5, (k.arg 1)), (11, (k.arg 0)), (15, 4), (18, 0), (839, t.1), (840, 0), (854, 4398049132544), (860, (adr t.1 (rowAt 4 (ln t)))), (862, (adr t.1 ((rowAt 4 (ln t)) + 1024))), (864, (adr t.1 ((rowAt 4 (ln t)) + 4096))), (866, (adr t.1 ((rowAt 4 (ln t)) + 5120))), (869, (pre k G)), (870, it), (875, G)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.tcld (pc := 1147) (row := (32 * 0)) (col := (128 * (it % 2))) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v916 v917 v918 v919 => ?_
  refine Go.alu (pc := 1148) (ns := [(128 * (it % 2)), 1048576]) (w := (128 * (it % 2) + 1048576)) (h.text t) rfl rfl rfl rfl rfl (aOr20 (z := 0) (w := (128 * (it % 2))) (by omega) (by omega) (by omega)) ?_
  refine Go.tcld (pc := 1149) (row := (32 * 0 + 16)) (col := (128 * (it % 2))) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v921 v922 v923 v924 => ?_
  refine Go.tcwait (pc := 1150) h rfl rfl (by first | rfl | omega) rfl ?_
  refine Go.any (pc := 1151) (ns := [v917, v916]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v925 _ => ?_
  refine Go.any (pc := 1152) (ns := [v919, v918]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v926 _ => ?_
  refine Go.any (pc := 1153) (ns := [v922, v921]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v927 _ => ?_
  refine Go.any (pc := 1154) (ns := [v924, v923]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v928 _ => ?_
  refine Go.stmat (pc := 1155) (f := fun q => 0 + rowAt 4 q) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) (by omega)) rfl rfl rfl rfl (stmat_ok (by omega) (by omega)) (funext fun q => by omega) ?_
  refine Go.alu (pc := 1156) (ns := [(128 * (it % 2)), 8]) (w := (128 * (it % 2) + 8)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1157) (row := (32 * 0)) (col := (128 * (it % 2) + 8)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v930 v931 v932 v933 => ?_
  refine Go.alu (pc := 1158) (ns := [(128 * (it % 2)), 1048584]) (w := (128 * (it % 2) + 1048584)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1159) (row := (32 * 0 + 16)) (col := (128 * (it % 2) + 8)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v935 v936 v937 v938 => ?_
  refine Go.tcwait (pc := 1160) h rfl rfl (by first | rfl | omega) rfl ?_
  refine Go.any (pc := 1161) (ns := [v931, v930]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v939 _ => ?_
  refine Go.any (pc := 1162) (ns := [v933, v932]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v940 _ => ?_
  refine Go.any (pc := 1163) (ns := [v936, v935]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v941 _ => ?_
  refine Go.any (pc := 1164) (ns := [v938, v937]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v942 _ => ?_
  refine Go.stmat (pc := 1165) (f := fun q => 1024 + rowAt 4 q) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) (by omega)) rfl rfl rfl rfl (stmat_ok (by omega) (by omega)) (funext fun q => by omega) ?_
  refine Go.fence (pc := 1166) h rfl rfl (by first | rfl | omega) ?_
  refine Go.bar8 (pc := 1167) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.past (pc := 1168) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1169) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1170) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(944, 0), (943, 4294967295), (912, X), (911, Y), (909, (128 * (it % 2))), (903, (adr t.1 (8 * (it % 2)))), (5, (k.arg 1)), (11, (k.arg 0)), (15, 4), (18, 0), (839, t.1), (840, 0), (854, 4398049132544), (860, (adr t.1 (rowAt 4 (ln t)))), (862, (adr t.1 ((rowAt 4 (ln t)) + 1024))), (864, (adr t.1 ((rowAt 4 (ln t)) + 4096))), (866, (adr t.1 ((rowAt 4 (ln t)) + 5120))), (869, (pre k G)), (870, it), (875, G)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 1171) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 1172) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 1173) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1174) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1175) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1176) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1177) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.store (pc := 1178) (o := 0) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (Within.cast (within_out h hG hT (j := 0) (c := 0) (by decide) (by decide)) (by omega) (by omega)) (by omega) (by omega) (by omega) (by unfold smBytes; omega) (by decide) ?_
  refine Go.alu (pc := 1179) (ns := [X, 64]) (w := (X + 64)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1180) (ns := [(adr t.1 0), 2048]) (w := (adr t.1 2048)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.store (pc := 1181) (o := 2048) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (Within.cast (within_out h hG hT (j := 0) (c := 1) (by decide) (by decide)) (by omega) (by omega)) (by omega) (by omega) (by omega) (by unfold smBytes; omega) (by decide) ?_
  refine Go.commitG (pc := 1182) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 1183) (ns := [0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wbar (pc := 1184) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := [(952, 0), (912, X), (911, Y), (909, (128 * (it % 2))), (903, (adr t.1 (8 * (it % 2)))), (5, (k.arg 1)), (11, (k.arg 0)), (15, 4), (18, 0), (839, t.1), (840, 0), (854, 4398049132544), (860, (adr t.1 (rowAt 4 (ln t)))), (862, (adr t.1 ((rowAt 4 (ln t)) + 1024))), (864, (adr t.1 ((rowAt 4 (ln t)) + 4096))), (866, (adr t.1 ((rowAt 4 (ln t)) + 5120))), (869, (pre k G)), (870, it), (875, G)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem w3_1e (h : Setup k d) {m : Nat} {i G it μ ρ ω X Y W : Nat} {e : Prop} [Decidable e] (hE : e) (he : (if W = ln t then 1 else 0) = 1) (hW : W = Elected k t.1 (wp t)) (hw : t.2.val / 32 = 4) (hi : i = t.1.val + 148 * it) (hb : i < 2 ^ 30) (hG : Here k i G) (hT : TileAt k i G μ ρ ω X Y) (hm : m = 5 + 12 * (8 * it + 1))
    (cont : Go k d t n 1233 (m + 12) 4 [(995, 0), (5, (k.arg 1)), (11, (k.arg 0)), (15, 4), (18, 0), (839, t.1), (840, 0), (854, 4398049132544), (860, (adr t.1 (rowAt 4 (ln t)))), (862, (adr t.1 ((rowAt 4 (ln t)) + 1024))), (864, (adr t.1 ((rowAt 4 (ln t)) + 4096))), (866, (adr t.1 ((rowAt 4 (ln t)) + 5120))), (869, (pre k G)), (870, it), (875, G), (903, (adr t.1 (8 * (it % 2)))), (909, (128 * (it % 2))), (911, Y), (912, X)] F) :
    Go k d t (n + 48) 1185 m 4 [(5, (k.arg 1)), (11, (k.arg 0)), (15, 4), (18, 0), (839, t.1), (840, 0), (854, 4398049132544), (860, (adr t.1 (rowAt 4 (ln t)))), (862, (adr t.1 ((rowAt 4 (ln t)) + 1024))), (864, (adr t.1 ((rowAt 4 (ln t)) + 4096))), (866, (adr t.1 ((rowAt 4 (ln t)) + 5120))), (869, (pre k G)), (870, it), (875, G), (903, (adr t.1 (8 * (it % 2)))), (909, (128 * (it % 2))), (911, Y), (912, X), (952, 0)] (step3 k t.1 4 e (8 * it + 1) ++ F) := by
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
  refine Go.past (pc := 1185) (h.text t) rfl rfl rfl rfl ?_
  refine Go.waitRead (pc := 1186) h rfl rfl (by first | rfl | omega) ?_
  refine Go.fence (pc := 1187) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 1188) (ns := [0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1189) (ns := [8]) (w := 8) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1190) (ns := [128]) (w := 128) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.bar8 (pc := 1191) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.alu (pc := 1192) (ns := [(128 * (it % 2)), 16]) (w := (128 * (it % 2) + 16)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1193) (row := (32 * 0)) (col := (128 * (it % 2) + 16)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v957 v958 v959 v960 => ?_
  refine Go.alu (pc := 1194) (ns := [(128 * (it % 2)), 1048592]) (w := (128 * (it % 2) + 1048592)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1195) (row := (32 * 0 + 16)) (col := (128 * (it % 2) + 16)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v962 v963 v964 v965 => ?_
  refine Go.tcwait (pc := 1196) h rfl rfl (by first | rfl | omega) rfl ?_
  refine Go.any (pc := 1197) (ns := [v958, v957]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v966 _ => ?_
  refine Go.any (pc := 1198) (ns := [v960, v959]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v967 _ => ?_
  refine Go.any (pc := 1199) (ns := [v963, v962]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v968 _ => ?_
  refine Go.any (pc := 1200) (ns := [v965, v964]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v969 _ => ?_
  refine Go.stmat (pc := 1201) (f := fun q => 4096 + rowAt 4 q) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) (by omega)) rfl rfl rfl rfl (stmat_ok (by omega) (by omega)) (funext fun q => by omega) ?_
  refine Go.alu (pc := 1202) (ns := [(128 * (it % 2)), 24]) (w := (128 * (it % 2) + 24)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1203) (row := (32 * 0)) (col := (128 * (it % 2) + 24)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v971 v972 v973 v974 => ?_
  refine Go.alu (pc := 1204) (ns := [(128 * (it % 2)), 1048600]) (w := (128 * (it % 2) + 1048600)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1205) (row := (32 * 0 + 16)) (col := (128 * (it % 2) + 24)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v976 v977 v978 v979 => ?_
  refine Go.tcwait (pc := 1206) h rfl rfl (by first | rfl | omega) rfl ?_
  refine Go.any (pc := 1207) (ns := [v972, v971]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v980 _ => ?_
  refine Go.any (pc := 1208) (ns := [v974, v973]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v981 _ => ?_
  refine Go.sel (b' := [(981, v981), (980, v980), (979, v979), (978, v978), (977, v977), (976, v976), (955, 128), (954, 8), (953, 0), (5, (k.arg 1)), (11, (k.arg 0)), (15, 4), (18, 0), (839, t.1), (840, 0), (854, 4398049132544), (860, (adr t.1 (rowAt 4 (ln t)))), (862, (adr t.1 ((rowAt 4 (ln t)) + 1024))), (864, (adr t.1 ((rowAt 4 (ln t)) + 4096))), (866, (adr t.1 ((rowAt 4 (ln t)) + 5120))), (869, (pre k G)), (870, it), (875, G), (903, (adr t.1 (8 * (it % 2)))), (909, (128 * (it % 2))), (911, Y), (912, X)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.any (pc := 1209) (ns := [v977, v976]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v982 _ => ?_
  refine Go.any (pc := 1210) (ns := [v979, v978]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v983 _ => ?_
  refine Go.stmat (pc := 1211) (f := fun q => 5120 + rowAt 4 q) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) (by omega)) rfl rfl rfl rfl (stmat_ok (by omega) (by omega)) (funext fun q => by omega) ?_
  refine Go.fence (pc := 1212) h rfl rfl (by first | rfl | omega) ?_
  refine Go.bar8 (pc := 1213) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.past (pc := 1214) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1215) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1216) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1217) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 1218) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 1219) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1220) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1221) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1222) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1223) (ns := [Y, 16]) (w := (Y + 16)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1224) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 1225) (ns := [(adr t.1 0), 4096]) (w := (adr t.1 4096)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.store (pc := 1226) (o := 4096) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (Within.cast (within_out h hG hT (j := 1) (c := 0) (by decide) (by decide)) (by omega) (by omega)) (by omega) (by omega) (by omega) (by unfold smBytes; omega) (by decide) ?_
  refine Go.alu (pc := 1227) (ns := [X, 64]) (w := (X + 64)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1228) (ns := [(adr t.1 0), 6144]) (w := (adr t.1 6144)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.store (pc := 1229) (o := 6144) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (Within.cast (within_out h hG hT (j := 1) (c := 1) (by decide) (by decide)) (by omega) (by omega)) (by omega) (by omega) (by omega) (by unfold smBytes; omega) (by decide) ?_
  refine Go.commitG (pc := 1230) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 1231) (ns := [0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wbar (pc := 1232) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := [(995, 0), (5, (k.arg 1)), (11, (k.arg 0)), (15, 4), (18, 0), (839, t.1), (840, 0), (854, 4398049132544), (860, (adr t.1 (rowAt 4 (ln t)))), (862, (adr t.1 ((rowAt 4 (ln t)) + 1024))), (864, (adr t.1 ((rowAt 4 (ln t)) + 4096))), (866, (adr t.1 ((rowAt 4 (ln t)) + 5120))), (869, (pre k G)), (870, it), (875, G), (903, (adr t.1 (8 * (it % 2)))), (909, (128 * (it % 2))), (911, Y), (912, X)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem w3_2e (h : Setup k d) {m : Nat} {i G it μ ρ ω X Y W : Nat} {e : Prop} [Decidable e] (hE : e) (he : (if W = ln t then 1 else 0) = 1) (hW : W = Elected k t.1 (wp t)) (hw : t.2.val / 32 = 4) (hi : i = t.1.val + 148 * it) (hb : i < 2 ^ 30) (hG : Here k i G) (hT : TileAt k i G μ ρ ω X Y) (hm : m = 5 + 12 * (8 * it + 2))
    (cont : Go k d t n 1280 (m + 12) 4 [(1037, 0), (5, (k.arg 1)), (11, (k.arg 0)), (15, 4), (18, 0), (839, t.1), (840, 0), (854, 4398049132544), (860, (adr t.1 (rowAt 4 (ln t)))), (862, (adr t.1 ((rowAt 4 (ln t)) + 1024))), (864, (adr t.1 ((rowAt 4 (ln t)) + 4096))), (866, (adr t.1 ((rowAt 4 (ln t)) + 5120))), (869, (pre k G)), (870, it), (875, G), (903, (adr t.1 (8 * (it % 2)))), (909, (128 * (it % 2))), (911, Y), (912, X)] F) :
    Go k d t (n + 47) 1233 m 4 [(5, (k.arg 1)), (11, (k.arg 0)), (15, 4), (18, 0), (839, t.1), (840, 0), (854, 4398049132544), (860, (adr t.1 (rowAt 4 (ln t)))), (862, (adr t.1 ((rowAt 4 (ln t)) + 1024))), (864, (adr t.1 ((rowAt 4 (ln t)) + 4096))), (866, (adr t.1 ((rowAt 4 (ln t)) + 5120))), (869, (pre k G)), (870, it), (875, G), (903, (adr t.1 (8 * (it % 2)))), (909, (128 * (it % 2))), (911, Y), (912, X), (995, 0)] (step3 k t.1 4 e (8 * it + 2) ++ F) := by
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
  refine Go.past (pc := 1233) (h.text t) rfl rfl rfl rfl ?_
  refine Go.waitRead (pc := 1234) h rfl rfl (by first | rfl | omega) ?_
  refine Go.fence (pc := 1235) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 1236) (ns := [0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1237) (ns := [8]) (w := 8) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1238) (ns := [128]) (w := 128) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.bar8 (pc := 1239) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.alu (pc := 1240) (ns := [(128 * (it % 2)), 32]) (w := (128 * (it % 2) + 32)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1241) (row := (32 * 0)) (col := (128 * (it % 2) + 32)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1000 v1001 v1002 v1003 => ?_
  refine Go.alu (pc := 1242) (ns := [(128 * (it % 2)), 1048608]) (w := (128 * (it % 2) + 1048608)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1243) (row := (32 * 0 + 16)) (col := (128 * (it % 2) + 32)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1005 v1006 v1007 v1008 => ?_
  refine Go.tcwait (pc := 1244) h rfl rfl (by first | rfl | omega) rfl ?_
  refine Go.any (pc := 1245) (ns := [v1001, v1000]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1009 _ => ?_
  refine Go.any (pc := 1246) (ns := [v1003, v1002]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1010 _ => ?_
  refine Go.any (pc := 1247) (ns := [v1006, v1005]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1011 _ => ?_
  refine Go.any (pc := 1248) (ns := [v1008, v1007]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1012 _ => ?_
  refine Go.stmat (pc := 1249) (f := fun q => 0 + rowAt 4 q) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) (by omega)) rfl rfl rfl rfl (stmat_ok (by omega) (by omega)) (funext fun q => by omega) ?_
  refine Go.alu (pc := 1250) (ns := [(128 * (it % 2)), 40]) (w := (128 * (it % 2) + 40)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1251) (row := (32 * 0)) (col := (128 * (it % 2) + 40)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1014 v1015 v1016 v1017 => ?_
  refine Go.alu (pc := 1252) (ns := [(128 * (it % 2)), 1048616]) (w := (128 * (it % 2) + 1048616)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1253) (row := (32 * 0 + 16)) (col := (128 * (it % 2) + 40)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1019 v1020 v1021 v1022 => ?_
  refine Go.tcwait (pc := 1254) h rfl rfl (by first | rfl | omega) rfl ?_
  refine Go.any (pc := 1255) (ns := [v1015, v1014]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1023 _ => ?_
  refine Go.any (pc := 1256) (ns := [v1017, v1016]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1024 _ => ?_
  refine Go.sel (b' := [(1024, v1024), (1023, v1023), (1022, v1022), (1021, v1021), (1020, v1020), (1019, v1019), (998, 128), (997, 8), (996, 0), (5, (k.arg 1)), (11, (k.arg 0)), (15, 4), (18, 0), (839, t.1), (840, 0), (854, 4398049132544), (860, (adr t.1 (rowAt 4 (ln t)))), (862, (adr t.1 ((rowAt 4 (ln t)) + 1024))), (864, (adr t.1 ((rowAt 4 (ln t)) + 4096))), (866, (adr t.1 ((rowAt 4 (ln t)) + 5120))), (869, (pre k G)), (870, it), (875, G), (903, (adr t.1 (8 * (it % 2)))), (909, (128 * (it % 2))), (911, Y), (912, X)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.any (pc := 1257) (ns := [v1020, v1019]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1025 _ => ?_
  refine Go.any (pc := 1258) (ns := [v1022, v1021]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1026 _ => ?_
  refine Go.stmat (pc := 1259) (f := fun q => 1024 + rowAt 4 q) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) (by omega)) rfl rfl rfl rfl (stmat_ok (by omega) (by omega)) (funext fun q => by omega) ?_
  refine Go.fence (pc := 1260) h rfl rfl (by first | rfl | omega) ?_
  refine Go.bar8 (pc := 1261) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.past (pc := 1262) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1263) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1264) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1265) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 1266) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 1267) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1268) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1269) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1270) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1271) (ns := [Y, 32]) (w := (Y + 32)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1272) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.store (pc := 1273) (o := 0) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (Within.cast (within_out h hG hT (j := 2) (c := 0) (by decide) (by decide)) (by omega) (by omega)) (by omega) (by omega) (by omega) (by unfold smBytes; omega) (by decide) ?_
  refine Go.alu (pc := 1274) (ns := [X, 64]) (w := (X + 64)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1275) (ns := [(adr t.1 0), 2048]) (w := (adr t.1 2048)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.store (pc := 1276) (o := 2048) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (Within.cast (within_out h hG hT (j := 2) (c := 1) (by decide) (by decide)) (by omega) (by omega)) (by omega) (by omega) (by omega) (by unfold smBytes; omega) (by decide) ?_
  refine Go.commitG (pc := 1277) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 1278) (ns := [0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wbar (pc := 1279) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := [(1037, 0), (5, (k.arg 1)), (11, (k.arg 0)), (15, 4), (18, 0), (839, t.1), (840, 0), (854, 4398049132544), (860, (adr t.1 (rowAt 4 (ln t)))), (862, (adr t.1 ((rowAt 4 (ln t)) + 1024))), (864, (adr t.1 ((rowAt 4 (ln t)) + 4096))), (866, (adr t.1 ((rowAt 4 (ln t)) + 5120))), (869, (pre k G)), (870, it), (875, G), (903, (adr t.1 (8 * (it % 2)))), (909, (128 * (it % 2))), (911, Y), (912, X)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem w3_3e (h : Setup k d) {m : Nat} {i G it μ ρ ω X Y W : Nat} {e : Prop} [Decidable e] (hE : e) (he : (if W = ln t then 1 else 0) = 1) (hW : W = Elected k t.1 (wp t)) (hw : t.2.val / 32 = 4) (hi : i = t.1.val + 148 * it) (hb : i < 2 ^ 30) (hG : Here k i G) (hT : TileAt k i G μ ρ ω X Y) (hm : m = 5 + 12 * (8 * it + 3))
    (cont : Go k d t n 1328 (m + 12) 4 [(1080, 0), (5, (k.arg 1)), (11, (k.arg 0)), (15, 4), (18, 0), (839, t.1), (840, 0), (854, 4398049132544), (860, (adr t.1 (rowAt 4 (ln t)))), (862, (adr t.1 ((rowAt 4 (ln t)) + 1024))), (864, (adr t.1 ((rowAt 4 (ln t)) + 4096))), (866, (adr t.1 ((rowAt 4 (ln t)) + 5120))), (869, (pre k G)), (870, it), (875, G), (903, (adr t.1 (8 * (it % 2)))), (909, (128 * (it % 2))), (911, Y), (912, X)] F) :
    Go k d t (n + 48) 1280 m 4 [(5, (k.arg 1)), (11, (k.arg 0)), (15, 4), (18, 0), (839, t.1), (840, 0), (854, 4398049132544), (860, (adr t.1 (rowAt 4 (ln t)))), (862, (adr t.1 ((rowAt 4 (ln t)) + 1024))), (864, (adr t.1 ((rowAt 4 (ln t)) + 4096))), (866, (adr t.1 ((rowAt 4 (ln t)) + 5120))), (869, (pre k G)), (870, it), (875, G), (903, (adr t.1 (8 * (it % 2)))), (909, (128 * (it % 2))), (911, Y), (912, X), (1037, 0)] (step3 k t.1 4 e (8 * it + 3) ++ F) := by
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
  refine Go.past (pc := 1280) (h.text t) rfl rfl rfl rfl ?_
  refine Go.waitRead (pc := 1281) h rfl rfl (by first | rfl | omega) ?_
  refine Go.fence (pc := 1282) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 1283) (ns := [0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1284) (ns := [8]) (w := 8) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1285) (ns := [128]) (w := 128) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.bar8 (pc := 1286) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.alu (pc := 1287) (ns := [(128 * (it % 2)), 48]) (w := (128 * (it % 2) + 48)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1288) (row := (32 * 0)) (col := (128 * (it % 2) + 48)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1042 v1043 v1044 v1045 => ?_
  refine Go.alu (pc := 1289) (ns := [(128 * (it % 2)), 1048624]) (w := (128 * (it % 2) + 1048624)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1290) (row := (32 * 0 + 16)) (col := (128 * (it % 2) + 48)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1047 v1048 v1049 v1050 => ?_
  refine Go.tcwait (pc := 1291) h rfl rfl (by first | rfl | omega) rfl ?_
  refine Go.any (pc := 1292) (ns := [v1043, v1042]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1051 _ => ?_
  refine Go.any (pc := 1293) (ns := [v1045, v1044]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1052 _ => ?_
  refine Go.any (pc := 1294) (ns := [v1048, v1047]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1053 _ => ?_
  refine Go.any (pc := 1295) (ns := [v1050, v1049]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1054 _ => ?_
  refine Go.stmat (pc := 1296) (f := fun q => 4096 + rowAt 4 q) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) (by omega)) rfl rfl rfl rfl (stmat_ok (by omega) (by omega)) (funext fun q => by omega) ?_
  refine Go.alu (pc := 1297) (ns := [(128 * (it % 2)), 56]) (w := (128 * (it % 2) + 56)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1298) (row := (32 * 0)) (col := (128 * (it % 2) + 56)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1056 v1057 v1058 v1059 => ?_
  refine Go.alu (pc := 1299) (ns := [(128 * (it % 2)), 1048632]) (w := (128 * (it % 2) + 1048632)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1300) (row := (32 * 0 + 16)) (col := (128 * (it % 2) + 56)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1061 v1062 v1063 v1064 => ?_
  refine Go.tcwait (pc := 1301) h rfl rfl (by first | rfl | omega) rfl ?_
  refine Go.any (pc := 1302) (ns := [v1057, v1056]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1065 _ => ?_
  refine Go.any (pc := 1303) (ns := [v1059, v1058]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1066 _ => ?_
  refine Go.sel (b' := [(1066, v1066), (1065, v1065), (1064, v1064), (1063, v1063), (1062, v1062), (1061, v1061), (1040, 128), (1039, 8), (1038, 0), (5, (k.arg 1)), (11, (k.arg 0)), (15, 4), (18, 0), (839, t.1), (840, 0), (854, 4398049132544), (860, (adr t.1 (rowAt 4 (ln t)))), (862, (adr t.1 ((rowAt 4 (ln t)) + 1024))), (864, (adr t.1 ((rowAt 4 (ln t)) + 4096))), (866, (adr t.1 ((rowAt 4 (ln t)) + 5120))), (869, (pre k G)), (870, it), (875, G), (903, (adr t.1 (8 * (it % 2)))), (909, (128 * (it % 2))), (911, Y), (912, X)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.any (pc := 1304) (ns := [v1062, v1061]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1067 _ => ?_
  refine Go.any (pc := 1305) (ns := [v1064, v1063]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1068 _ => ?_
  refine Go.stmat (pc := 1306) (f := fun q => 5120 + rowAt 4 q) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) (by omega)) rfl rfl rfl rfl (stmat_ok (by omega) (by omega)) (funext fun q => by omega) ?_
  refine Go.fence (pc := 1307) h rfl rfl (by first | rfl | omega) ?_
  refine Go.bar8 (pc := 1308) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.past (pc := 1309) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1310) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1311) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1312) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 1313) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 1314) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1315) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1316) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1317) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1318) (ns := [Y, 48]) (w := (Y + 48)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1319) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 1320) (ns := [(adr t.1 0), 4096]) (w := (adr t.1 4096)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.store (pc := 1321) (o := 4096) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (Within.cast (within_out h hG hT (j := 3) (c := 0) (by decide) (by decide)) (by omega) (by omega)) (by omega) (by omega) (by omega) (by unfold smBytes; omega) (by decide) ?_
  refine Go.alu (pc := 1322) (ns := [X, 64]) (w := (X + 64)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1323) (ns := [(adr t.1 0), 6144]) (w := (adr t.1 6144)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.store (pc := 1324) (o := 6144) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (Within.cast (within_out h hG hT (j := 3) (c := 1) (by decide) (by decide)) (by omega) (by omega)) (by omega) (by omega) (by omega) (by unfold smBytes; omega) (by decide) ?_
  refine Go.commitG (pc := 1325) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 1326) (ns := [0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wbar (pc := 1327) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := [(1080, 0), (5, (k.arg 1)), (11, (k.arg 0)), (15, 4), (18, 0), (839, t.1), (840, 0), (854, 4398049132544), (860, (adr t.1 (rowAt 4 (ln t)))), (862, (adr t.1 ((rowAt 4 (ln t)) + 1024))), (864, (adr t.1 ((rowAt 4 (ln t)) + 4096))), (866, (adr t.1 ((rowAt 4 (ln t)) + 5120))), (869, (pre k G)), (870, it), (875, G), (903, (adr t.1 (8 * (it % 2)))), (909, (128 * (it % 2))), (911, Y), (912, X)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

end
end Lachesis.MoeGemmSecond
