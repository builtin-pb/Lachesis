import Kernels.MoeGemm.Walk

/-! # A round of a warp that stores

Written by `scripts/walk3.py`. -/

namespace Lachesis.MoeGemm
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {n : Nat} {F : List Entry}

theorem w3_0e (h : Setup k d) {m : Nat} {i G it μ ρ X Y W : Nat} {e : Prop} [Decidable e] (hE : e) (he : (if W = ln t then 1 else 0) = 1) (hW : W = Elected k t.1 (wp t)) (hw : t.2.val / 32 = 4) (hi : i = t.1.val + 148 * it) (hb : i < 2 ^ 30) (hG : Here k i G) (hT : TileAt k i G μ ρ X Y) (hm : m = 5 + 12 * (8 * it + 0))
    (cont : Go k d t n 1109 (m + 12) 4 [(899, 0), (859, X), (858, Y), (856, (128 * (it % 2))), (850, (adr t.1 (8 * (it % 2)))), (5, (k.arg 1)), (11, (k.arg 0)), (15, 4), (18, 0), (785, t.1), (786, 0), (800, 4398049132544), (806, (adr t.1 (rowAt 4 (ln t)))), (808, (adr t.1 ((rowAt 4 (ln t)) + 1024))), (810, (adr t.1 ((rowAt 4 (ln t)) + 4096))), (812, (adr t.1 ((rowAt 4 (ln t)) + 5120))), (815, (pre k G)), (816, it), (821, G)] F) :
    Go k d t (n + 62) 1047 m 4 [(5, (k.arg 1)), (11, (k.arg 0)), (15, 4), (18, 0), (785, t.1), (786, 0), (800, 4398049132544), (806, (adr t.1 (rowAt 4 (ln t)))), (808, (adr t.1 ((rowAt 4 (ln t)) + 1024))), (810, (adr t.1 ((rowAt 4 (ln t)) + 4096))), (812, (adr t.1 ((rowAt 4 (ln t)) + 5120))), (815, (pre k G)), (816, it), (821, G), (840, ((ρ % (16 * μ) / 16))), (843, ((ρ / (16 * μ) * 16 + ρ % (16 * μ) % 16)))] (step3 k t.1 4 e (8 * it + 0) ++ F) := by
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
  refine Go.alu (pc := 1047) (ns := [0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1048) (ns := [it, 1]) (w := (it / 2)) (h.text t) rfl rfl rfl rfl rfl ((a_shr_div (P := 2) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1049) (ns := [(it / 2), 1]) (w := (it / 2 % 2)) (h.text t) rfl rfl rfl rfl rfl ((a_low (k := 1) rfl (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1050) (ns := [it, 3]) (w := (8 * it)) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1051) (ns := [(8 * it), 8]) (w := (8 * (it % 2))) (h.text t) rfl rfl rfl rfl rfl ((a_bit (k := 3) rfl (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1052) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 1053) (ns := [(adr t.1 0), (8 * (it % 2))]) (w := (adr t.1 (8 * (it % 2)))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 1054) (ns := [(adr t.1 (8 * (it % 2))), 213184]) (w := (adr t.1 (8 * (it % 2) + 213184))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 1055) (ns := [10000000]) (w := 10000000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 1056) (o := (8 * (it % 2) + 213184)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.fence (pc := 1057) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 1058) (ns := [it, 7]) (w := (128 * it)) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 128) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1059) (ns := [(128 * it), 128]) (w := (128 * (it % 2))) (h.text t) rfl rfl rfl rfl rfl ((a_bit (k := 7) rfl (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1060) (ns := [(128 * (it % 2)), 0]) (w := (128 * (it % 2))) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1061) (ns := [((ρ % (16 * μ) / 16)), 7]) (w := (128 * (ρ % (16 * μ) / 16))) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 128) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1062) (ns := [G, (k.arg 1), (128 * (ρ % (16 * μ) / 16))]) (w := Y) (h.text t) rfl rfl rfl rfl rfl ((a_mad ..).trans (by omega)) ?_
  refine Go.alu (pc := 1063) (ns := [((ρ / (16 * μ) * 16 + ρ % (16 * μ) % 16)), 7]) (w := X) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 128) (by decide)).trans (by omega)) ?_
  refine Go.past (pc := 1064) (h.text t) rfl rfl rfl rfl ?_
  refine Go.waitRead (pc := 1065) h rfl rfl (by first | rfl | omega) ?_
  refine Go.fence (pc := 1066) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 1067) (ns := [0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1068) (ns := [8]) (w := 8) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1069) (ns := [128]) (w := 128) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.bar8 (pc := 1070) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.sel (b' := [(862, 128), (861, 8), (860, 0), (859, X), (858, Y), (856, (128 * (it % 2))), (850, (adr t.1 (8 * (it % 2)))), (5, (k.arg 1)), (11, (k.arg 0)), (15, 4), (18, 0), (785, t.1), (786, 0), (800, 4398049132544), (806, (adr t.1 (rowAt 4 (ln t)))), (808, (adr t.1 ((rowAt 4 (ln t)) + 1024))), (810, (adr t.1 ((rowAt 4 (ln t)) + 4096))), (812, (adr t.1 ((rowAt 4 (ln t)) + 5120))), (815, (pre k G)), (816, it), (821, G)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.tcld (pc := 1071) (row := (32 * 0)) (col := (128 * (it % 2))) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v863 v864 v865 v866 => ?_
  refine Go.alu (pc := 1072) (ns := [(128 * (it % 2)), 1048576]) (w := (128 * (it % 2) + 1048576)) (h.text t) rfl rfl rfl rfl rfl (aOr20 (z := 0) (w := (128 * (it % 2))) (by omega) (by omega) (by omega)) ?_
  refine Go.tcld (pc := 1073) (row := (32 * 0 + 16)) (col := (128 * (it % 2))) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v868 v869 v870 v871 => ?_
  refine Go.tcwait (pc := 1074) h rfl rfl (by first | rfl | omega) rfl ?_
  refine Go.any (pc := 1075) (ns := [v864, v863]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v872 _ => ?_
  refine Go.any (pc := 1076) (ns := [v866, v865]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v873 _ => ?_
  refine Go.any (pc := 1077) (ns := [v869, v868]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v874 _ => ?_
  refine Go.any (pc := 1078) (ns := [v871, v870]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v875 _ => ?_
  refine Go.stmat (pc := 1079) (f := fun q => 0 + rowAt 4 q) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) (by omega)) rfl rfl rfl rfl (stmat_ok (by omega) (by omega)) (funext fun q => by omega) ?_
  refine Go.alu (pc := 1080) (ns := [(128 * (it % 2)), 8]) (w := (128 * (it % 2) + 8)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1081) (row := (32 * 0)) (col := (128 * (it % 2) + 8)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v877 v878 v879 v880 => ?_
  refine Go.alu (pc := 1082) (ns := [(128 * (it % 2)), 1048584]) (w := (128 * (it % 2) + 1048584)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1083) (row := (32 * 0 + 16)) (col := (128 * (it % 2) + 8)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v882 v883 v884 v885 => ?_
  refine Go.tcwait (pc := 1084) h rfl rfl (by first | rfl | omega) rfl ?_
  refine Go.any (pc := 1085) (ns := [v878, v877]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v886 _ => ?_
  refine Go.any (pc := 1086) (ns := [v880, v879]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v887 _ => ?_
  refine Go.any (pc := 1087) (ns := [v883, v882]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v888 _ => ?_
  refine Go.any (pc := 1088) (ns := [v885, v884]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v889 _ => ?_
  refine Go.stmat (pc := 1089) (f := fun q => 1024 + rowAt 4 q) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) (by omega)) rfl rfl rfl rfl (stmat_ok (by omega) (by omega)) (funext fun q => by omega) ?_
  refine Go.fence (pc := 1090) h rfl rfl (by first | rfl | omega) ?_
  refine Go.bar8 (pc := 1091) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.past (pc := 1092) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1093) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1094) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(891, 0), (890, 4294967295), (859, X), (858, Y), (856, (128 * (it % 2))), (850, (adr t.1 (8 * (it % 2)))), (5, (k.arg 1)), (11, (k.arg 0)), (15, 4), (18, 0), (785, t.1), (786, 0), (800, 4398049132544), (806, (adr t.1 (rowAt 4 (ln t)))), (808, (adr t.1 ((rowAt 4 (ln t)) + 1024))), (810, (adr t.1 ((rowAt 4 (ln t)) + 4096))), (812, (adr t.1 ((rowAt 4 (ln t)) + 5120))), (815, (pre k G)), (816, it), (821, G)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 1095) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 1096) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 1097) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1098) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1099) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1100) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1101) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.store (pc := 1102) (o := 0) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (Within.cast (within_out h hG hT (j := 0) (c := 0) (by decide) (by decide)) (by omega) (by omega)) (by omega) (by omega) (by omega) (by unfold smBytes; omega) (by decide) ?_
  refine Go.alu (pc := 1103) (ns := [X, 64]) (w := (X + 64)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1104) (ns := [(adr t.1 0), 2048]) (w := (adr t.1 2048)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.store (pc := 1105) (o := 2048) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (Within.cast (within_out h hG hT (j := 0) (c := 1) (by decide) (by decide)) (by omega) (by omega)) (by omega) (by omega) (by omega) (by unfold smBytes; omega) (by decide) ?_
  refine Go.commitG (pc := 1106) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 1107) (ns := [0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wbar (pc := 1108) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := [(899, 0), (859, X), (858, Y), (856, (128 * (it % 2))), (850, (adr t.1 (8 * (it % 2)))), (5, (k.arg 1)), (11, (k.arg 0)), (15, 4), (18, 0), (785, t.1), (786, 0), (800, 4398049132544), (806, (adr t.1 (rowAt 4 (ln t)))), (808, (adr t.1 ((rowAt 4 (ln t)) + 1024))), (810, (adr t.1 ((rowAt 4 (ln t)) + 4096))), (812, (adr t.1 ((rowAt 4 (ln t)) + 5120))), (815, (pre k G)), (816, it), (821, G)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem w3_1e (h : Setup k d) {m : Nat} {i G it μ ρ X Y W : Nat} {e : Prop} [Decidable e] (hE : e) (he : (if W = ln t then 1 else 0) = 1) (hW : W = Elected k t.1 (wp t)) (hw : t.2.val / 32 = 4) (hi : i = t.1.val + 148 * it) (hb : i < 2 ^ 30) (hG : Here k i G) (hT : TileAt k i G μ ρ X Y) (hm : m = 5 + 12 * (8 * it + 1))
    (cont : Go k d t n 1157 (m + 12) 4 [(942, 0), (5, (k.arg 1)), (11, (k.arg 0)), (15, 4), (18, 0), (785, t.1), (786, 0), (800, 4398049132544), (806, (adr t.1 (rowAt 4 (ln t)))), (808, (adr t.1 ((rowAt 4 (ln t)) + 1024))), (810, (adr t.1 ((rowAt 4 (ln t)) + 4096))), (812, (adr t.1 ((rowAt 4 (ln t)) + 5120))), (815, (pre k G)), (816, it), (821, G), (850, (adr t.1 (8 * (it % 2)))), (856, (128 * (it % 2))), (858, Y), (859, X)] F) :
    Go k d t (n + 48) 1109 m 4 [(5, (k.arg 1)), (11, (k.arg 0)), (15, 4), (18, 0), (785, t.1), (786, 0), (800, 4398049132544), (806, (adr t.1 (rowAt 4 (ln t)))), (808, (adr t.1 ((rowAt 4 (ln t)) + 1024))), (810, (adr t.1 ((rowAt 4 (ln t)) + 4096))), (812, (adr t.1 ((rowAt 4 (ln t)) + 5120))), (815, (pre k G)), (816, it), (821, G), (850, (adr t.1 (8 * (it % 2)))), (856, (128 * (it % 2))), (858, Y), (859, X), (899, 0)] (step3 k t.1 4 e (8 * it + 1) ++ F) := by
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
  refine Go.past (pc := 1109) (h.text t) rfl rfl rfl rfl ?_
  refine Go.waitRead (pc := 1110) h rfl rfl (by first | rfl | omega) ?_
  refine Go.fence (pc := 1111) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 1112) (ns := [0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1113) (ns := [8]) (w := 8) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1114) (ns := [128]) (w := 128) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.bar8 (pc := 1115) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.alu (pc := 1116) (ns := [(128 * (it % 2)), 16]) (w := (128 * (it % 2) + 16)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1117) (row := (32 * 0)) (col := (128 * (it % 2) + 16)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v904 v905 v906 v907 => ?_
  refine Go.alu (pc := 1118) (ns := [(128 * (it % 2)), 1048592]) (w := (128 * (it % 2) + 1048592)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1119) (row := (32 * 0 + 16)) (col := (128 * (it % 2) + 16)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v909 v910 v911 v912 => ?_
  refine Go.tcwait (pc := 1120) h rfl rfl (by first | rfl | omega) rfl ?_
  refine Go.any (pc := 1121) (ns := [v905, v904]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v913 _ => ?_
  refine Go.any (pc := 1122) (ns := [v907, v906]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v914 _ => ?_
  refine Go.any (pc := 1123) (ns := [v910, v909]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v915 _ => ?_
  refine Go.any (pc := 1124) (ns := [v912, v911]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v916 _ => ?_
  refine Go.stmat (pc := 1125) (f := fun q => 4096 + rowAt 4 q) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) (by omega)) rfl rfl rfl rfl (stmat_ok (by omega) (by omega)) (funext fun q => by omega) ?_
  refine Go.alu (pc := 1126) (ns := [(128 * (it % 2)), 24]) (w := (128 * (it % 2) + 24)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1127) (row := (32 * 0)) (col := (128 * (it % 2) + 24)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v918 v919 v920 v921 => ?_
  refine Go.alu (pc := 1128) (ns := [(128 * (it % 2)), 1048600]) (w := (128 * (it % 2) + 1048600)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1129) (row := (32 * 0 + 16)) (col := (128 * (it % 2) + 24)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v923 v924 v925 v926 => ?_
  refine Go.tcwait (pc := 1130) h rfl rfl (by first | rfl | omega) rfl ?_
  refine Go.any (pc := 1131) (ns := [v919, v918]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v927 _ => ?_
  refine Go.any (pc := 1132) (ns := [v921, v920]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v928 _ => ?_
  refine Go.sel (b' := [(928, v928), (927, v927), (926, v926), (925, v925), (924, v924), (923, v923), (902, 128), (901, 8), (900, 0), (5, (k.arg 1)), (11, (k.arg 0)), (15, 4), (18, 0), (785, t.1), (786, 0), (800, 4398049132544), (806, (adr t.1 (rowAt 4 (ln t)))), (808, (adr t.1 ((rowAt 4 (ln t)) + 1024))), (810, (adr t.1 ((rowAt 4 (ln t)) + 4096))), (812, (adr t.1 ((rowAt 4 (ln t)) + 5120))), (815, (pre k G)), (816, it), (821, G), (850, (adr t.1 (8 * (it % 2)))), (856, (128 * (it % 2))), (858, Y), (859, X)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.any (pc := 1133) (ns := [v924, v923]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v929 _ => ?_
  refine Go.any (pc := 1134) (ns := [v926, v925]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v930 _ => ?_
  refine Go.stmat (pc := 1135) (f := fun q => 5120 + rowAt 4 q) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) (by omega)) rfl rfl rfl rfl (stmat_ok (by omega) (by omega)) (funext fun q => by omega) ?_
  refine Go.fence (pc := 1136) h rfl rfl (by first | rfl | omega) ?_
  refine Go.bar8 (pc := 1137) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.past (pc := 1138) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1139) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1140) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1141) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 1142) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 1143) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1144) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1145) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1146) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1147) (ns := [Y, 16]) (w := (Y + 16)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1148) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 1149) (ns := [(adr t.1 0), 4096]) (w := (adr t.1 4096)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.store (pc := 1150) (o := 4096) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (Within.cast (within_out h hG hT (j := 1) (c := 0) (by decide) (by decide)) (by omega) (by omega)) (by omega) (by omega) (by omega) (by unfold smBytes; omega) (by decide) ?_
  refine Go.alu (pc := 1151) (ns := [X, 64]) (w := (X + 64)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1152) (ns := [(adr t.1 0), 6144]) (w := (adr t.1 6144)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.store (pc := 1153) (o := 6144) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (Within.cast (within_out h hG hT (j := 1) (c := 1) (by decide) (by decide)) (by omega) (by omega)) (by omega) (by omega) (by omega) (by unfold smBytes; omega) (by decide) ?_
  refine Go.commitG (pc := 1154) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 1155) (ns := [0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wbar (pc := 1156) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := [(942, 0), (5, (k.arg 1)), (11, (k.arg 0)), (15, 4), (18, 0), (785, t.1), (786, 0), (800, 4398049132544), (806, (adr t.1 (rowAt 4 (ln t)))), (808, (adr t.1 ((rowAt 4 (ln t)) + 1024))), (810, (adr t.1 ((rowAt 4 (ln t)) + 4096))), (812, (adr t.1 ((rowAt 4 (ln t)) + 5120))), (815, (pre k G)), (816, it), (821, G), (850, (adr t.1 (8 * (it % 2)))), (856, (128 * (it % 2))), (858, Y), (859, X)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem w3_2e (h : Setup k d) {m : Nat} {i G it μ ρ X Y W : Nat} {e : Prop} [Decidable e] (hE : e) (he : (if W = ln t then 1 else 0) = 1) (hW : W = Elected k t.1 (wp t)) (hw : t.2.val / 32 = 4) (hi : i = t.1.val + 148 * it) (hb : i < 2 ^ 30) (hG : Here k i G) (hT : TileAt k i G μ ρ X Y) (hm : m = 5 + 12 * (8 * it + 2))
    (cont : Go k d t n 1204 (m + 12) 4 [(984, 0), (5, (k.arg 1)), (11, (k.arg 0)), (15, 4), (18, 0), (785, t.1), (786, 0), (800, 4398049132544), (806, (adr t.1 (rowAt 4 (ln t)))), (808, (adr t.1 ((rowAt 4 (ln t)) + 1024))), (810, (adr t.1 ((rowAt 4 (ln t)) + 4096))), (812, (adr t.1 ((rowAt 4 (ln t)) + 5120))), (815, (pre k G)), (816, it), (821, G), (850, (adr t.1 (8 * (it % 2)))), (856, (128 * (it % 2))), (858, Y), (859, X)] F) :
    Go k d t (n + 47) 1157 m 4 [(5, (k.arg 1)), (11, (k.arg 0)), (15, 4), (18, 0), (785, t.1), (786, 0), (800, 4398049132544), (806, (adr t.1 (rowAt 4 (ln t)))), (808, (adr t.1 ((rowAt 4 (ln t)) + 1024))), (810, (adr t.1 ((rowAt 4 (ln t)) + 4096))), (812, (adr t.1 ((rowAt 4 (ln t)) + 5120))), (815, (pre k G)), (816, it), (821, G), (850, (adr t.1 (8 * (it % 2)))), (856, (128 * (it % 2))), (858, Y), (859, X), (942, 0)] (step3 k t.1 4 e (8 * it + 2) ++ F) := by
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
  refine Go.past (pc := 1157) (h.text t) rfl rfl rfl rfl ?_
  refine Go.waitRead (pc := 1158) h rfl rfl (by first | rfl | omega) ?_
  refine Go.fence (pc := 1159) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 1160) (ns := [0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1161) (ns := [8]) (w := 8) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1162) (ns := [128]) (w := 128) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.bar8 (pc := 1163) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.alu (pc := 1164) (ns := [(128 * (it % 2)), 32]) (w := (128 * (it % 2) + 32)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1165) (row := (32 * 0)) (col := (128 * (it % 2) + 32)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v947 v948 v949 v950 => ?_
  refine Go.alu (pc := 1166) (ns := [(128 * (it % 2)), 1048608]) (w := (128 * (it % 2) + 1048608)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1167) (row := (32 * 0 + 16)) (col := (128 * (it % 2) + 32)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v952 v953 v954 v955 => ?_
  refine Go.tcwait (pc := 1168) h rfl rfl (by first | rfl | omega) rfl ?_
  refine Go.any (pc := 1169) (ns := [v948, v947]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v956 _ => ?_
  refine Go.any (pc := 1170) (ns := [v950, v949]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v957 _ => ?_
  refine Go.any (pc := 1171) (ns := [v953, v952]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v958 _ => ?_
  refine Go.any (pc := 1172) (ns := [v955, v954]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v959 _ => ?_
  refine Go.stmat (pc := 1173) (f := fun q => 0 + rowAt 4 q) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) (by omega)) rfl rfl rfl rfl (stmat_ok (by omega) (by omega)) (funext fun q => by omega) ?_
  refine Go.alu (pc := 1174) (ns := [(128 * (it % 2)), 40]) (w := (128 * (it % 2) + 40)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1175) (row := (32 * 0)) (col := (128 * (it % 2) + 40)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v961 v962 v963 v964 => ?_
  refine Go.alu (pc := 1176) (ns := [(128 * (it % 2)), 1048616]) (w := (128 * (it % 2) + 1048616)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1177) (row := (32 * 0 + 16)) (col := (128 * (it % 2) + 40)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v966 v967 v968 v969 => ?_
  refine Go.tcwait (pc := 1178) h rfl rfl (by first | rfl | omega) rfl ?_
  refine Go.any (pc := 1179) (ns := [v962, v961]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v970 _ => ?_
  refine Go.any (pc := 1180) (ns := [v964, v963]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v971 _ => ?_
  refine Go.sel (b' := [(971, v971), (970, v970), (969, v969), (968, v968), (967, v967), (966, v966), (945, 128), (944, 8), (943, 0), (5, (k.arg 1)), (11, (k.arg 0)), (15, 4), (18, 0), (785, t.1), (786, 0), (800, 4398049132544), (806, (adr t.1 (rowAt 4 (ln t)))), (808, (adr t.1 ((rowAt 4 (ln t)) + 1024))), (810, (adr t.1 ((rowAt 4 (ln t)) + 4096))), (812, (adr t.1 ((rowAt 4 (ln t)) + 5120))), (815, (pre k G)), (816, it), (821, G), (850, (adr t.1 (8 * (it % 2)))), (856, (128 * (it % 2))), (858, Y), (859, X)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.any (pc := 1181) (ns := [v967, v966]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v972 _ => ?_
  refine Go.any (pc := 1182) (ns := [v969, v968]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v973 _ => ?_
  refine Go.stmat (pc := 1183) (f := fun q => 1024 + rowAt 4 q) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) (by omega)) rfl rfl rfl rfl (stmat_ok (by omega) (by omega)) (funext fun q => by omega) ?_
  refine Go.fence (pc := 1184) h rfl rfl (by first | rfl | omega) ?_
  refine Go.bar8 (pc := 1185) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.past (pc := 1186) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1187) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1188) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1189) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 1190) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 1191) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1192) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1193) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1194) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1195) (ns := [Y, 32]) (w := (Y + 32)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1196) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.store (pc := 1197) (o := 0) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (Within.cast (within_out h hG hT (j := 2) (c := 0) (by decide) (by decide)) (by omega) (by omega)) (by omega) (by omega) (by omega) (by unfold smBytes; omega) (by decide) ?_
  refine Go.alu (pc := 1198) (ns := [X, 64]) (w := (X + 64)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1199) (ns := [(adr t.1 0), 2048]) (w := (adr t.1 2048)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.store (pc := 1200) (o := 2048) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (Within.cast (within_out h hG hT (j := 2) (c := 1) (by decide) (by decide)) (by omega) (by omega)) (by omega) (by omega) (by omega) (by unfold smBytes; omega) (by decide) ?_
  refine Go.commitG (pc := 1201) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 1202) (ns := [0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wbar (pc := 1203) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := [(984, 0), (5, (k.arg 1)), (11, (k.arg 0)), (15, 4), (18, 0), (785, t.1), (786, 0), (800, 4398049132544), (806, (adr t.1 (rowAt 4 (ln t)))), (808, (adr t.1 ((rowAt 4 (ln t)) + 1024))), (810, (adr t.1 ((rowAt 4 (ln t)) + 4096))), (812, (adr t.1 ((rowAt 4 (ln t)) + 5120))), (815, (pre k G)), (816, it), (821, G), (850, (adr t.1 (8 * (it % 2)))), (856, (128 * (it % 2))), (858, Y), (859, X)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem w3_3e (h : Setup k d) {m : Nat} {i G it μ ρ X Y W : Nat} {e : Prop} [Decidable e] (hE : e) (he : (if W = ln t then 1 else 0) = 1) (hW : W = Elected k t.1 (wp t)) (hw : t.2.val / 32 = 4) (hi : i = t.1.val + 148 * it) (hb : i < 2 ^ 30) (hG : Here k i G) (hT : TileAt k i G μ ρ X Y) (hm : m = 5 + 12 * (8 * it + 3))
    (cont : Go k d t n 1252 (m + 12) 4 [(1027, 0), (5, (k.arg 1)), (11, (k.arg 0)), (15, 4), (18, 0), (785, t.1), (786, 0), (800, 4398049132544), (806, (adr t.1 (rowAt 4 (ln t)))), (808, (adr t.1 ((rowAt 4 (ln t)) + 1024))), (810, (adr t.1 ((rowAt 4 (ln t)) + 4096))), (812, (adr t.1 ((rowAt 4 (ln t)) + 5120))), (815, (pre k G)), (816, it), (821, G), (850, (adr t.1 (8 * (it % 2)))), (856, (128 * (it % 2))), (858, Y), (859, X)] F) :
    Go k d t (n + 48) 1204 m 4 [(5, (k.arg 1)), (11, (k.arg 0)), (15, 4), (18, 0), (785, t.1), (786, 0), (800, 4398049132544), (806, (adr t.1 (rowAt 4 (ln t)))), (808, (adr t.1 ((rowAt 4 (ln t)) + 1024))), (810, (adr t.1 ((rowAt 4 (ln t)) + 4096))), (812, (adr t.1 ((rowAt 4 (ln t)) + 5120))), (815, (pre k G)), (816, it), (821, G), (850, (adr t.1 (8 * (it % 2)))), (856, (128 * (it % 2))), (858, Y), (859, X), (984, 0)] (step3 k t.1 4 e (8 * it + 3) ++ F) := by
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
  refine Go.past (pc := 1204) (h.text t) rfl rfl rfl rfl ?_
  refine Go.waitRead (pc := 1205) h rfl rfl (by first | rfl | omega) ?_
  refine Go.fence (pc := 1206) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 1207) (ns := [0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1208) (ns := [8]) (w := 8) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1209) (ns := [128]) (w := 128) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.bar8 (pc := 1210) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.alu (pc := 1211) (ns := [(128 * (it % 2)), 48]) (w := (128 * (it % 2) + 48)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1212) (row := (32 * 0)) (col := (128 * (it % 2) + 48)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v989 v990 v991 v992 => ?_
  refine Go.alu (pc := 1213) (ns := [(128 * (it % 2)), 1048624]) (w := (128 * (it % 2) + 1048624)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1214) (row := (32 * 0 + 16)) (col := (128 * (it % 2) + 48)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v994 v995 v996 v997 => ?_
  refine Go.tcwait (pc := 1215) h rfl rfl (by first | rfl | omega) rfl ?_
  refine Go.any (pc := 1216) (ns := [v990, v989]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v998 _ => ?_
  refine Go.any (pc := 1217) (ns := [v992, v991]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v999 _ => ?_
  refine Go.any (pc := 1218) (ns := [v995, v994]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1000 _ => ?_
  refine Go.any (pc := 1219) (ns := [v997, v996]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1001 _ => ?_
  refine Go.stmat (pc := 1220) (f := fun q => 4096 + rowAt 4 q) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) (by omega)) rfl rfl rfl rfl (stmat_ok (by omega) (by omega)) (funext fun q => by omega) ?_
  refine Go.alu (pc := 1221) (ns := [(128 * (it % 2)), 56]) (w := (128 * (it % 2) + 56)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1222) (row := (32 * 0)) (col := (128 * (it % 2) + 56)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1003 v1004 v1005 v1006 => ?_
  refine Go.alu (pc := 1223) (ns := [(128 * (it % 2)), 1048632]) (w := (128 * (it % 2) + 1048632)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.tcld (pc := 1224) (row := (32 * 0 + 16)) (col := (128 * (it % 2) + 56)) h rfl rfl (by first | rfl | omega) rfl rfl (by omega) (by omega) (by omega) (by omega) fun v1008 v1009 v1010 v1011 => ?_
  refine Go.tcwait (pc := 1225) h rfl rfl (by first | rfl | omega) rfl ?_
  refine Go.any (pc := 1226) (ns := [v1004, v1003]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1012 _ => ?_
  refine Go.any (pc := 1227) (ns := [v1006, v1005]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1013 _ => ?_
  refine Go.sel (b' := [(1013, v1013), (1012, v1012), (1011, v1011), (1010, v1010), (1009, v1009), (1008, v1008), (987, 128), (986, 8), (985, 0), (5, (k.arg 1)), (11, (k.arg 0)), (15, 4), (18, 0), (785, t.1), (786, 0), (800, 4398049132544), (806, (adr t.1 (rowAt 4 (ln t)))), (808, (adr t.1 ((rowAt 4 (ln t)) + 1024))), (810, (adr t.1 ((rowAt 4 (ln t)) + 4096))), (812, (adr t.1 ((rowAt 4 (ln t)) + 5120))), (815, (pre k G)), (816, it), (821, G), (850, (adr t.1 (8 * (it % 2)))), (856, (128 * (it % 2))), (858, Y), (859, X)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.any (pc := 1228) (ns := [v1009, v1008]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1014 _ => ?_
  refine Go.any (pc := 1229) (ns := [v1011, v1010]) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v1015 _ => ?_
  refine Go.stmat (pc := 1230) (f := fun q => 5120 + rowAt 4 q) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) (by omega)) rfl rfl rfl rfl (stmat_ok (by omega) (by omega)) (funext fun q => by omega) ?_
  refine Go.fence (pc := 1231) h rfl rfl (by first | rfl | omega) ?_
  refine Go.bar8 (pc := 1232) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.past (pc := 1233) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1234) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1235) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1236) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 1237) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 1238) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1239) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1240) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1241) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1242) (ns := [Y, 48]) (w := (Y + 48)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1243) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 1244) (ns := [(adr t.1 0), 4096]) (w := (adr t.1 4096)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.store (pc := 1245) (o := 4096) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (Within.cast (within_out h hG hT (j := 3) (c := 0) (by decide) (by decide)) (by omega) (by omega)) (by omega) (by omega) (by omega) (by unfold smBytes; omega) (by decide) ?_
  refine Go.alu (pc := 1246) (ns := [X, 64]) (w := (X + 64)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1247) (ns := [(adr t.1 0), 6144]) (w := (adr t.1 6144)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.store (pc := 1248) (o := 6144) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (Within.cast (within_out h hG hT (j := 3) (c := 1) (by decide) (by decide)) (by omega) (by omega)) (by omega) (by omega) (by omega) (by unfold smBytes; omega) (by decide) ?_
  refine Go.commitG (pc := 1249) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 1250) (ns := [0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wbar (pc := 1251) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := [(1027, 0), (5, (k.arg 1)), (11, (k.arg 0)), (15, 4), (18, 0), (785, t.1), (786, 0), (800, 4398049132544), (806, (adr t.1 (rowAt 4 (ln t)))), (808, (adr t.1 ((rowAt 4 (ln t)) + 1024))), (810, (adr t.1 ((rowAt 4 (ln t)) + 4096))), (812, (adr t.1 ((rowAt 4 (ln t)) + 5120))), (815, (pre k G)), (816, it), (821, G), (850, (adr t.1 (8 * (it % 2)))), (856, (128 * (it % 2))), (858, Y), (859, X)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

end
end Lachesis.MoeGemm
