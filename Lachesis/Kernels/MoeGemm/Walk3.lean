import Kernels.MoeGemm.Walk

/-! # The warps that store: their tiles

Written by `scripts/walk3.py`. -/

namespace Lachesis.MoeGemm
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {n : Nat} {F : List Entry}

theorem w3_head (h : Setup k d) {m : Nat} {i G it I : Nat} (hi : i = t.1.val + 148 * it) (hI : (I + 1) % 4294967296 = it) (hb : i < 2 ^ 30) {w : Nat} (hG : G < 32)
    (cont : Go k d t n 1259 m 4 ((1051, (pre k G)) :: (1050, 32) :: (1049, 1) :: (1047, i) :: (1045, it) :: (5, (k.arg 1)) :: (14, w) :: (17, (w - 4)) :: (1014, t.1) :: (1015, (2097152 * (w - 4))) :: (1029, 4398049132544) :: (1035, (adr t.1 (rowAt w (ln t)))) :: (1037, (adr t.1 ((rowAt w (ln t)) + 1024))) :: (1039, (adr t.1 ((rowAt w (ln t)) + 4096))) :: (1041, (adr t.1 ((rowAt w (ln t)) + 5120))) :: (1044, G) :: cnts k) F) :
    Go k d t (n + 8) 1251 m 4 ((5, (k.arg 1)) :: (14, w) :: (17, (w - 4)) :: (1014, t.1) :: (1015, (2097152 * (w - 4))) :: (1029, 4398049132544) :: (1035, (adr t.1 (rowAt w (ln t)))) :: (1037, (adr t.1 ((rowAt w (ln t)) + 1024))) :: (1039, (adr t.1 ((rowAt w (ln t)) + 4096))) :: (1041, (adr t.1 ((rowAt w (ln t)) + 5120))) :: (1042, I) :: (1044, G) :: (1043, (pre k G)) :: cnts k) (F) := by
  have hA := arg_lt h; have hc := t.1.isLt
  refine Go.alu (pc := 1251) (ns := [I, 1]) (w := it) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1252) (ns := [I, 148, t.1]) (w := (((I * 148 + t.1) % 4294967296))) (h.text t) rfl rfl rfl rfl rfl ((a_mad ..).trans rfl) ?_
  refine Go.alu (pc := 1253) (ns := [(((I * 148 + t.1) % 4294967296)), 148]) (w := i) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1254) (ns := [G, 32]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_eq ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 1255) (ns := [1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1256) (ns := [32]) (w := 32) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1257) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1258) (ns := [(pre k G)]) (w := (pre k G)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := ((1051, (pre k G)) :: (1050, 32) :: (1049, 1) :: (1047, i) :: (1045, it) :: (5, (k.arg 1)) :: (14, w) :: (17, (w - 4)) :: (1014, t.1) :: (1015, (2097152 * (w - 4))) :: (1029, 4398049132544) :: (1035, (adr t.1 (rowAt w (ln t)))) :: (1037, (adr t.1 ((rowAt w (ln t)) + 1024))) :: (1039, (adr t.1 ((rowAt w (ln t)) + 4096))) :: (1041, (adr t.1 ((rowAt w (ln t)) + 5120))) :: (1044, G) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

theorem w3_out (h : Setup k d) {m : Nat} {i it I : Nat} (hi : i = t.1.val + 148 * it) (hI : (I + 1) % 4294967296 = it) (hb : i < 2 ^ 30) {w : Nat}
    (cont : Go k d t n 1730 m 4 [(14, w), (17, (w - 4))] F) :
    Go k d t (n + 8) 1251 m 4 ((5, (k.arg 1)) :: (14, w) :: (17, (w - 4)) :: (1014, t.1) :: (1015, (2097152 * (w - 4))) :: (1029, 4398049132544) :: (1035, (adr t.1 (rowAt w (ln t)))) :: (1037, (adr t.1 ((rowAt w (ln t)) + 1024))) :: (1039, (adr t.1 ((rowAt w (ln t)) + 4096))) :: (1041, (adr t.1 ((rowAt w (ln t)) + 5120))) :: (1042, I) :: (1044, 32) :: (1043, (pre k 32)) :: cnts k) (F) := by
  have hA := arg_lt h; have hc := t.1.isLt
  refine Go.alu (pc := 1251) (ns := [I, 1]) (w := it) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1252) (ns := [I, 148, t.1]) (w := (((I * 148 + t.1) % 4294967296))) (h.text t) rfl rfl rfl rfl rfl ((a_mad ..).trans rfl) ?_
  refine Go.alu (pc := 1253) (ns := [(((I * 148 + t.1) % 4294967296)), 148]) (w := i) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1254) (ns := [32, 32]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_eq ..).trans (ind_one (by omega))) ?_
  refine Go.alu (pc := 1255) (ns := [1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1256) (ns := [32]) (w := 32) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1257) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.taken (pc := 1327) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(14, w), (17, (w - 4))]) ⟨rfl, rfl, trivial⟩ ?_
  exact cont

theorem w3_found (h : Setup k d) {m : Nat} {i G it I : Nat} (hi : i = t.1.val + 148 * it) (hI : (I + 1) % 4294967296 = it) (hb : i < 2 ^ 30) {w : Nat} (hG : G < 32) (hh : i < 32 * pre k (G + 1))
    (cont : Go k d t n 1311 m 4 ((1094, (mbs k G)) :: (5, (k.arg 1)) :: (14, w) :: (17, (w - 4)) :: (1014, t.1) :: (1015, (2097152 * (w - 4))) :: (1029, 4398049132544) :: (1035, (adr t.1 (rowAt w (ln t)))) :: (1037, (adr t.1 ((rowAt w (ln t)) + 1024))) :: (1039, (adr t.1 ((rowAt w (ln t)) + 4096))) :: (1041, (adr t.1 ((rowAt w (ln t)) + 5120))) :: (1045, it) :: (1047, i) :: (1044, G) :: (1051, (pre k G)) :: cnts k) F) :
    Go k d t (n + 47) 1259 m 4 ((5, (k.arg 1)) :: (14, w) :: (17, (w - 4)) :: (1014, t.1) :: (1015, (2097152 * (w - 4))) :: (1029, 4398049132544) :: (1035, (adr t.1 (rowAt w (ln t)))) :: (1037, (adr t.1 ((rowAt w (ln t)) + 1024))) :: (1039, (adr t.1 ((rowAt w (ln t)) + 4096))) :: (1041, (adr t.1 ((rowAt w (ln t)) + 5120))) :: (1049, 1) :: (1050, 32) :: (1045, it) :: (1047, i) :: (1044, G) :: (1051, (pre k G)) :: cnts k) (F) := by
  have hA := arg_lt h; have hc := t.1.isLt
  have hp : pre k (G + 1) = pre k G + mbs k G := rfl; have hs := pre_small h (g := G + 1) (by omega); have hn := count_lt h (g := G) (by omega); have hm := roomM h
  refine Go.alu (pc := 1259) (ns := [G, 1]) (w := ((G / 2 ^ 0 % 2 * 2 ^ 0))) (h.text t) rfl rfl rfl rfl rfl (a_bit (k := 0) rfl (by decide)) ?_
  refine Go.alu (pc := 1260) (ns := [((G / 2 ^ 0 % 2 * 2 ^ 0)), 0]) (w := (G % 2)) (h.text t) rfl rfl rfl rfl rfl bit_ne ?_
  refine Go.alu (pc := 1261) (ns := [(MoeGemm.count k 1), (MoeGemm.count k 0), (G % 2)]) (w := (MoeGemm.count k (0 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 0)) ?_
  refine Go.alu (pc := 1262) (ns := [(MoeGemm.count k 3), (MoeGemm.count k 2), (G % 2)]) (w := (MoeGemm.count k (2 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 2)) ?_
  refine Go.alu (pc := 1263) (ns := [G, 2]) (w := ((G / 2 ^ 1 % 2 * 2 ^ 1))) (h.text t) rfl rfl rfl rfl rfl (a_bit (k := 1) rfl (by decide)) ?_
  refine Go.alu (pc := 1264) (ns := [((G / 2 ^ 1 % 2 * 2 ^ 1)), 0]) (w := (1 - G / 2 ^ 1 % 2)) (h.text t) rfl rfl rfl rfl rfl bit_eq ?_
  refine Go.alu (pc := 1265) (ns := [(MoeGemm.count k (0 + G % 2)), (MoeGemm.count k (2 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemm.count k (0 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 0) (i := 1)) ?_
  refine Go.alu (pc := 1266) (ns := [(MoeGemm.count k 5), (MoeGemm.count k 4), (G % 2)]) (w := (MoeGemm.count k (4 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 4)) ?_
  refine Go.alu (pc := 1267) (ns := [(MoeGemm.count k 7), (MoeGemm.count k 6), (G % 2)]) (w := (MoeGemm.count k (6 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 6)) ?_
  refine Go.alu (pc := 1268) (ns := [(MoeGemm.count k (4 + G % 2)), (MoeGemm.count k (6 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemm.count k (4 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 4) (i := 1)) ?_
  refine Go.alu (pc := 1269) (ns := [G, 4]) (w := ((G / 2 ^ 2 % 2 * 2 ^ 2))) (h.text t) rfl rfl rfl rfl rfl (a_bit (k := 2) rfl (by decide)) ?_
  refine Go.alu (pc := 1270) (ns := [((G / 2 ^ 2 % 2 * 2 ^ 2)), 0]) (w := (1 - G / 2 ^ 2 % 2)) (h.text t) rfl rfl rfl rfl rfl bit_eq ?_
  refine Go.alu (pc := 1271) (ns := [(MoeGemm.count k (0 + G % 4)), (MoeGemm.count k (4 + G % 4)), (1 - G / 2 ^ 2 % 2)]) (w := (MoeGemm.count k (0 + G % 8))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 0) (i := 2)) ?_
  refine Go.alu (pc := 1272) (ns := [(MoeGemm.count k 9), (MoeGemm.count k 8), (G % 2)]) (w := (MoeGemm.count k (8 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 8)) ?_
  refine Go.alu (pc := 1273) (ns := [(MoeGemm.count k 11), (MoeGemm.count k 10), (G % 2)]) (w := (MoeGemm.count k (10 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 10)) ?_
  refine Go.alu (pc := 1274) (ns := [(MoeGemm.count k (8 + G % 2)), (MoeGemm.count k (10 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemm.count k (8 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 8) (i := 1)) ?_
  refine Go.alu (pc := 1275) (ns := [(MoeGemm.count k 13), (MoeGemm.count k 12), (G % 2)]) (w := (MoeGemm.count k (12 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 12)) ?_
  refine Go.alu (pc := 1276) (ns := [(MoeGemm.count k 15), (MoeGemm.count k 14), (G % 2)]) (w := (MoeGemm.count k (14 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 14)) ?_
  refine Go.alu (pc := 1277) (ns := [(MoeGemm.count k (12 + G % 2)), (MoeGemm.count k (14 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemm.count k (12 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 12) (i := 1)) ?_
  refine Go.alu (pc := 1278) (ns := [(MoeGemm.count k (8 + G % 4)), (MoeGemm.count k (12 + G % 4)), (1 - G / 2 ^ 2 % 2)]) (w := (MoeGemm.count k (8 + G % 8))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 8) (i := 2)) ?_
  refine Go.alu (pc := 1279) (ns := [G, 8]) (w := ((G / 2 ^ 3 % 2 * 2 ^ 3))) (h.text t) rfl rfl rfl rfl rfl (a_bit (k := 3) rfl (by decide)) ?_
  refine Go.alu (pc := 1280) (ns := [((G / 2 ^ 3 % 2 * 2 ^ 3)), 0]) (w := (1 - G / 2 ^ 3 % 2)) (h.text t) rfl rfl rfl rfl rfl bit_eq ?_
  refine Go.alu (pc := 1281) (ns := [(MoeGemm.count k (0 + G % 8)), (MoeGemm.count k (8 + G % 8)), (1 - G / 2 ^ 3 % 2)]) (w := (MoeGemm.count k (0 + G % 16))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 0) (i := 3)) ?_
  refine Go.alu (pc := 1282) (ns := [(MoeGemm.count k 17), (MoeGemm.count k 16), (G % 2)]) (w := (MoeGemm.count k (16 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 16)) ?_
  refine Go.sel (b' := ((1075, (MoeGemm.count k (16 + G % 2))) :: (1074, (MoeGemm.count k (0 + G % 16))) :: (1073, (1 - G / 2 ^ 3 % 2)) :: (1063, (1 - G / 2 ^ 2 % 2)) :: (1057, (1 - G / 2 ^ 1 % 2)) :: (1053, (G % 2)) :: (5, (k.arg 1)) :: (14, w) :: (17, (w - 4)) :: (1014, t.1) :: (1015, (2097152 * (w - 4))) :: (1029, 4398049132544) :: (1035, (adr t.1 (rowAt w (ln t)))) :: (1037, (adr t.1 ((rowAt w (ln t)) + 1024))) :: (1039, (adr t.1 ((rowAt w (ln t)) + 4096))) :: (1041, (adr t.1 ((rowAt w (ln t)) + 5120))) :: (1049, 1) :: (1050, 32) :: (1045, it) :: (1047, i) :: (1044, G) :: (1051, (pre k G)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 1283) (ns := [(MoeGemm.count k 19), (MoeGemm.count k 18), (G % 2)]) (w := (MoeGemm.count k (18 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 18)) ?_
  refine Go.alu (pc := 1284) (ns := [(MoeGemm.count k (16 + G % 2)), (MoeGemm.count k (18 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemm.count k (16 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 16) (i := 1)) ?_
  refine Go.alu (pc := 1285) (ns := [(MoeGemm.count k 21), (MoeGemm.count k 20), (G % 2)]) (w := (MoeGemm.count k (20 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 20)) ?_
  refine Go.alu (pc := 1286) (ns := [(MoeGemm.count k 23), (MoeGemm.count k 22), (G % 2)]) (w := (MoeGemm.count k (22 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 22)) ?_
  refine Go.alu (pc := 1287) (ns := [(MoeGemm.count k (20 + G % 2)), (MoeGemm.count k (22 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemm.count k (20 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 20) (i := 1)) ?_
  refine Go.alu (pc := 1288) (ns := [(MoeGemm.count k (16 + G % 4)), (MoeGemm.count k (20 + G % 4)), (1 - G / 2 ^ 2 % 2)]) (w := (MoeGemm.count k (16 + G % 8))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 16) (i := 2)) ?_
  refine Go.alu (pc := 1289) (ns := [(MoeGemm.count k 25), (MoeGemm.count k 24), (G % 2)]) (w := (MoeGemm.count k (24 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 24)) ?_
  refine Go.alu (pc := 1290) (ns := [(MoeGemm.count k 27), (MoeGemm.count k 26), (G % 2)]) (w := (MoeGemm.count k (26 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 26)) ?_
  refine Go.alu (pc := 1291) (ns := [(MoeGemm.count k (24 + G % 2)), (MoeGemm.count k (26 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemm.count k (24 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 24) (i := 1)) ?_
  refine Go.alu (pc := 1292) (ns := [(MoeGemm.count k 29), (MoeGemm.count k 28), (G % 2)]) (w := (MoeGemm.count k (28 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 28)) ?_
  refine Go.alu (pc := 1293) (ns := [(MoeGemm.count k 31), (MoeGemm.count k 30), (G % 2)]) (w := (MoeGemm.count k (30 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 30)) ?_
  refine Go.alu (pc := 1294) (ns := [(MoeGemm.count k (28 + G % 2)), (MoeGemm.count k (30 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemm.count k (28 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 28) (i := 1)) ?_
  refine Go.alu (pc := 1295) (ns := [(MoeGemm.count k (24 + G % 4)), (MoeGemm.count k (28 + G % 4)), (1 - G / 2 ^ 2 % 2)]) (w := (MoeGemm.count k (24 + G % 8))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 24) (i := 2)) ?_
  refine Go.alu (pc := 1296) (ns := [(MoeGemm.count k (16 + G % 8)), (MoeGemm.count k (24 + G % 8)), (1 - G / 2 ^ 3 % 2)]) (w := (MoeGemm.count k (16 + G % 16))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 16) (i := 3)) ?_
  refine Go.alu (pc := 1297) (ns := [G, 16]) (w := ((G / 2 ^ 4 % 2 * 2 ^ 4))) (h.text t) rfl rfl rfl rfl rfl (a_bit (k := 4) rfl (by decide)) ?_
  refine Go.alu (pc := 1298) (ns := [((G / 2 ^ 4 % 2 * 2 ^ 4)), 0]) (w := (1 - G / 2 ^ 4 % 2)) (h.text t) rfl rfl rfl rfl rfl bit_eq ?_
  refine Go.alu (pc := 1299) (ns := [(MoeGemm.count k (0 + G % 16)), (MoeGemm.count k (16 + G % 16)), (1 - G / 2 ^ 4 % 2)]) (w := (MoeGemm.count k G)) (h.text t) rfl rfl rfl rfl rfl ((pick_bit (f := MoeGemm.count k) (b := 0) (i := 4)).trans (congrArg (MoeGemm.count k) (by omega))) ?_
  refine Go.alu (pc := 1300) (ns := [(MoeGemm.count k G), 127]) (w := ((MoeGemm.count k G) + 127)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1301) (ns := [((MoeGemm.count k G) + 127), 7]) (w := (mbs k G)) (h.text t) rfl rfl rfl rfl rfl ((a_shr_div (P := 128) (by decide)).trans (by unfold mbs; omega)) ?_
  refine Go.alu (pc := 1302) (ns := [(mbs k G), (pre k G)]) (w := (pre k (G + 1))) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1303) (ns := [(pre k (G + 1)), 5]) (w := (32 * (pre k (G + 1)))) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 32) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1304) (ns := [i, (32 * (pre k (G + 1)))]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_ltu ..).trans (ind_one (by omega))) ?_
  refine Go.taken (pc := 1305) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := ((1094, (mbs k G)) :: (5, (k.arg 1)) :: (14, w) :: (17, (w - 4)) :: (1014, t.1) :: (1015, (2097152 * (w - 4))) :: (1029, 4398049132544) :: (1035, (adr t.1 (rowAt w (ln t)))) :: (1037, (adr t.1 ((rowAt w (ln t)) + 1024))) :: (1039, (adr t.1 ((rowAt w (ln t)) + 4096))) :: (1041, (adr t.1 ((rowAt w (ln t)) + 5120))) :: (1045, it) :: (1047, i) :: (1044, G) :: (1051, (pre k G)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

theorem w3_next (h : Setup k d) {m : Nat} {i G it I : Nat} (hi : i = t.1.val + 148 * it) (hI : (I + 1) % 4294967296 = it) (hb : i < 2 ^ 30) {w : Nat} (hG : G + 1 < 32) (hh : 32 * pre k (G + 1) ≤ i)
    (cont : Go k d t n 1259 m 4 ((1051, (pre k (G + 1))) :: (1044, (G + 1)) :: (5, (k.arg 1)) :: (14, w) :: (17, (w - 4)) :: (1014, t.1) :: (1015, (2097152 * (w - 4))) :: (1029, 4398049132544) :: (1035, (adr t.1 (rowAt w (ln t)))) :: (1037, (adr t.1 ((rowAt w (ln t)) + 1024))) :: (1039, (adr t.1 ((rowAt w (ln t)) + 4096))) :: (1041, (adr t.1 ((rowAt w (ln t)) + 5120))) :: (1049, 1) :: (1050, 32) :: (1045, it) :: (1047, i) :: cnts k) F) :
    Go k d t (n + 52) 1259 m 4 ((5, (k.arg 1)) :: (14, w) :: (17, (w - 4)) :: (1014, t.1) :: (1015, (2097152 * (w - 4))) :: (1029, 4398049132544) :: (1035, (adr t.1 (rowAt w (ln t)))) :: (1037, (adr t.1 ((rowAt w (ln t)) + 1024))) :: (1039, (adr t.1 ((rowAt w (ln t)) + 4096))) :: (1041, (adr t.1 ((rowAt w (ln t)) + 5120))) :: (1049, 1) :: (1050, 32) :: (1045, it) :: (1047, i) :: (1044, G) :: (1051, (pre k G)) :: cnts k) (F) := by
  have hA := arg_lt h; have hc := t.1.isLt
  have hp : pre k (G + 1) = pre k G + mbs k G := rfl; have hs := pre_small h (g := G + 1) (by omega); have hn := count_lt h (g := G) (by omega); have hm := roomM h
  refine Go.alu (pc := 1259) (ns := [G, 1]) (w := ((G / 2 ^ 0 % 2 * 2 ^ 0))) (h.text t) rfl rfl rfl rfl rfl (a_bit (k := 0) rfl (by decide)) ?_
  refine Go.alu (pc := 1260) (ns := [((G / 2 ^ 0 % 2 * 2 ^ 0)), 0]) (w := (G % 2)) (h.text t) rfl rfl rfl rfl rfl bit_ne ?_
  refine Go.alu (pc := 1261) (ns := [(MoeGemm.count k 1), (MoeGemm.count k 0), (G % 2)]) (w := (MoeGemm.count k (0 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 0)) ?_
  refine Go.alu (pc := 1262) (ns := [(MoeGemm.count k 3), (MoeGemm.count k 2), (G % 2)]) (w := (MoeGemm.count k (2 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 2)) ?_
  refine Go.alu (pc := 1263) (ns := [G, 2]) (w := ((G / 2 ^ 1 % 2 * 2 ^ 1))) (h.text t) rfl rfl rfl rfl rfl (a_bit (k := 1) rfl (by decide)) ?_
  refine Go.alu (pc := 1264) (ns := [((G / 2 ^ 1 % 2 * 2 ^ 1)), 0]) (w := (1 - G / 2 ^ 1 % 2)) (h.text t) rfl rfl rfl rfl rfl bit_eq ?_
  refine Go.alu (pc := 1265) (ns := [(MoeGemm.count k (0 + G % 2)), (MoeGemm.count k (2 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemm.count k (0 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 0) (i := 1)) ?_
  refine Go.alu (pc := 1266) (ns := [(MoeGemm.count k 5), (MoeGemm.count k 4), (G % 2)]) (w := (MoeGemm.count k (4 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 4)) ?_
  refine Go.alu (pc := 1267) (ns := [(MoeGemm.count k 7), (MoeGemm.count k 6), (G % 2)]) (w := (MoeGemm.count k (6 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 6)) ?_
  refine Go.alu (pc := 1268) (ns := [(MoeGemm.count k (4 + G % 2)), (MoeGemm.count k (6 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemm.count k (4 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 4) (i := 1)) ?_
  refine Go.alu (pc := 1269) (ns := [G, 4]) (w := ((G / 2 ^ 2 % 2 * 2 ^ 2))) (h.text t) rfl rfl rfl rfl rfl (a_bit (k := 2) rfl (by decide)) ?_
  refine Go.alu (pc := 1270) (ns := [((G / 2 ^ 2 % 2 * 2 ^ 2)), 0]) (w := (1 - G / 2 ^ 2 % 2)) (h.text t) rfl rfl rfl rfl rfl bit_eq ?_
  refine Go.alu (pc := 1271) (ns := [(MoeGemm.count k (0 + G % 4)), (MoeGemm.count k (4 + G % 4)), (1 - G / 2 ^ 2 % 2)]) (w := (MoeGemm.count k (0 + G % 8))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 0) (i := 2)) ?_
  refine Go.alu (pc := 1272) (ns := [(MoeGemm.count k 9), (MoeGemm.count k 8), (G % 2)]) (w := (MoeGemm.count k (8 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 8)) ?_
  refine Go.alu (pc := 1273) (ns := [(MoeGemm.count k 11), (MoeGemm.count k 10), (G % 2)]) (w := (MoeGemm.count k (10 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 10)) ?_
  refine Go.alu (pc := 1274) (ns := [(MoeGemm.count k (8 + G % 2)), (MoeGemm.count k (10 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemm.count k (8 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 8) (i := 1)) ?_
  refine Go.alu (pc := 1275) (ns := [(MoeGemm.count k 13), (MoeGemm.count k 12), (G % 2)]) (w := (MoeGemm.count k (12 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 12)) ?_
  refine Go.alu (pc := 1276) (ns := [(MoeGemm.count k 15), (MoeGemm.count k 14), (G % 2)]) (w := (MoeGemm.count k (14 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 14)) ?_
  refine Go.alu (pc := 1277) (ns := [(MoeGemm.count k (12 + G % 2)), (MoeGemm.count k (14 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemm.count k (12 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 12) (i := 1)) ?_
  refine Go.alu (pc := 1278) (ns := [(MoeGemm.count k (8 + G % 4)), (MoeGemm.count k (12 + G % 4)), (1 - G / 2 ^ 2 % 2)]) (w := (MoeGemm.count k (8 + G % 8))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 8) (i := 2)) ?_
  refine Go.alu (pc := 1279) (ns := [G, 8]) (w := ((G / 2 ^ 3 % 2 * 2 ^ 3))) (h.text t) rfl rfl rfl rfl rfl (a_bit (k := 3) rfl (by decide)) ?_
  refine Go.alu (pc := 1280) (ns := [((G / 2 ^ 3 % 2 * 2 ^ 3)), 0]) (w := (1 - G / 2 ^ 3 % 2)) (h.text t) rfl rfl rfl rfl rfl bit_eq ?_
  refine Go.alu (pc := 1281) (ns := [(MoeGemm.count k (0 + G % 8)), (MoeGemm.count k (8 + G % 8)), (1 - G / 2 ^ 3 % 2)]) (w := (MoeGemm.count k (0 + G % 16))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 0) (i := 3)) ?_
  refine Go.alu (pc := 1282) (ns := [(MoeGemm.count k 17), (MoeGemm.count k 16), (G % 2)]) (w := (MoeGemm.count k (16 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 16)) ?_
  refine Go.sel (b' := ((1075, (MoeGemm.count k (16 + G % 2))) :: (1074, (MoeGemm.count k (0 + G % 16))) :: (1073, (1 - G / 2 ^ 3 % 2)) :: (1063, (1 - G / 2 ^ 2 % 2)) :: (1057, (1 - G / 2 ^ 1 % 2)) :: (1053, (G % 2)) :: (5, (k.arg 1)) :: (14, w) :: (17, (w - 4)) :: (1014, t.1) :: (1015, (2097152 * (w - 4))) :: (1029, 4398049132544) :: (1035, (adr t.1 (rowAt w (ln t)))) :: (1037, (adr t.1 ((rowAt w (ln t)) + 1024))) :: (1039, (adr t.1 ((rowAt w (ln t)) + 4096))) :: (1041, (adr t.1 ((rowAt w (ln t)) + 5120))) :: (1049, 1) :: (1050, 32) :: (1045, it) :: (1047, i) :: (1044, G) :: (1051, (pre k G)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 1283) (ns := [(MoeGemm.count k 19), (MoeGemm.count k 18), (G % 2)]) (w := (MoeGemm.count k (18 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 18)) ?_
  refine Go.alu (pc := 1284) (ns := [(MoeGemm.count k (16 + G % 2)), (MoeGemm.count k (18 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemm.count k (16 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 16) (i := 1)) ?_
  refine Go.alu (pc := 1285) (ns := [(MoeGemm.count k 21), (MoeGemm.count k 20), (G % 2)]) (w := (MoeGemm.count k (20 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 20)) ?_
  refine Go.alu (pc := 1286) (ns := [(MoeGemm.count k 23), (MoeGemm.count k 22), (G % 2)]) (w := (MoeGemm.count k (22 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 22)) ?_
  refine Go.alu (pc := 1287) (ns := [(MoeGemm.count k (20 + G % 2)), (MoeGemm.count k (22 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemm.count k (20 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 20) (i := 1)) ?_
  refine Go.alu (pc := 1288) (ns := [(MoeGemm.count k (16 + G % 4)), (MoeGemm.count k (20 + G % 4)), (1 - G / 2 ^ 2 % 2)]) (w := (MoeGemm.count k (16 + G % 8))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 16) (i := 2)) ?_
  refine Go.alu (pc := 1289) (ns := [(MoeGemm.count k 25), (MoeGemm.count k 24), (G % 2)]) (w := (MoeGemm.count k (24 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 24)) ?_
  refine Go.alu (pc := 1290) (ns := [(MoeGemm.count k 27), (MoeGemm.count k 26), (G % 2)]) (w := (MoeGemm.count k (26 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 26)) ?_
  refine Go.alu (pc := 1291) (ns := [(MoeGemm.count k (24 + G % 2)), (MoeGemm.count k (26 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemm.count k (24 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 24) (i := 1)) ?_
  refine Go.alu (pc := 1292) (ns := [(MoeGemm.count k 29), (MoeGemm.count k 28), (G % 2)]) (w := (MoeGemm.count k (28 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 28)) ?_
  refine Go.alu (pc := 1293) (ns := [(MoeGemm.count k 31), (MoeGemm.count k 30), (G % 2)]) (w := (MoeGemm.count k (30 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 30)) ?_
  refine Go.alu (pc := 1294) (ns := [(MoeGemm.count k (28 + G % 2)), (MoeGemm.count k (30 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemm.count k (28 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 28) (i := 1)) ?_
  refine Go.alu (pc := 1295) (ns := [(MoeGemm.count k (24 + G % 4)), (MoeGemm.count k (28 + G % 4)), (1 - G / 2 ^ 2 % 2)]) (w := (MoeGemm.count k (24 + G % 8))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 24) (i := 2)) ?_
  refine Go.alu (pc := 1296) (ns := [(MoeGemm.count k (16 + G % 8)), (MoeGemm.count k (24 + G % 8)), (1 - G / 2 ^ 3 % 2)]) (w := (MoeGemm.count k (16 + G % 16))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 16) (i := 3)) ?_
  refine Go.alu (pc := 1297) (ns := [G, 16]) (w := ((G / 2 ^ 4 % 2 * 2 ^ 4))) (h.text t) rfl rfl rfl rfl rfl (a_bit (k := 4) rfl (by decide)) ?_
  refine Go.alu (pc := 1298) (ns := [((G / 2 ^ 4 % 2 * 2 ^ 4)), 0]) (w := (1 - G / 2 ^ 4 % 2)) (h.text t) rfl rfl rfl rfl rfl bit_eq ?_
  refine Go.alu (pc := 1299) (ns := [(MoeGemm.count k (0 + G % 16)), (MoeGemm.count k (16 + G % 16)), (1 - G / 2 ^ 4 % 2)]) (w := (MoeGemm.count k G)) (h.text t) rfl rfl rfl rfl rfl ((pick_bit (f := MoeGemm.count k) (b := 0) (i := 4)).trans (congrArg (MoeGemm.count k) (by omega))) ?_
  refine Go.alu (pc := 1300) (ns := [(MoeGemm.count k G), 127]) (w := ((MoeGemm.count k G) + 127)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1301) (ns := [((MoeGemm.count k G) + 127), 7]) (w := (mbs k G)) (h.text t) rfl rfl rfl rfl rfl ((a_shr_div (P := 128) (by decide)).trans (by unfold mbs; omega)) ?_
  refine Go.alu (pc := 1302) (ns := [(mbs k G), (pre k G)]) (w := (pre k (G + 1))) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1303) (ns := [(pre k (G + 1)), 5]) (w := (32 * (pre k (G + 1)))) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 32) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1304) (ns := [i, (32 * (pre k (G + 1)))]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_ltu ..).trans (ind_zero (by omega))) ?_
  refine Go.past (pc := 1305) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1306) (ns := [G, 1]) (w := (G + 1)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.sel (b' := ((1044, (G + 1)) :: (1043, (pre k (G + 1))) :: (5, (k.arg 1)) :: (14, w) :: (17, (w - 4)) :: (1014, t.1) :: (1015, (2097152 * (w - 4))) :: (1029, 4398049132544) :: (1035, (adr t.1 (rowAt w (ln t)))) :: (1037, (adr t.1 ((rowAt w (ln t)) + 1024))) :: (1039, (adr t.1 ((rowAt w (ln t)) + 4096))) :: (1041, (adr t.1 ((rowAt w (ln t)) + 5120))) :: (1049, 1) :: (1050, 32) :: (1045, it) :: (1047, i) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 1307) (ns := [(G + 1), 32]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_eq ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 1308) (ns := [(pre k (G + 1))]) (w := (pre k (G + 1))) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1309) (h.text t) rfl rfl rfl rfl ?_
  refine Go.jump (pc := 1310) (h.text t) rfl rfl ?_
  refine Go.sel (b' := ((1051, (pre k (G + 1))) :: (1044, (G + 1)) :: (5, (k.arg 1)) :: (14, w) :: (17, (w - 4)) :: (1014, t.1) :: (1015, (2097152 * (w - 4))) :: (1029, 4398049132544) :: (1035, (adr t.1 (rowAt w (ln t)))) :: (1037, (adr t.1 ((rowAt w (ln t)) + 1024))) :: (1039, (adr t.1 ((rowAt w (ln t)) + 4096))) :: (1041, (adr t.1 ((rowAt w (ln t)) + 5120))) :: (1049, 1) :: (1050, 32) :: (1045, it) :: (1047, i) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

theorem w3_end (h : Setup k d) {m : Nat} {i it I : Nat} (hi : i = t.1.val + 148 * it) (hI : (I + 1) % 4294967296 = it) (hb : i < 2 ^ 30) {w : Nat} (hh : 32 * pre k 32 ≤ i)
    (cont : Go k d t n 1730 m 4 [(14, w), (17, (w - 4))] F) :
    Go k d t (n + 52) 1259 m 4 ((5, (k.arg 1)) :: (14, w) :: (17, (w - 4)) :: (1014, t.1) :: (1015, (2097152 * (w - 4))) :: (1029, 4398049132544) :: (1035, (adr t.1 (rowAt w (ln t)))) :: (1037, (adr t.1 ((rowAt w (ln t)) + 1024))) :: (1039, (adr t.1 ((rowAt w (ln t)) + 4096))) :: (1041, (adr t.1 ((rowAt w (ln t)) + 5120))) :: (1049, 1) :: (1050, 32) :: (1045, it) :: (1047, i) :: (1044, 31) :: (1051, (pre k 31)) :: cnts k) (F) := by
  have hA := arg_lt h; have hc := t.1.isLt
  have hp : pre k (31 + 1) = pre k 31 + mbs k 31 := rfl; have hs := pre_small h (g := 31 + 1) (by omega); have hn := count_lt h (g := 31) (by omega); have hm := roomM h
  have h32 : pre k (31 + 1) = pre k 32 := rfl
  refine Go.alu (pc := 1259) (ns := [31, 1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1260) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1261) (ns := [(MoeGemm.count k 1), (MoeGemm.count k 0), 1]) (w := (MoeGemm.count k 1)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1262) (ns := [(MoeGemm.count k 3), (MoeGemm.count k 2), 1]) (w := (MoeGemm.count k 3)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1263) (ns := [31, 2]) (w := 2) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1264) (ns := [2, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1265) (ns := [(MoeGemm.count k 1), (MoeGemm.count k 3), 0]) (w := (MoeGemm.count k 3)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1266) (ns := [(MoeGemm.count k 5), (MoeGemm.count k 4), 1]) (w := (MoeGemm.count k 5)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1267) (ns := [(MoeGemm.count k 7), (MoeGemm.count k 6), 1]) (w := (MoeGemm.count k 7)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1268) (ns := [(MoeGemm.count k 5), (MoeGemm.count k 7), 0]) (w := (MoeGemm.count k 7)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1269) (ns := [31, 4]) (w := 4) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1270) (ns := [4, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1271) (ns := [(MoeGemm.count k 3), (MoeGemm.count k 7), 0]) (w := (MoeGemm.count k 7)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1272) (ns := [(MoeGemm.count k 9), (MoeGemm.count k 8), 1]) (w := (MoeGemm.count k 9)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1273) (ns := [(MoeGemm.count k 11), (MoeGemm.count k 10), 1]) (w := (MoeGemm.count k 11)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1274) (ns := [(MoeGemm.count k 9), (MoeGemm.count k 11), 0]) (w := (MoeGemm.count k 11)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1275) (ns := [(MoeGemm.count k 13), (MoeGemm.count k 12), 1]) (w := (MoeGemm.count k 13)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1276) (ns := [(MoeGemm.count k 15), (MoeGemm.count k 14), 1]) (w := (MoeGemm.count k 15)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1277) (ns := [(MoeGemm.count k 13), (MoeGemm.count k 15), 0]) (w := (MoeGemm.count k 15)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1278) (ns := [(MoeGemm.count k 11), (MoeGemm.count k 15), 0]) (w := (MoeGemm.count k 15)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1279) (ns := [31, 8]) (w := 8) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1280) (ns := [8, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1281) (ns := [(MoeGemm.count k 7), (MoeGemm.count k 15), 0]) (w := (MoeGemm.count k 15)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1282) (ns := [(MoeGemm.count k 17), (MoeGemm.count k 16), 1]) (w := (MoeGemm.count k 17)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := ((1075, (MoeGemm.count k 17)) :: (1074, (MoeGemm.count k 15)) :: (1073, 0) :: (1063, 0) :: (1057, 0) :: (1053, 1) :: (5, (k.arg 1)) :: (14, w) :: (17, (w - 4)) :: (1014, t.1) :: (1015, (2097152 * (w - 4))) :: (1029, 4398049132544) :: (1035, (adr t.1 (rowAt w (ln t)))) :: (1037, (adr t.1 ((rowAt w (ln t)) + 1024))) :: (1039, (adr t.1 ((rowAt w (ln t)) + 4096))) :: (1041, (adr t.1 ((rowAt w (ln t)) + 5120))) :: (1049, 1) :: (1050, 32) :: (1045, it) :: (1047, i) :: (1044, 31) :: (1051, (pre k 31)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 1283) (ns := [(MoeGemm.count k 19), (MoeGemm.count k 18), 1]) (w := (MoeGemm.count k 19)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1284) (ns := [(MoeGemm.count k 17), (MoeGemm.count k 19), 0]) (w := (MoeGemm.count k 19)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1285) (ns := [(MoeGemm.count k 21), (MoeGemm.count k 20), 1]) (w := (MoeGemm.count k 21)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1286) (ns := [(MoeGemm.count k 23), (MoeGemm.count k 22), 1]) (w := (MoeGemm.count k 23)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1287) (ns := [(MoeGemm.count k 21), (MoeGemm.count k 23), 0]) (w := (MoeGemm.count k 23)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1288) (ns := [(MoeGemm.count k 19), (MoeGemm.count k 23), 0]) (w := (MoeGemm.count k 23)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1289) (ns := [(MoeGemm.count k 25), (MoeGemm.count k 24), 1]) (w := (MoeGemm.count k 25)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1290) (ns := [(MoeGemm.count k 27), (MoeGemm.count k 26), 1]) (w := (MoeGemm.count k 27)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1291) (ns := [(MoeGemm.count k 25), (MoeGemm.count k 27), 0]) (w := (MoeGemm.count k 27)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1292) (ns := [(MoeGemm.count k 29), (MoeGemm.count k 28), 1]) (w := (MoeGemm.count k 29)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1293) (ns := [(MoeGemm.count k 31), (MoeGemm.count k 30), 1]) (w := (MoeGemm.count k 31)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1294) (ns := [(MoeGemm.count k 29), (MoeGemm.count k 31), 0]) (w := (MoeGemm.count k 31)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1295) (ns := [(MoeGemm.count k 27), (MoeGemm.count k 31), 0]) (w := (MoeGemm.count k 31)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1296) (ns := [(MoeGemm.count k 23), (MoeGemm.count k 31), 0]) (w := (MoeGemm.count k 31)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1297) (ns := [31, 16]) (w := 16) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1298) (ns := [16, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1299) (ns := [(MoeGemm.count k 15), (MoeGemm.count k 31), 0]) (w := (MoeGemm.count k 31)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1300) (ns := [(MoeGemm.count k 31), 127]) (w := ((MoeGemm.count k 31) + 127)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1301) (ns := [((MoeGemm.count k 31) + 127), 7]) (w := (mbs k 31)) (h.text t) rfl rfl rfl rfl rfl ((a_shr_div (P := 128) (by decide)).trans (by unfold mbs; omega)) ?_
  refine Go.alu (pc := 1302) (ns := [(mbs k 31), (pre k 31)]) (w := (pre k 32)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1303) (ns := [(pre k 32), 5]) (w := (32 * (pre k 32))) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 32) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1304) (ns := [i, (32 * (pre k 32))]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_ltu ..).trans (ind_zero (by omega))) ?_
  refine Go.past (pc := 1305) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1306) (ns := [31, 1]) (w := 32) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := ((1044, 32) :: (1043, (pre k 32)) :: (5, (k.arg 1)) :: (14, w) :: (17, (w - 4)) :: (1014, t.1) :: (1015, (2097152 * (w - 4))) :: (1029, 4398049132544) :: (1035, (adr t.1 (rowAt w (ln t)))) :: (1037, (adr t.1 ((rowAt w (ln t)) + 1024))) :: (1039, (adr t.1 ((rowAt w (ln t)) + 4096))) :: (1041, (adr t.1 ((rowAt w (ln t)) + 5120))) :: (1049, 1) :: (1050, 32) :: (1045, it) :: (1047, i) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 1307) (ns := [32, 32]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_eq ..).trans (ind_one (by omega))) ?_
  refine Go.alu (pc := 1308) (ns := [(pre k 32)]) (w := (pre k 32)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1309) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.taken (pc := 1327) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(14, w), (17, (w - 4))]) ⟨rfl, rfl, trivial⟩ ?_
  exact cont

theorem w3_place (h : Setup k d) {m : Nat} {i G it μ ρ X Y : Nat} (hb : i < 2 ^ 30) (hG : Here k i G) (hT : TileAt k i G μ ρ X Y) {w : Nat}
    (cont : Go k d t n 1328 m 4 ((1050, G) :: (1043, (pre k G)) :: (1110, ((ρ / (16 * μ) * 16 + ρ % (16 * μ) % 16))) :: (1107, ((ρ % (16 * μ) / 16))) :: (5, (k.arg 1)) :: (14, w) :: (17, (w - 4)) :: (1014, t.1) :: (1015, (2097152 * (w - 4))) :: (1029, 4398049132544) :: (1035, (adr t.1 (rowAt w (ln t)))) :: (1037, (adr t.1 ((rowAt w (ln t)) + 1024))) :: (1039, (adr t.1 ((rowAt w (ln t)) + 4096))) :: (1041, (adr t.1 ((rowAt w (ln t)) + 5120))) :: (1045, it) :: cnts k) F) :
    Go k d t (n + 17) 1311 m 4 ((5, (k.arg 1)) :: (14, w) :: (17, (w - 4)) :: (1014, t.1) :: (1015, (2097152 * (w - 4))) :: (1029, 4398049132544) :: (1035, (adr t.1 (rowAt w (ln t)))) :: (1037, (adr t.1 ((rowAt w (ln t)) + 1024))) :: (1039, (adr t.1 ((rowAt w (ln t)) + 4096))) :: (1041, (adr t.1 ((rowAt w (ln t)) + 5120))) :: (1045, it) :: (1047, i) :: (1044, G) :: (1051, (pre k G)) :: (1094, (mbs k G)) :: cnts k) (F) := by
  have hG1 := hG.lt; have hG2 := hT.low; have hG3 := hT.yb; have hG4 := roomM h; have hG5 := hT.eY; have hG6 := h.host.room; have hG7 := hT.em; have hG8 := hT.er; have hG9 := hT.eX
  have hB1 := hT.pos; have hB2 := hT.rlt; have hB3 := hT.mle; have hB4 := hT.q; have hB5 := hT.row; have hB6 := hG.lo; have hB7 : k.arg 1 = M k := rfl; have hB9 : G * k.arg 1 = G * M k := rfl; have hB8 : 0 < 16 * μ := by omega
  have hD : ρ / (16 * μ) * (16 * μ) + ρ % (16 * μ) = ρ := by rw [Nat.mul_comm]; exact Nat.div_add_mod ρ (16 * μ)
  have hE := Nat.mod_lt ρ hB8
  refine Go.alu (pc := 1311) (ns := [(pre k G), 5]) (w := (32 * (pre k G))) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 32) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1312) (ns := [i, (32 * (pre k G))]) (w := ρ) (h.text t) rfl rfl rfl rfl rfl ((a_sub_nat (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 1313) (ns := [(mbs k G), 4]) (w := ((16 * μ))) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 16) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1314) (ns := [ρ, ((16 * μ))]) (w := ((ρ / (16 * μ)))) (h.text t) rfl rfl rfl rfl (div_ok (by omega)) ((a_div_nat (by omega) (by omega)).trans rfl) ?_
  refine Go.alu (pc := 1315) (ns := [((ρ / (16 * μ))), 4]) (w := (16 * (ρ / (16 * μ)))) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 16) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1316) (ns := [((ρ / (16 * μ))), ((16 * μ))]) (w := (((ρ / (16 * μ)) * (16 * μ)))) (h.text t) rfl rfl rfl rfl rfl ((a_mul ..).trans (Nat.mod_eq_of_lt (by omega))) ?_
  refine Go.alu (pc := 1317) (ns := [ρ, (((ρ / (16 * μ)) * (16 * μ)))]) (w := ((ρ % (16 * μ)))) (h.text t) rfl rfl rfl rfl rfl ((a_sub_nat (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 1318) (ns := [32, (16 * (ρ / (16 * μ)))]) (w := ((32 - 16 * (ρ / (16 * μ))))) (h.text t) rfl rfl rfl rfl rfl ((a_sub_nat (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 1319) (ns := [((32 - 16 * (ρ / (16 * μ)))), 16]) (w := 16) (h.text t) rfl rfl rfl rfl rfl ((a_min (by omega) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1320) (ns := [((ρ % (16 * μ))), 16]) (w := ((ρ % (16 * μ) / 16))) (h.text t) rfl rfl rfl rfl rfl ((a_div_nat (by omega) (by omega)).trans rfl) ?_
  refine Go.alu (pc := 1321) (ns := [((ρ % (16 * μ) / 16)), 16]) (w := (16 * (ρ % (16 * μ) / 16))) (h.text t) rfl rfl rfl rfl rfl ((a_mul ..).trans (by omega)) ?_
  refine Go.alu (pc := 1322) (ns := [((ρ % (16 * μ))), (16 * (ρ % (16 * μ) / 16))]) (w := ((ρ % (16 * μ) % 16))) (h.text t) rfl rfl rfl rfl rfl ((a_sub_nat (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 1323) (ns := [(16 * (ρ / (16 * μ))), ((ρ % (16 * μ) % 16))]) (w := ((ρ / (16 * μ) * 16 + ρ % (16 * μ) % 16))) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1324) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1325) (ns := [(pre k G)]) (w := (pre k G)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1326) (ns := [G]) (w := G) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1327) (h.text t) rfl rfl rfl rfl ?_
  refine Go.sel (b' := ((1050, G) :: (1043, (pre k G)) :: (1110, ((ρ / (16 * μ) * 16 + ρ % (16 * μ) % 16))) :: (1107, ((ρ % (16 * μ) / 16))) :: (5, (k.arg 1)) :: (14, w) :: (17, (w - 4)) :: (1014, t.1) :: (1015, (2097152 * (w - 4))) :: (1029, 4398049132544) :: (1035, (adr t.1 (rowAt w (ln t)))) :: (1037, (adr t.1 ((rowAt w (ln t)) + 1024))) :: (1039, (adr t.1 ((rowAt w (ln t)) + 4096))) :: (1041, (adr t.1 ((rowAt w (ln t)) + 5120))) :: (1045, it) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

theorem w3_again (h : Setup k d) {m : Nat} {G it w : Nat}
    (cont : Go k d t n 1251 m 4 ((1042, it) :: (1044, G) :: (5, (k.arg 1)) :: (14, w) :: (17, (w - 4)) :: (1014, t.1) :: (1015, (2097152 * (w - 4))) :: (1029, 4398049132544) :: (1035, (adr t.1 (rowAt w (ln t)))) :: (1037, (adr t.1 ((rowAt w (ln t)) + 1024))) :: (1039, (adr t.1 ((rowAt w (ln t)) + 4096))) :: (1041, (adr t.1 ((rowAt w (ln t)) + 5120))) :: (1043, (pre k G)) :: cnts k) F) :
    Go k d t (n + 3) 1727 m 4 ((5, (k.arg 1)) :: (14, w) :: (17, (w - 4)) :: (1014, t.1) :: (1015, (2097152 * (w - 4))) :: (1029, 4398049132544) :: (1035, (adr t.1 (rowAt w (ln t)))) :: (1037, (adr t.1 ((rowAt w (ln t)) + 1024))) :: (1039, (adr t.1 ((rowAt w (ln t)) + 4096))) :: (1041, (adr t.1 ((rowAt w (ln t)) + 5120))) :: (1043, (pre k G)) :: (1045, it) :: (1050, G) :: cnts k) (F) := by
  refine Go.alu (pc := 1727) (ns := [G]) (w := G) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1728) (ns := [it]) (w := it) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.jump (pc := 1729) (h.text t) rfl rfl ?_
  refine Go.sel (b' := ((1042, it) :: (1044, G) :: (5, (k.arg 1)) :: (14, w) :: (17, (w - 4)) :: (1014, t.1) :: (1015, (2097152 * (w - 4))) :: (1029, 4398049132544) :: (1035, (adr t.1 (rowAt w (ln t)))) :: (1037, (adr t.1 ((rowAt w (ln t)) + 1024))) :: (1039, (adr t.1 ((rowAt w (ln t)) + 4096))) :: (1041, (adr t.1 ((rowAt w (ln t)) + 5120))) :: (1043, (pre k G)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

theorem w3_enter (h : Setup k d) {m q : Nat} {w : Nat} (hw : 4 ≤ w ∧ w < 8)
    (cont : Go k d t n 1251 m 4 ((1044, 0) :: (1043, 0) :: (1042, 4294967295) :: (1041, (adr t.1 ((rowAt w (ln t)) + 5120))) :: (1039, (adr t.1 ((rowAt w (ln t)) + 4096))) :: (1037, (adr t.1 ((rowAt w (ln t)) + 1024))) :: (1035, (adr t.1 (rowAt w (ln t)))) :: (1029, 4398049132544) :: (1015, (2097152 * (w - 4))) :: (1014, t.1) :: (5, (k.arg 1)) :: (14, w) :: (17, (w - 4)) :: cnts k) F) :
    Go k d t (n + 37) 1213 m 4 ((5, (k.arg 1)) :: (14, w) :: (16, (ln t)) :: (17, (w - 4)) :: (3, t.1) :: (10, 2621440) :: cnts k) (⟨0, q, m, .ptr⟩ :: F) := by
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  have hr0 : rowAt w (ln t) + 16 ≤ 4096 := (rowAt_lt hl).1
  have hxo : ((4 * (w % 2) + ln t / 8) ^^^ (ln t % 8)) < 2 ^ 3 := Nat.xor_lt_two_pow (by omega) (by omega)
  refine Go.alu (pc := 1213) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 1214) (ns := [(adr t.1 0), 213232]) (w := (adr t.1 213232)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 1215) (ns := [(adr t.1 213232)]) (w := (adr t.1 213232)) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.ptr (pc := 1216) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) (ptr_dead h) fun v1012 hv => ?_
  refine Go.alu (pc := 1217) (ns := [v1012, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_eq ..).trans (ind_one (by omega))) ?_
  refine Go.taken (pc := 1218) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1220) (ns := [t.1]) (w := t.1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1221) (ns := [(w - 4), 21]) (w := (2097152 * (w - 4))) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 2097152) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1222) (ns := [(ln t), 7]) (w := (ln t % 8)) (h.text t) rfl rfl rfl rfl rfl ((a_low (k := 3) rfl (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1223) (ns := [w, 2]) (w := (4 * w)) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 4) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1224) (ns := [(4 * w), 4]) (w := (4 * (w % 2))) (h.text t) rfl rfl rfl rfl rfl ((a_bit (k := 2) rfl (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1225) (ns := [(ln t), 3]) (w := (ln t / 8)) (h.text t) rfl rfl rfl rfl rfl ((a_shr_div (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1226) (ns := [(4 * (w % 2)), (ln t / 8)]) (w := (4 * (w % 2) + (ln t / 8))) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1227) (ns := [(ln t), 7]) (w := (128 * (ln t))) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 128) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1228) (ns := [(128 * (ln t)), 896]) (w := (128 * (ln t % 8))) (h.text t) rfl rfl rfl rfl rfl (aMid (z := ln t) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1229) (ns := [(4 * (w % 2) + (ln t / 8)), (ln t % 8)]) (w := (((4 * (w % 2) + ln t / 8) ^^^ (ln t % 8)))) (h.text t) rfl rfl rfl rfl rfl ((a_xor (by omega) (by omega)).trans rfl) ?_
  refine Go.alu (pc := 1230) (ns := [(((4 * (w % 2) + ln t / 8) ^^^ (ln t % 8))), 4]) (w := (16 * ((4 * (w % 2) + ln t / 8) ^^^ (ln t % 8)))) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 16) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1231) (ns := [(16 * ((4 * (w % 2) + ln t / 8) ^^^ (ln t % 8))), (128 * (ln t % 8))]) (w := (16 * ((4 * (w % 2) + ln t / 8) ^^^ (ln t % 8)) + 128 * (ln t % 8))) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1232) (ns := [2621440, 0]) (w := 2621440) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1233) (ns := [2621440, 16777216]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1234) (ns := [2621440, 4398046511104]) (w := 4398049132544) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1235) (ns := [4398049132544, 18446744073709551615, 1]) (w := 4398049132544) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1236) (ns := [w, 10]) (w := (1024 * w)) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 1024) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1237) (ns := [(1024 * w), 2048]) (w := (2048 * (w / 2 % 2))) (h.text t) rfl rfl rfl rfl rfl ((a_bit (k := 11) rfl (by decide)).trans (by omega)) ?_
  refine Go.sel (b' := ((1031, (2048 * (w / 2 % 2))) :: (1029, 4398049132544) :: (1025, (16 * ((4 * (w % 2) + ln t / 8) ^^^ (ln t % 8)) + 128 * (ln t % 8))) :: (1015, (2097152 * (w - 4))) :: (1014, t.1) :: (5, (k.arg 1)) :: (14, w) :: (17, (w - 4)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 1238) (ns := [(16 * ((4 * (w % 2) + ln t / 8) ^^^ (ln t % 8)) + 128 * (ln t % 8)), (2048 * (w / 2 % 2))]) (w := (rowAt w (ln t))) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by unfold rowAt; omega)) ?_
  refine Go.alu (pc := 1239) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 1240) (ns := [(adr t.1 0), (rowAt w (ln t))]) (w := (adr t.1 (rowAt w (ln t)))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 1241) (ns := [(adr t.1 (rowAt w (ln t)))]) (w := (adr t.1 (rowAt w (ln t)))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.alu (pc := 1242) (ns := [(adr t.1 (rowAt w (ln t))), 1024]) (w := (adr t.1 ((rowAt w (ln t)) + 1024))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 1243) (ns := [(adr t.1 ((rowAt w (ln t)) + 1024))]) (w := (adr t.1 ((rowAt w (ln t)) + 1024))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.alu (pc := 1244) (ns := [(adr t.1 (rowAt w (ln t))), 4096]) (w := (adr t.1 ((rowAt w (ln t)) + 4096))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 1245) (ns := [(adr t.1 ((rowAt w (ln t)) + 4096))]) (w := (adr t.1 ((rowAt w (ln t)) + 4096))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.alu (pc := 1246) (ns := [(adr t.1 (rowAt w (ln t))), 5120]) (w := (adr t.1 ((rowAt w (ln t)) + 5120))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 1247) (ns := [(adr t.1 ((rowAt w (ln t)) + 5120))]) (w := (adr t.1 ((rowAt w (ln t)) + 5120))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.alu (pc := 1248) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1249) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1250) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := ((1044, 0) :: (1043, 0) :: (1042, 4294967295) :: (1041, (adr t.1 ((rowAt w (ln t)) + 5120))) :: (1039, (adr t.1 ((rowAt w (ln t)) + 4096))) :: (1037, (adr t.1 ((rowAt w (ln t)) + 1024))) :: (1035, (adr t.1 (rowAt w (ln t)))) :: (1029, 4398049132544) :: (1015, (2097152 * (w - 4))) :: (1014, t.1) :: (5, (k.arg 1)) :: (14, w) :: (17, (w - 4)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

theorem w3_drain4 (h : Setup k d) {m q : Nat}
    (cont : Go k d t n 1733 m 4 [(14, 4)] F) :
    Go k d t (n + 3) 1730 m 4 [(14, 4), (17, 0)] (⟨1, q, m, .waitRead 0⟩ :: F) := by
  refine Go.alu (pc := 1730) (ns := [0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1731) (h.text t) rfl rfl rfl rfl ?_
  refine Go.waitRead (pc := 1732) h rfl rfl (by first | rfl | omega) ?_
  refine Go.sel (b' := [(14, 4)]) ⟨rfl, trivial⟩ ?_
  exact cont

theorem w3_drain5 (h : Setup k d) {m w : Nat} (hw : 4 < w ∧ w < 8)
    (cont : Go k d t n 1733 m 4 [(14, w)] F) :
    Go k d t (n + 2) 1730 m 4 [(14, w), (17, (w - 4))] (F) := by
  refine Go.alu (pc := 1730) (ns := [(w - 4), 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.taken (pc := 1731) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(14, w)]) ⟨rfl, trivial⟩ ?_
  exact cont

end
end Lachesis.MoeGemm
