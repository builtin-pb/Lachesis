import Kernels.MoeGemm.Walk

/-! # The relay of FULL completions

Written by `scripts/walkr.py`. -/

namespace Lachesis.MoeGemm
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {n : Nat} {F : List Entry}

theorem wR_head (h : Setup k d) {m : Nat} {i G it : Nat} (hi : i = t.1.val + 148 * it) (hb : i < 2 ^ 30) {P : Nat}
    (cont : Go k d t n 1104 m 4 ((910, i) :: (14, 1) :: (905, t.1) :: (909, 0) :: (908, P) :: (907, it) :: (906, G) :: (904, (pre k G)) :: cnts k) F) :
    Go k d t (n + 1) 1103 m 4 ((14, 1) :: (905, t.1) :: (909, 0) :: (908, P) :: (907, it) :: (906, G) :: (904, (pre k G)) :: cnts k) (F) := by
  have hA := arg_lt h; have hc := t.1.isLt
  refine Go.alu (pc := 1103) (ns := [it, 148, t.1]) (w := i) (h.text t) rfl rfl rfl rfl rfl ((a_mad ..).trans (by omega)) ?_
  refine Go.sel (b' := ((910, i) :: (14, 1) :: (905, t.1) :: (909, 0) :: (908, P) :: (907, it) :: (906, G) :: (904, (pre k G)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

theorem wR_found (h : Setup k d) {m : Nat} {i G it : Nat} (hi : i = t.1.val + 148 * it) (hb : i < 2 ^ 30) {P : Nat} (hG : G < 32) (hh : i < 32 * pre k (G + 1))
    (cont : Go k d t n 1151 m 4 ((14, 1) :: (905, t.1) :: (909, 0) :: (908, P) :: (907, it) :: (906, G) :: (904, (pre k G)) :: cnts k) F) :
    Go k d t (n + 47) 1104 m 4 ((14, 1) :: (905, t.1) :: (909, 0) :: (908, P) :: (907, it) :: (910, i) :: (906, G) :: (904, (pre k G)) :: cnts k) (F) := by
  have hA := arg_lt h; have hc := t.1.isLt
  have hp : pre k (G + 1) = pre k G + mbs k G := rfl; have hs := pre_small h (g := G + 1) (by omega); have hn := count_lt h (g := G) (by omega); have hm := roomM h
  refine Go.alu (pc := 1104) (ns := [G, 1]) (w := ((G / 2 ^ 0 % 2 * 2 ^ 0))) (h.text t) rfl rfl rfl rfl rfl (a_bit (k := 0) rfl (by decide)) ?_
  refine Go.alu (pc := 1105) (ns := [((G / 2 ^ 0 % 2 * 2 ^ 0)), 0]) (w := (G % 2)) (h.text t) rfl rfl rfl rfl rfl bit_ne ?_
  refine Go.alu (pc := 1106) (ns := [(MoeGemm.count k 1), (MoeGemm.count k 0), (G % 2)]) (w := (MoeGemm.count k (0 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 0)) ?_
  refine Go.alu (pc := 1107) (ns := [(MoeGemm.count k 3), (MoeGemm.count k 2), (G % 2)]) (w := (MoeGemm.count k (2 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 2)) ?_
  refine Go.alu (pc := 1108) (ns := [G, 2]) (w := ((G / 2 ^ 1 % 2 * 2 ^ 1))) (h.text t) rfl rfl rfl rfl rfl (a_bit (k := 1) rfl (by decide)) ?_
  refine Go.alu (pc := 1109) (ns := [((G / 2 ^ 1 % 2 * 2 ^ 1)), 0]) (w := (1 - G / 2 ^ 1 % 2)) (h.text t) rfl rfl rfl rfl rfl bit_eq ?_
  refine Go.alu (pc := 1110) (ns := [(MoeGemm.count k (0 + G % 2)), (MoeGemm.count k (2 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemm.count k (0 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 0) (i := 1)) ?_
  refine Go.alu (pc := 1111) (ns := [(MoeGemm.count k 5), (MoeGemm.count k 4), (G % 2)]) (w := (MoeGemm.count k (4 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 4)) ?_
  refine Go.alu (pc := 1112) (ns := [(MoeGemm.count k 7), (MoeGemm.count k 6), (G % 2)]) (w := (MoeGemm.count k (6 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 6)) ?_
  refine Go.alu (pc := 1113) (ns := [(MoeGemm.count k (4 + G % 2)), (MoeGemm.count k (6 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemm.count k (4 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 4) (i := 1)) ?_
  refine Go.alu (pc := 1114) (ns := [G, 4]) (w := ((G / 2 ^ 2 % 2 * 2 ^ 2))) (h.text t) rfl rfl rfl rfl rfl (a_bit (k := 2) rfl (by decide)) ?_
  refine Go.alu (pc := 1115) (ns := [((G / 2 ^ 2 % 2 * 2 ^ 2)), 0]) (w := (1 - G / 2 ^ 2 % 2)) (h.text t) rfl rfl rfl rfl rfl bit_eq ?_
  refine Go.alu (pc := 1116) (ns := [(MoeGemm.count k (0 + G % 4)), (MoeGemm.count k (4 + G % 4)), (1 - G / 2 ^ 2 % 2)]) (w := (MoeGemm.count k (0 + G % 8))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 0) (i := 2)) ?_
  refine Go.alu (pc := 1117) (ns := [(MoeGemm.count k 9), (MoeGemm.count k 8), (G % 2)]) (w := (MoeGemm.count k (8 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 8)) ?_
  refine Go.alu (pc := 1118) (ns := [(MoeGemm.count k 11), (MoeGemm.count k 10), (G % 2)]) (w := (MoeGemm.count k (10 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 10)) ?_
  refine Go.alu (pc := 1119) (ns := [(MoeGemm.count k (8 + G % 2)), (MoeGemm.count k (10 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemm.count k (8 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 8) (i := 1)) ?_
  refine Go.alu (pc := 1120) (ns := [(MoeGemm.count k 13), (MoeGemm.count k 12), (G % 2)]) (w := (MoeGemm.count k (12 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 12)) ?_
  refine Go.alu (pc := 1121) (ns := [(MoeGemm.count k 15), (MoeGemm.count k 14), (G % 2)]) (w := (MoeGemm.count k (14 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 14)) ?_
  refine Go.alu (pc := 1122) (ns := [(MoeGemm.count k (12 + G % 2)), (MoeGemm.count k (14 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemm.count k (12 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 12) (i := 1)) ?_
  refine Go.alu (pc := 1123) (ns := [(MoeGemm.count k (8 + G % 4)), (MoeGemm.count k (12 + G % 4)), (1 - G / 2 ^ 2 % 2)]) (w := (MoeGemm.count k (8 + G % 8))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 8) (i := 2)) ?_
  refine Go.alu (pc := 1124) (ns := [G, 8]) (w := ((G / 2 ^ 3 % 2 * 2 ^ 3))) (h.text t) rfl rfl rfl rfl rfl (a_bit (k := 3) rfl (by decide)) ?_
  refine Go.alu (pc := 1125) (ns := [((G / 2 ^ 3 % 2 * 2 ^ 3)), 0]) (w := (1 - G / 2 ^ 3 % 2)) (h.text t) rfl rfl rfl rfl rfl bit_eq ?_
  refine Go.alu (pc := 1126) (ns := [(MoeGemm.count k (0 + G % 8)), (MoeGemm.count k (8 + G % 8)), (1 - G / 2 ^ 3 % 2)]) (w := (MoeGemm.count k (0 + G % 16))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 0) (i := 3)) ?_
  refine Go.alu (pc := 1127) (ns := [(MoeGemm.count k 17), (MoeGemm.count k 16), (G % 2)]) (w := (MoeGemm.count k (16 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 16)) ?_
  refine Go.sel (b' := ((934, (MoeGemm.count k (16 + G % 2))) :: (933, (MoeGemm.count k (0 + G % 16))) :: (932, (1 - G / 2 ^ 3 % 2)) :: (922, (1 - G / 2 ^ 2 % 2)) :: (916, (1 - G / 2 ^ 1 % 2)) :: (912, (G % 2)) :: (14, 1) :: (905, t.1) :: (909, 0) :: (908, P) :: (907, it) :: (910, i) :: (906, G) :: (904, (pre k G)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 1128) (ns := [(MoeGemm.count k 19), (MoeGemm.count k 18), (G % 2)]) (w := (MoeGemm.count k (18 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 18)) ?_
  refine Go.alu (pc := 1129) (ns := [(MoeGemm.count k (16 + G % 2)), (MoeGemm.count k (18 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemm.count k (16 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 16) (i := 1)) ?_
  refine Go.alu (pc := 1130) (ns := [(MoeGemm.count k 21), (MoeGemm.count k 20), (G % 2)]) (w := (MoeGemm.count k (20 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 20)) ?_
  refine Go.alu (pc := 1131) (ns := [(MoeGemm.count k 23), (MoeGemm.count k 22), (G % 2)]) (w := (MoeGemm.count k (22 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 22)) ?_
  refine Go.alu (pc := 1132) (ns := [(MoeGemm.count k (20 + G % 2)), (MoeGemm.count k (22 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemm.count k (20 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 20) (i := 1)) ?_
  refine Go.alu (pc := 1133) (ns := [(MoeGemm.count k (16 + G % 4)), (MoeGemm.count k (20 + G % 4)), (1 - G / 2 ^ 2 % 2)]) (w := (MoeGemm.count k (16 + G % 8))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 16) (i := 2)) ?_
  refine Go.alu (pc := 1134) (ns := [(MoeGemm.count k 25), (MoeGemm.count k 24), (G % 2)]) (w := (MoeGemm.count k (24 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 24)) ?_
  refine Go.alu (pc := 1135) (ns := [(MoeGemm.count k 27), (MoeGemm.count k 26), (G % 2)]) (w := (MoeGemm.count k (26 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 26)) ?_
  refine Go.alu (pc := 1136) (ns := [(MoeGemm.count k (24 + G % 2)), (MoeGemm.count k (26 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemm.count k (24 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 24) (i := 1)) ?_
  refine Go.alu (pc := 1137) (ns := [(MoeGemm.count k 29), (MoeGemm.count k 28), (G % 2)]) (w := (MoeGemm.count k (28 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 28)) ?_
  refine Go.alu (pc := 1138) (ns := [(MoeGemm.count k 31), (MoeGemm.count k 30), (G % 2)]) (w := (MoeGemm.count k (30 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 30)) ?_
  refine Go.alu (pc := 1139) (ns := [(MoeGemm.count k (28 + G % 2)), (MoeGemm.count k (30 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemm.count k (28 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 28) (i := 1)) ?_
  refine Go.alu (pc := 1140) (ns := [(MoeGemm.count k (24 + G % 4)), (MoeGemm.count k (28 + G % 4)), (1 - G / 2 ^ 2 % 2)]) (w := (MoeGemm.count k (24 + G % 8))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 24) (i := 2)) ?_
  refine Go.alu (pc := 1141) (ns := [(MoeGemm.count k (16 + G % 8)), (MoeGemm.count k (24 + G % 8)), (1 - G / 2 ^ 3 % 2)]) (w := (MoeGemm.count k (16 + G % 16))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 16) (i := 3)) ?_
  refine Go.alu (pc := 1142) (ns := [G, 16]) (w := ((G / 2 ^ 4 % 2 * 2 ^ 4))) (h.text t) rfl rfl rfl rfl rfl (a_bit (k := 4) rfl (by decide)) ?_
  refine Go.alu (pc := 1143) (ns := [((G / 2 ^ 4 % 2 * 2 ^ 4)), 0]) (w := (1 - G / 2 ^ 4 % 2)) (h.text t) rfl rfl rfl rfl rfl bit_eq ?_
  refine Go.alu (pc := 1144) (ns := [(MoeGemm.count k (0 + G % 16)), (MoeGemm.count k (16 + G % 16)), (1 - G / 2 ^ 4 % 2)]) (w := (MoeGemm.count k G)) (h.text t) rfl rfl rfl rfl rfl ((pick_bit (f := MoeGemm.count k) (b := 0) (i := 4)).trans (congrArg (MoeGemm.count k) (by omega))) ?_
  refine Go.alu (pc := 1145) (ns := [(MoeGemm.count k G), 127]) (w := ((MoeGemm.count k G) + 127)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1146) (ns := [((MoeGemm.count k G) + 127), 7]) (w := (mbs k G)) (h.text t) rfl rfl rfl rfl rfl ((a_shr_div (P := 128) (by decide)).trans (by unfold mbs; omega)) ?_
  refine Go.alu (pc := 1147) (ns := [(mbs k G), (pre k G)]) (w := (pre k (G + 1))) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1148) (ns := [(pre k (G + 1)), 5]) (w := (32 * (pre k (G + 1)))) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 32) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1149) (ns := [i, (32 * (pre k (G + 1)))]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_geu ..).trans (ind_zero (by omega))) ?_
  refine Go.past (pc := 1150) (h.text t) rfl rfl rfl rfl ?_
  refine Go.sel (b' := ((14, 1) :: (905, t.1) :: (909, 0) :: (908, P) :: (907, it) :: (906, G) :: (904, (pre k G)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

theorem wR_next (h : Setup k d) {m : Nat} {i G it : Nat} (hi : i = t.1.val + 148 * it) (hb : i < 2 ^ 30) {P : Nat} (hG : G + 1 < 32) (hh : 32 * pre k (G + 1) ≤ i)
    (cont : Go k d t n 1104 m 4 ((904, (pre k (G + 1))) :: (906, (G + 1)) :: (14, 1) :: (905, t.1) :: (909, 0) :: (908, P) :: (907, it) :: (910, i) :: cnts k) F) :
    Go k d t (n + 52) 1104 m 4 ((14, 1) :: (905, t.1) :: (909, 0) :: (908, P) :: (907, it) :: (910, i) :: (906, G) :: (904, (pre k G)) :: cnts k) (F) := by
  have hA := arg_lt h; have hc := t.1.isLt
  have hp : pre k (G + 1) = pre k G + mbs k G := rfl; have hs := pre_small h (g := G + 1) (by omega); have hn := count_lt h (g := G) (by omega); have hm := roomM h
  refine Go.alu (pc := 1104) (ns := [G, 1]) (w := ((G / 2 ^ 0 % 2 * 2 ^ 0))) (h.text t) rfl rfl rfl rfl rfl (a_bit (k := 0) rfl (by decide)) ?_
  refine Go.alu (pc := 1105) (ns := [((G / 2 ^ 0 % 2 * 2 ^ 0)), 0]) (w := (G % 2)) (h.text t) rfl rfl rfl rfl rfl bit_ne ?_
  refine Go.alu (pc := 1106) (ns := [(MoeGemm.count k 1), (MoeGemm.count k 0), (G % 2)]) (w := (MoeGemm.count k (0 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 0)) ?_
  refine Go.alu (pc := 1107) (ns := [(MoeGemm.count k 3), (MoeGemm.count k 2), (G % 2)]) (w := (MoeGemm.count k (2 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 2)) ?_
  refine Go.alu (pc := 1108) (ns := [G, 2]) (w := ((G / 2 ^ 1 % 2 * 2 ^ 1))) (h.text t) rfl rfl rfl rfl rfl (a_bit (k := 1) rfl (by decide)) ?_
  refine Go.alu (pc := 1109) (ns := [((G / 2 ^ 1 % 2 * 2 ^ 1)), 0]) (w := (1 - G / 2 ^ 1 % 2)) (h.text t) rfl rfl rfl rfl rfl bit_eq ?_
  refine Go.alu (pc := 1110) (ns := [(MoeGemm.count k (0 + G % 2)), (MoeGemm.count k (2 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemm.count k (0 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 0) (i := 1)) ?_
  refine Go.alu (pc := 1111) (ns := [(MoeGemm.count k 5), (MoeGemm.count k 4), (G % 2)]) (w := (MoeGemm.count k (4 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 4)) ?_
  refine Go.alu (pc := 1112) (ns := [(MoeGemm.count k 7), (MoeGemm.count k 6), (G % 2)]) (w := (MoeGemm.count k (6 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 6)) ?_
  refine Go.alu (pc := 1113) (ns := [(MoeGemm.count k (4 + G % 2)), (MoeGemm.count k (6 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemm.count k (4 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 4) (i := 1)) ?_
  refine Go.alu (pc := 1114) (ns := [G, 4]) (w := ((G / 2 ^ 2 % 2 * 2 ^ 2))) (h.text t) rfl rfl rfl rfl rfl (a_bit (k := 2) rfl (by decide)) ?_
  refine Go.alu (pc := 1115) (ns := [((G / 2 ^ 2 % 2 * 2 ^ 2)), 0]) (w := (1 - G / 2 ^ 2 % 2)) (h.text t) rfl rfl rfl rfl rfl bit_eq ?_
  refine Go.alu (pc := 1116) (ns := [(MoeGemm.count k (0 + G % 4)), (MoeGemm.count k (4 + G % 4)), (1 - G / 2 ^ 2 % 2)]) (w := (MoeGemm.count k (0 + G % 8))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 0) (i := 2)) ?_
  refine Go.alu (pc := 1117) (ns := [(MoeGemm.count k 9), (MoeGemm.count k 8), (G % 2)]) (w := (MoeGemm.count k (8 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 8)) ?_
  refine Go.alu (pc := 1118) (ns := [(MoeGemm.count k 11), (MoeGemm.count k 10), (G % 2)]) (w := (MoeGemm.count k (10 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 10)) ?_
  refine Go.alu (pc := 1119) (ns := [(MoeGemm.count k (8 + G % 2)), (MoeGemm.count k (10 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemm.count k (8 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 8) (i := 1)) ?_
  refine Go.alu (pc := 1120) (ns := [(MoeGemm.count k 13), (MoeGemm.count k 12), (G % 2)]) (w := (MoeGemm.count k (12 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 12)) ?_
  refine Go.alu (pc := 1121) (ns := [(MoeGemm.count k 15), (MoeGemm.count k 14), (G % 2)]) (w := (MoeGemm.count k (14 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 14)) ?_
  refine Go.alu (pc := 1122) (ns := [(MoeGemm.count k (12 + G % 2)), (MoeGemm.count k (14 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemm.count k (12 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 12) (i := 1)) ?_
  refine Go.alu (pc := 1123) (ns := [(MoeGemm.count k (8 + G % 4)), (MoeGemm.count k (12 + G % 4)), (1 - G / 2 ^ 2 % 2)]) (w := (MoeGemm.count k (8 + G % 8))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 8) (i := 2)) ?_
  refine Go.alu (pc := 1124) (ns := [G, 8]) (w := ((G / 2 ^ 3 % 2 * 2 ^ 3))) (h.text t) rfl rfl rfl rfl rfl (a_bit (k := 3) rfl (by decide)) ?_
  refine Go.alu (pc := 1125) (ns := [((G / 2 ^ 3 % 2 * 2 ^ 3)), 0]) (w := (1 - G / 2 ^ 3 % 2)) (h.text t) rfl rfl rfl rfl rfl bit_eq ?_
  refine Go.alu (pc := 1126) (ns := [(MoeGemm.count k (0 + G % 8)), (MoeGemm.count k (8 + G % 8)), (1 - G / 2 ^ 3 % 2)]) (w := (MoeGemm.count k (0 + G % 16))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 0) (i := 3)) ?_
  refine Go.alu (pc := 1127) (ns := [(MoeGemm.count k 17), (MoeGemm.count k 16), (G % 2)]) (w := (MoeGemm.count k (16 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 16)) ?_
  refine Go.sel (b' := ((934, (MoeGemm.count k (16 + G % 2))) :: (933, (MoeGemm.count k (0 + G % 16))) :: (932, (1 - G / 2 ^ 3 % 2)) :: (922, (1 - G / 2 ^ 2 % 2)) :: (916, (1 - G / 2 ^ 1 % 2)) :: (912, (G % 2)) :: (14, 1) :: (905, t.1) :: (909, 0) :: (908, P) :: (907, it) :: (910, i) :: (906, G) :: (904, (pre k G)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 1128) (ns := [(MoeGemm.count k 19), (MoeGemm.count k 18), (G % 2)]) (w := (MoeGemm.count k (18 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 18)) ?_
  refine Go.alu (pc := 1129) (ns := [(MoeGemm.count k (16 + G % 2)), (MoeGemm.count k (18 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemm.count k (16 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 16) (i := 1)) ?_
  refine Go.alu (pc := 1130) (ns := [(MoeGemm.count k 21), (MoeGemm.count k 20), (G % 2)]) (w := (MoeGemm.count k (20 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 20)) ?_
  refine Go.alu (pc := 1131) (ns := [(MoeGemm.count k 23), (MoeGemm.count k 22), (G % 2)]) (w := (MoeGemm.count k (22 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 22)) ?_
  refine Go.alu (pc := 1132) (ns := [(MoeGemm.count k (20 + G % 2)), (MoeGemm.count k (22 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemm.count k (20 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 20) (i := 1)) ?_
  refine Go.alu (pc := 1133) (ns := [(MoeGemm.count k (16 + G % 4)), (MoeGemm.count k (20 + G % 4)), (1 - G / 2 ^ 2 % 2)]) (w := (MoeGemm.count k (16 + G % 8))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 16) (i := 2)) ?_
  refine Go.alu (pc := 1134) (ns := [(MoeGemm.count k 25), (MoeGemm.count k 24), (G % 2)]) (w := (MoeGemm.count k (24 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 24)) ?_
  refine Go.alu (pc := 1135) (ns := [(MoeGemm.count k 27), (MoeGemm.count k 26), (G % 2)]) (w := (MoeGemm.count k (26 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 26)) ?_
  refine Go.alu (pc := 1136) (ns := [(MoeGemm.count k (24 + G % 2)), (MoeGemm.count k (26 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemm.count k (24 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 24) (i := 1)) ?_
  refine Go.alu (pc := 1137) (ns := [(MoeGemm.count k 29), (MoeGemm.count k 28), (G % 2)]) (w := (MoeGemm.count k (28 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 28)) ?_
  refine Go.alu (pc := 1138) (ns := [(MoeGemm.count k 31), (MoeGemm.count k 30), (G % 2)]) (w := (MoeGemm.count k (30 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 30)) ?_
  refine Go.alu (pc := 1139) (ns := [(MoeGemm.count k (28 + G % 2)), (MoeGemm.count k (30 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemm.count k (28 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 28) (i := 1)) ?_
  refine Go.alu (pc := 1140) (ns := [(MoeGemm.count k (24 + G % 4)), (MoeGemm.count k (28 + G % 4)), (1 - G / 2 ^ 2 % 2)]) (w := (MoeGemm.count k (24 + G % 8))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 24) (i := 2)) ?_
  refine Go.alu (pc := 1141) (ns := [(MoeGemm.count k (16 + G % 8)), (MoeGemm.count k (24 + G % 8)), (1 - G / 2 ^ 3 % 2)]) (w := (MoeGemm.count k (16 + G % 16))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 16) (i := 3)) ?_
  refine Go.alu (pc := 1142) (ns := [G, 16]) (w := ((G / 2 ^ 4 % 2 * 2 ^ 4))) (h.text t) rfl rfl rfl rfl rfl (a_bit (k := 4) rfl (by decide)) ?_
  refine Go.alu (pc := 1143) (ns := [((G / 2 ^ 4 % 2 * 2 ^ 4)), 0]) (w := (1 - G / 2 ^ 4 % 2)) (h.text t) rfl rfl rfl rfl rfl bit_eq ?_
  refine Go.alu (pc := 1144) (ns := [(MoeGemm.count k (0 + G % 16)), (MoeGemm.count k (16 + G % 16)), (1 - G / 2 ^ 4 % 2)]) (w := (MoeGemm.count k G)) (h.text t) rfl rfl rfl rfl rfl ((pick_bit (f := MoeGemm.count k) (b := 0) (i := 4)).trans (congrArg (MoeGemm.count k) (by omega))) ?_
  refine Go.alu (pc := 1145) (ns := [(MoeGemm.count k G), 127]) (w := ((MoeGemm.count k G) + 127)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1146) (ns := [((MoeGemm.count k G) + 127), 7]) (w := (mbs k G)) (h.text t) rfl rfl rfl rfl rfl ((a_shr_div (P := 128) (by decide)).trans (by unfold mbs; omega)) ?_
  refine Go.alu (pc := 1147) (ns := [(mbs k G), (pre k G)]) (w := (pre k (G + 1))) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1148) (ns := [(pre k (G + 1)), 5]) (w := (32 * (pre k (G + 1)))) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 32) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1149) (ns := [i, (32 * (pre k (G + 1)))]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_geu ..).trans (ind_one (by omega))) ?_
  refine Go.taken (pc := 1150) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1747) (ns := [G, 1]) (w := (G + 1)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.sel (b' := ((906, (G + 1)) :: (954, (pre k (G + 1))) :: (14, 1) :: (905, t.1) :: (909, 0) :: (908, P) :: (907, it) :: (910, i) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 1748) (ns := [(G + 1), 32]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_eq ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 1749) (ns := [(pre k (G + 1))]) (w := (pre k (G + 1))) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1750) (h.text t) rfl rfl rfl rfl ?_
  refine Go.jump (pc := 1751) (h.text t) rfl rfl ?_
  refine Go.sel (b' := ((904, (pre k (G + 1))) :: (906, (G + 1)) :: (14, 1) :: (905, t.1) :: (909, 0) :: (908, P) :: (907, it) :: (910, i) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

theorem wR_end (h : Setup k d) {m : Nat} {i it : Nat} (hi : i = t.1.val + 148 * it) (hb : i < 2 ^ 30) {P : Nat} (hh : 32 * pre k 32 ≤ i)
    (cont : Go k d t n 1733 m 4 [(14, 1)] F) :
    Go k d t (n + 51) 1104 m 4 ((14, 1) :: (905, t.1) :: (909, 0) :: (908, P) :: (907, it) :: (910, i) :: (906, 31) :: (904, (pre k 31)) :: cnts k) (F) := by
  have hA := arg_lt h; have hc := t.1.isLt
  have hp : pre k (31 + 1) = pre k 31 + mbs k 31 := rfl; have hs := pre_small h (g := 31 + 1) (by omega); have hn := count_lt h (g := 31) (by omega); have hm := roomM h
  have h32 : pre k (31 + 1) = pre k 32 := rfl
  refine Go.alu (pc := 1104) (ns := [31, 1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1105) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1106) (ns := [(MoeGemm.count k 1), (MoeGemm.count k 0), 1]) (w := (MoeGemm.count k 1)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1107) (ns := [(MoeGemm.count k 3), (MoeGemm.count k 2), 1]) (w := (MoeGemm.count k 3)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1108) (ns := [31, 2]) (w := 2) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1109) (ns := [2, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1110) (ns := [(MoeGemm.count k 1), (MoeGemm.count k 3), 0]) (w := (MoeGemm.count k 3)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1111) (ns := [(MoeGemm.count k 5), (MoeGemm.count k 4), 1]) (w := (MoeGemm.count k 5)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1112) (ns := [(MoeGemm.count k 7), (MoeGemm.count k 6), 1]) (w := (MoeGemm.count k 7)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1113) (ns := [(MoeGemm.count k 5), (MoeGemm.count k 7), 0]) (w := (MoeGemm.count k 7)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1114) (ns := [31, 4]) (w := 4) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1115) (ns := [4, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1116) (ns := [(MoeGemm.count k 3), (MoeGemm.count k 7), 0]) (w := (MoeGemm.count k 7)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1117) (ns := [(MoeGemm.count k 9), (MoeGemm.count k 8), 1]) (w := (MoeGemm.count k 9)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1118) (ns := [(MoeGemm.count k 11), (MoeGemm.count k 10), 1]) (w := (MoeGemm.count k 11)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1119) (ns := [(MoeGemm.count k 9), (MoeGemm.count k 11), 0]) (w := (MoeGemm.count k 11)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1120) (ns := [(MoeGemm.count k 13), (MoeGemm.count k 12), 1]) (w := (MoeGemm.count k 13)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1121) (ns := [(MoeGemm.count k 15), (MoeGemm.count k 14), 1]) (w := (MoeGemm.count k 15)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1122) (ns := [(MoeGemm.count k 13), (MoeGemm.count k 15), 0]) (w := (MoeGemm.count k 15)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1123) (ns := [(MoeGemm.count k 11), (MoeGemm.count k 15), 0]) (w := (MoeGemm.count k 15)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1124) (ns := [31, 8]) (w := 8) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1125) (ns := [8, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1126) (ns := [(MoeGemm.count k 7), (MoeGemm.count k 15), 0]) (w := (MoeGemm.count k 15)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1127) (ns := [(MoeGemm.count k 17), (MoeGemm.count k 16), 1]) (w := (MoeGemm.count k 17)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := ((934, (MoeGemm.count k 17)) :: (933, (MoeGemm.count k 15)) :: (932, 0) :: (922, 0) :: (916, 0) :: (912, 1) :: (14, 1) :: (905, t.1) :: (909, 0) :: (908, P) :: (907, it) :: (910, i) :: (906, 31) :: (904, (pre k 31)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 1128) (ns := [(MoeGemm.count k 19), (MoeGemm.count k 18), 1]) (w := (MoeGemm.count k 19)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1129) (ns := [(MoeGemm.count k 17), (MoeGemm.count k 19), 0]) (w := (MoeGemm.count k 19)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1130) (ns := [(MoeGemm.count k 21), (MoeGemm.count k 20), 1]) (w := (MoeGemm.count k 21)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1131) (ns := [(MoeGemm.count k 23), (MoeGemm.count k 22), 1]) (w := (MoeGemm.count k 23)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1132) (ns := [(MoeGemm.count k 21), (MoeGemm.count k 23), 0]) (w := (MoeGemm.count k 23)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1133) (ns := [(MoeGemm.count k 19), (MoeGemm.count k 23), 0]) (w := (MoeGemm.count k 23)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1134) (ns := [(MoeGemm.count k 25), (MoeGemm.count k 24), 1]) (w := (MoeGemm.count k 25)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1135) (ns := [(MoeGemm.count k 27), (MoeGemm.count k 26), 1]) (w := (MoeGemm.count k 27)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1136) (ns := [(MoeGemm.count k 25), (MoeGemm.count k 27), 0]) (w := (MoeGemm.count k 27)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1137) (ns := [(MoeGemm.count k 29), (MoeGemm.count k 28), 1]) (w := (MoeGemm.count k 29)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1138) (ns := [(MoeGemm.count k 31), (MoeGemm.count k 30), 1]) (w := (MoeGemm.count k 31)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1139) (ns := [(MoeGemm.count k 29), (MoeGemm.count k 31), 0]) (w := (MoeGemm.count k 31)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1140) (ns := [(MoeGemm.count k 27), (MoeGemm.count k 31), 0]) (w := (MoeGemm.count k 31)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1141) (ns := [(MoeGemm.count k 23), (MoeGemm.count k 31), 0]) (w := (MoeGemm.count k 31)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1142) (ns := [31, 16]) (w := 16) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1143) (ns := [16, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1144) (ns := [(MoeGemm.count k 15), (MoeGemm.count k 31), 0]) (w := (MoeGemm.count k 31)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1145) (ns := [(MoeGemm.count k 31), 127]) (w := ((MoeGemm.count k 31) + 127)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1146) (ns := [((MoeGemm.count k 31) + 127), 7]) (w := (mbs k 31)) (h.text t) rfl rfl rfl rfl rfl ((a_shr_div (P := 128) (by decide)).trans (by unfold mbs; omega)) ?_
  refine Go.alu (pc := 1147) (ns := [(mbs k 31), (pre k 31)]) (w := (pre k 32)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1148) (ns := [(pre k 32), 5]) (w := (32 * (pre k 32))) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 32) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1149) (ns := [i, (32 * (pre k 32))]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_geu ..).trans (ind_one (by omega))) ?_
  refine Go.taken (pc := 1150) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1747) (ns := [31, 1]) (w := 32) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := ((906, 32) :: (954, (pre k 32)) :: (14, 1) :: (905, t.1) :: (909, 0) :: (908, P) :: (907, it) :: (910, i) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 1748) (ns := [32, 32]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_eq ..).trans (ind_one (by omega))) ?_
  refine Go.alu (pc := 1749) (ns := [(pre k 32)]) (w := (pre k 32)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1750) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(14, 1)]) ⟨rfl, trivial⟩ ?_
  exact cont

theorem wR_loop0 (h : Setup k d) {G it a P : Nat} (ha : a < 7) (hP : P = (7 * it + a) % 2)
    (cont : Go k d t n 1208 7 4 ((957, (8 * a + 4)) :: (908, P) :: (909, 4) :: (14, 1) :: (905, t.1) :: (904, (pre k G)) :: (906, G) :: (907, it) :: cnts k) F) :
    Go k d t (n + 56) 1152 7 4 ((14, 1) :: (905, t.1) :: (904, (pre k G)) :: (906, G) :: (907, it) :: (908, P) :: (909, 0) :: (957, (8 * a)) :: cnts k) (stepR t.1 (56 * it + 8 * a + 0) ++ (stepR t.1 (56 * it + 8 * a + 1) ++ (stepR t.1 (56 * it + 8 * a + 2) ++ (stepR t.1 (56 * it + 8 * a + 3) ++ F)))) := by
  have e0 : (56 * it + 8 * a + 0) % 8 = 0 := by omega
  have e1 : (56 * it + 8 * a + 0) / 8 = 7 * it + a := by omega
  have e2 : (56 * it + 8 * a + 1) % 8 = 1 := by omega
  have e3 : (56 * it + 8 * a + 1) / 8 = 7 * it + a := by omega
  have e4 : (56 * it + 8 * a + 2) % 8 = 2 := by omega
  have e5 : (56 * it + 8 * a + 2) / 8 = 7 * it + a := by omega
  have e6 : (56 * it + 8 * a + 3) % 8 = 3 := by omega
  have e7 : (56 * it + 8 * a + 3) / 8 = 7 * it + a := by omega
  simp only [stepR, e0, e1, e2, e3, e4, e5, e6, e7, List.cons_append, List.nil_append, List.append_assoc]
  refine Go.alu (pc := 1152) (ns := [0, 3]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1153) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 1154) (ns := [(adr t.1 0), 0]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 1155) (ns := [(adr t.1 0), 212992]) (w := (adr t.1 212992)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 1156) (ns := [10000000]) (w := 10000000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 1157) (o := 212992) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.fence (pc := 1158) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 1159) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 1160) (v := (adr t.1 212992)) (v' := (adr (ld t.1) 212992)) h rfl rfl rfl rfl (mapaLead h (by omega)) ?_
  refine Go.arrive (pc := 1161) (c := (ld t.1)) (o := 212992) (tx := 0) h rfl rfl (by first | rfl | omega) (.inr ⟨rfl, ld_ld _⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v966 => ?_
  refine Go.alu (pc := 1162) (ns := [0, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1163) (ns := [0, 1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1164) (ns := [0, 1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1165) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1166) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1167) (ns := [P, 0]) (w := P) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.alu (pc := 1168) (ns := [1, 3]) (w := 8) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1169) (ns := [(adr t.1 0), 8]) (w := (adr t.1 8)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 1170) (ns := [(adr t.1 8), 212992]) (w := (adr t.1 213000)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.wait (pc := 1171) (o := 213000) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.fence (pc := 1172) h rfl rfl (by first | rfl | omega) ?_
  refine Go.mapa (pc := 1173) (v := (adr t.1 213000)) (v' := (adr (ld t.1) 213000)) h rfl rfl rfl rfl (mapaLead h (by omega)) ?_
  refine Go.arrive (pc := 1174) (c := (ld t.1)) (o := 213000) (tx := 0) h rfl rfl (by first | rfl | omega) (.inr ⟨rfl, ld_ld _⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v978 => ?_
  refine Go.alu (pc := 1175) (ns := [1, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := ((979, 0) :: (972, P) :: (969, 1) :: (964, 0) :: (962, 10000000) :: (959, (adr t.1 0)) :: (14, 1) :: (905, t.1) :: (904, (pre k G)) :: (906, G) :: (907, it) :: (957, (8 * a)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 1176) (ns := [1, 1]) (w := 2) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1177) (ns := [0, 2, 0]) (w := 2) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1178) (ns := [2, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1179) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1180) (ns := [P, 0]) (w := P) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.alu (pc := 1181) (ns := [2, 3]) (w := 16) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1182) (ns := [(adr t.1 0), 16]) (w := (adr t.1 16)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 1183) (ns := [(adr t.1 16), 212992]) (w := (adr t.1 213008)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.wait (pc := 1184) (o := 213008) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.fence (pc := 1185) h rfl rfl (by first | rfl | omega) ?_
  refine Go.mapa (pc := 1186) (v := (adr t.1 213008)) (v' := (adr (ld t.1) 213008)) h rfl rfl rfl rfl (mapaLead h (by omega)) ?_
  refine Go.arrive (pc := 1187) (c := (ld t.1)) (o := 213008) (tx := 0) h rfl rfl (by first | rfl | omega) (.inr ⟨rfl, ld_ld _⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v990 => ?_
  refine Go.alu (pc := 1188) (ns := [2, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1189) (ns := [2, 1]) (w := 3) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1190) (ns := [0, 3, 0]) (w := 3) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1191) (ns := [3, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1192) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1193) (ns := [P, 0]) (w := P) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.alu (pc := 1194) (ns := [3, 3]) (w := 24) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1195) (ns := [(adr t.1 0), 24]) (w := (adr t.1 24)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 1196) (ns := [(adr t.1 24), 212992]) (w := (adr t.1 213016)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.wait (pc := 1197) (o := 213016) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.fence (pc := 1198) h rfl rfl (by first | rfl | omega) ?_
  refine Go.mapa (pc := 1199) (v := (adr t.1 213016)) (v' := (adr (ld t.1) 213016)) h rfl rfl rfl rfl (mapaLead h (by omega)) ?_
  refine Go.sel (b' := ((1001, (adr (ld t.1) 213016)) :: (996, P) :: (993, 3) :: (14, 1) :: (905, t.1) :: (904, (pre k G)) :: (906, G) :: (907, it) :: (957, (8 * a)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.arrive (pc := 1200) (c := (ld t.1)) (o := 213016) (tx := 0) h rfl rfl (by first | rfl | omega) (.inr ⟨rfl, ld_ld _⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v1002 => ?_
  refine Go.alu (pc := 1201) (ns := [3, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1202) (ns := [3, 1]) (w := 4) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1203) (ns := [0, 4, 0]) (w := 4) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1204) (ns := [4, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1205) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1206) (ns := [P, 0]) (w := P) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.alu (pc := 1207) (ns := [(8 * a), 4]) (w := (8 * a + 4)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.sel (b' := ((957, (8 * a + 4)) :: (908, P) :: (909, 4) :: (14, 1) :: (905, t.1) :: (904, (pre k G)) :: (906, G) :: (907, it) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

theorem wR_loop4 (h : Setup k d) {G it a P : Nat} (ha : a < 7) (hP : P = (7 * it + a) % 2)
    (cont : Go k d t n 1208 7 4 ((957, (8 * a + 8)) :: (908, (1 - P)) :: (909, 0) :: (14, 1) :: (905, t.1) :: (904, (pre k G)) :: (906, G) :: (907, it) :: cnts k) F) :
    Go k d t (n + 56) 1152 7 4 ((14, 1) :: (905, t.1) :: (904, (pre k G)) :: (906, G) :: (907, it) :: (908, P) :: (909, 4) :: (957, (8 * a + 4)) :: cnts k) (stepR t.1 (56 * it + 8 * a + 4) ++ (stepR t.1 (56 * it + 8 * a + 5) ++ (stepR t.1 (56 * it + 8 * a + 6) ++ (stepR t.1 (56 * it + 8 * a + 7) ++ F)))) := by
  have e0 : (56 * it + 8 * a + 4) % 8 = 4 := by omega
  have e1 : (56 * it + 8 * a + 4) / 8 = 7 * it + a := by omega
  have e2 : (56 * it + 8 * a + 5) % 8 = 5 := by omega
  have e3 : (56 * it + 8 * a + 5) / 8 = 7 * it + a := by omega
  have e4 : (56 * it + 8 * a + 6) % 8 = 6 := by omega
  have e5 : (56 * it + 8 * a + 6) / 8 = 7 * it + a := by omega
  have e6 : (56 * it + 8 * a + 7) % 8 = 7 := by omega
  have e7 : (56 * it + 8 * a + 7) / 8 = 7 * it + a := by omega
  simp only [stepR, e0, e1, e2, e3, e4, e5, e6, e7, List.cons_append, List.nil_append, List.append_assoc]
  refine Go.alu (pc := 1152) (ns := [4, 3]) (w := 32) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1153) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 1154) (ns := [(adr t.1 0), 32]) (w := (adr t.1 32)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 1155) (ns := [(adr t.1 32), 212992]) (w := (adr t.1 213024)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 1156) (ns := [10000000]) (w := 10000000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 1157) (o := 213024) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.fence (pc := 1158) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 1159) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 1160) (v := (adr t.1 213024)) (v' := (adr (ld t.1) 213024)) h rfl rfl rfl rfl (mapaLead h (by omega)) ?_
  refine Go.arrive (pc := 1161) (c := (ld t.1)) (o := 213024) (tx := 0) h rfl rfl (by first | rfl | omega) (.inr ⟨rfl, ld_ld _⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v966 => ?_
  refine Go.alu (pc := 1162) (ns := [4, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1163) (ns := [4, 1]) (w := 5) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1164) (ns := [0, 5, 0]) (w := 5) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1165) (ns := [5, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1166) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1167) (ns := [P, 0]) (w := P) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.alu (pc := 1168) (ns := [5, 3]) (w := 40) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1169) (ns := [(adr t.1 0), 40]) (w := (adr t.1 40)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 1170) (ns := [(adr t.1 40), 212992]) (w := (adr t.1 213032)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.wait (pc := 1171) (o := 213032) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.fence (pc := 1172) h rfl rfl (by first | rfl | omega) ?_
  refine Go.mapa (pc := 1173) (v := (adr t.1 213032)) (v' := (adr (ld t.1) 213032)) h rfl rfl rfl rfl (mapaLead h (by omega)) ?_
  refine Go.arrive (pc := 1174) (c := (ld t.1)) (o := 213032) (tx := 0) h rfl rfl (by first | rfl | omega) (.inr ⟨rfl, ld_ld _⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v978 => ?_
  refine Go.alu (pc := 1175) (ns := [5, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := ((979, 0) :: (972, P) :: (969, 5) :: (964, 0) :: (962, 10000000) :: (959, (adr t.1 0)) :: (14, 1) :: (905, t.1) :: (904, (pre k G)) :: (906, G) :: (907, it) :: (957, (8 * a + 4)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 1176) (ns := [5, 1]) (w := 6) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1177) (ns := [0, 6, 0]) (w := 6) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1178) (ns := [6, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1179) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1180) (ns := [P, 0]) (w := P) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.alu (pc := 1181) (ns := [6, 3]) (w := 48) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1182) (ns := [(adr t.1 0), 48]) (w := (adr t.1 48)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 1183) (ns := [(adr t.1 48), 212992]) (w := (adr t.1 213040)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.wait (pc := 1184) (o := 213040) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.fence (pc := 1185) h rfl rfl (by first | rfl | omega) ?_
  refine Go.mapa (pc := 1186) (v := (adr t.1 213040)) (v' := (adr (ld t.1) 213040)) h rfl rfl rfl rfl (mapaLead h (by omega)) ?_
  refine Go.arrive (pc := 1187) (c := (ld t.1)) (o := 213040) (tx := 0) h rfl rfl (by first | rfl | omega) (.inr ⟨rfl, ld_ld _⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v990 => ?_
  refine Go.alu (pc := 1188) (ns := [6, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1189) (ns := [6, 1]) (w := 7) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1190) (ns := [0, 7, 0]) (w := 7) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1191) (ns := [7, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1192) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1193) (ns := [P, 0]) (w := P) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.alu (pc := 1194) (ns := [7, 3]) (w := 56) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1195) (ns := [(adr t.1 0), 56]) (w := (adr t.1 56)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 1196) (ns := [(adr t.1 56), 212992]) (w := (adr t.1 213048)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.wait (pc := 1197) (o := 213048) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.fence (pc := 1198) h rfl rfl (by first | rfl | omega) ?_
  refine Go.mapa (pc := 1199) (v := (adr t.1 213048)) (v' := (adr (ld t.1) 213048)) h rfl rfl rfl rfl (mapaLead h (by omega)) ?_
  refine Go.sel (b' := ((1001, (adr (ld t.1) 213048)) :: (996, P) :: (993, 7) :: (14, 1) :: (905, t.1) :: (904, (pre k G)) :: (906, G) :: (907, it) :: (957, (8 * a + 4)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.arrive (pc := 1200) (c := (ld t.1)) (o := 213048) (tx := 0) h rfl rfl (by first | rfl | omega) (.inr ⟨rfl, ld_ld _⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v1002 => ?_
  refine Go.alu (pc := 1201) (ns := [7, 7]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1202) (ns := [7, 1]) (w := 8) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1203) (ns := [0, 8, 1]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1204) (ns := [0, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1205) (ns := [1, 0, 1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1206) (ns := [P, 1]) (w := (1 - P)) (h.text t) rfl rfl rfl rfl rfl ((a_flip (by omega) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1207) (ns := [(8 * a + 4), 4]) (w := (8 * a + 8)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.sel (b' := ((957, (8 * a + 8)) :: (908, (1 - P)) :: (909, 0) :: (14, 1) :: (905, t.1) :: (904, (pre k G)) :: (906, G) :: (907, it) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

theorem wR_again (h : Setup k d) {G it s P v : Nat} (hv : v < 56)
    (cont : Go k d t n 1152 7 4 ((14, 1) :: (905, t.1) :: (904, (pre k G)) :: (906, G) :: (907, it) :: (908, P) :: (909, s) :: (957, v) :: cnts k) F) :
    Go k d t (n + 3) 1208 7 4 ((14, 1) :: (905, t.1) :: (904, (pre k G)) :: (906, G) :: (907, it) :: (908, P) :: (909, s) :: (957, v) :: cnts k) (F) := by
  refine Go.alu (pc := 1208) (ns := [v, 56]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_eq ..).trans (ind_zero (by omega))) ?_
  refine Go.past (pc := 1209) (h.text t) rfl rfl rfl rfl ?_
  refine Go.jump (pc := 1210) (h.text t) rfl rfl ?_
  refine Go.sel (b' := ((14, 1) :: (905, t.1) :: (904, (pre k G)) :: (906, G) :: (907, it) :: (908, P) :: (909, s) :: (957, v) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

theorem wR_leave (h : Setup k d) {G it s P v : Nat} (hv : v = 56) (hb : it < 2 ^ 24)
    (cont : Go k d t n 1103 7 4 ((907, (it + 1)) :: (14, 1) :: (905, t.1) :: (904, (pre k G)) :: (906, G) :: (908, P) :: (909, s) :: cnts k) F) :
    Go k d t (n + 3) 1208 7 4 ((14, 1) :: (905, t.1) :: (904, (pre k G)) :: (906, G) :: (907, it) :: (908, P) :: (909, s) :: (957, v) :: cnts k) (F) := by
  refine Go.alu (pc := 1208) (ns := [v, 56]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_eq ..).trans (ind_one (by omega))) ?_
  refine Go.taken (pc := 1209) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1102) (ns := [it, 1]) (w := (it + 1)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.sel (b' := ((907, (it + 1)) :: (14, 1) :: (905, t.1) :: (904, (pre k G)) :: (906, G) :: (908, P) :: (909, s) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

theorem wR_place (h : Setup k d) {G it P : Nat}
    (cont : Go k d t n 1152 7 4 ((957, 0) :: (14, 1) :: (905, t.1) :: (904, (pre k G)) :: (906, G) :: (907, it) :: (908, P) :: (909, 0) :: cnts k) F) :
    Go k d t (n + 1) 1151 7 4 ((14, 1) :: (905, t.1) :: (904, (pre k G)) :: (906, G) :: (907, it) :: (908, P) :: (909, 0) :: cnts k) (F) := by
  refine Go.alu (pc := 1151) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := ((957, 0) :: (14, 1) :: (905, t.1) :: (904, (pre k G)) :: (906, G) :: (907, it) :: (908, P) :: (909, 0) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

theorem wR_enter (h : Setup k d) {W : Nat} (he : (if W = ln t then 1 else 0) = 1) (hW : W = Elected k t.1 (wp t))
    (cont : Go k d t n 1103 (6 + 1) 4 ((909, 0) :: (908, 0) :: (907, 0) :: (906, 0) :: (905, t.1) :: (904, 0) :: (14, 1) :: cnts k) F) :
    Go k d t (n + 17) 501 6 4 ((5, (k.arg 1)) :: (11, 1) :: (14, 1) :: (16, (ln t)) :: (17, 4294967293) :: (3, t.1) :: (10, 2621440) :: cnts k) (⟨0, 52, 6, .elect 1090⟩ :: F) := by
  refine Go.alu (pc := 501) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 502) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1087) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1088) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1089) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 1090) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 1091) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1092) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1093) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1094) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1095) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1096) (ns := [t.1]) (w := t.1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1097) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1098) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1099) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1100) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.jump (pc := 1101) (h.text t) rfl rfl ?_
  refine Go.sel (b' := ((909, 0) :: (908, 0) :: (907, 0) :: (906, 0) :: (905, t.1) :: (904, 0) :: (14, 1) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

theorem wR_skip (h : Setup k d) {W : Nat} (he : (if W = ln t then 1 else 0) = 0) (hW : W = Elected k t.1 (wp t))
    (cont : Go k d t n 1733 (6 + 1) 4 [(14, 1)] F) :
    Go k d t (n + 12) 501 6 4 ((5, (k.arg 1)) :: (11, 1) :: (14, 1) :: (16, (ln t)) :: (17, 4294967293) :: (3, t.1) :: (10, 2621440) :: cnts k) (⟨0, 52, 6, .elect 1090⟩ :: F) := by
  refine Go.alu (pc := 501) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 502) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1087) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1088) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1089) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 1090) (W := W) (v := 0) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluNo (pc := 1091) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1092) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1093) (ns := [0, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1094) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1211) (ns := [4294967293, 3]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1212) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(14, 1)]) ⟨rfl, trivial⟩ ?_
  exact cont

end
end Lachesis.MoeGemm
