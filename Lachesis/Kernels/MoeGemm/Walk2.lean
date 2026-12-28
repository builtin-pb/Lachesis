import Kernels.MoeGemm.Walk

/-! # The warp that turns the scales

Written by `scripts/walk2.py`. -/

namespace Lachesis.MoeGemm
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {n : Nat} {F : List Entry}

theorem w2_head (h : Setup k d) {m : Nat} {i G it : Nat} (hi : i = t.1.val + 148 * it) (hb : i < 2 ^ 30) {P : Nat}
    (cont : Go k d t n 941 m 4 ((769, i) :: (14, 2) :: (16, (ln t)) :: (762, t.1) :: (763, (16 * (ln t))) :: (768, 0) :: (767, P) :: (766, it) :: (765, G) :: (764, (pre k G)) :: cnts k) F) :
    Go k d t (n + 1) 940 m 4 ((14, 2) :: (16, (ln t)) :: (762, t.1) :: (763, (16 * (ln t))) :: (768, 0) :: (767, P) :: (766, it) :: (765, G) :: (764, (pre k G)) :: cnts k) (F) := by
  have hA := arg_lt h; have hc := t.1.isLt
  refine Go.alu (pc := 940) (ns := [it, 148, t.1]) (w := i) (h.text t) rfl rfl rfl rfl rfl ((a_mad ..).trans (by omega)) ?_
  refine Go.sel (b' := ((769, i) :: (14, 2) :: (16, (ln t)) :: (762, t.1) :: (763, (16 * (ln t))) :: (768, 0) :: (767, P) :: (766, it) :: (765, G) :: (764, (pre k G)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

theorem w2_found (h : Setup k d) {m : Nat} {i G it : Nat} (hi : i = t.1.val + 148 * it) (hb : i < 2 ^ 30) {P : Nat} (hG : G < 32) (hh : i < 32 * pre k (G + 1))
    (cont : Go k d t n 988 m 4 ((14, 2) :: (16, (ln t)) :: (762, t.1) :: (763, (16 * (ln t))) :: (768, 0) :: (767, P) :: (766, it) :: (765, G) :: (764, (pre k G)) :: cnts k) F) :
    Go k d t (n + 47) 941 m 4 ((14, 2) :: (16, (ln t)) :: (762, t.1) :: (763, (16 * (ln t))) :: (768, 0) :: (767, P) :: (766, it) :: (769, i) :: (765, G) :: (764, (pre k G)) :: cnts k) (F) := by
  have hA := arg_lt h; have hc := t.1.isLt
  have hp : pre k (G + 1) = pre k G + mbs k G := rfl; have hs := pre_small h (g := G + 1) (by omega); have hn := count_lt h (g := G) (by omega); have hm := roomM h
  refine Go.alu (pc := 941) (ns := [G, 1]) (w := ((G / 2 ^ 0 % 2 * 2 ^ 0))) (h.text t) rfl rfl rfl rfl rfl (a_bit (k := 0) rfl (by decide)) ?_
  refine Go.alu (pc := 942) (ns := [((G / 2 ^ 0 % 2 * 2 ^ 0)), 0]) (w := (G % 2)) (h.text t) rfl rfl rfl rfl rfl bit_ne ?_
  refine Go.alu (pc := 943) (ns := [(MoeGemm.count k 1), (MoeGemm.count k 0), (G % 2)]) (w := (MoeGemm.count k (0 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 0)) ?_
  refine Go.alu (pc := 944) (ns := [(MoeGemm.count k 3), (MoeGemm.count k 2), (G % 2)]) (w := (MoeGemm.count k (2 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 2)) ?_
  refine Go.alu (pc := 945) (ns := [G, 2]) (w := ((G / 2 ^ 1 % 2 * 2 ^ 1))) (h.text t) rfl rfl rfl rfl rfl (a_bit (k := 1) rfl (by decide)) ?_
  refine Go.alu (pc := 946) (ns := [((G / 2 ^ 1 % 2 * 2 ^ 1)), 0]) (w := (1 - G / 2 ^ 1 % 2)) (h.text t) rfl rfl rfl rfl rfl bit_eq ?_
  refine Go.alu (pc := 947) (ns := [(MoeGemm.count k (0 + G % 2)), (MoeGemm.count k (2 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemm.count k (0 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 0) (i := 1)) ?_
  refine Go.alu (pc := 948) (ns := [(MoeGemm.count k 5), (MoeGemm.count k 4), (G % 2)]) (w := (MoeGemm.count k (4 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 4)) ?_
  refine Go.alu (pc := 949) (ns := [(MoeGemm.count k 7), (MoeGemm.count k 6), (G % 2)]) (w := (MoeGemm.count k (6 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 6)) ?_
  refine Go.alu (pc := 950) (ns := [(MoeGemm.count k (4 + G % 2)), (MoeGemm.count k (6 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemm.count k (4 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 4) (i := 1)) ?_
  refine Go.alu (pc := 951) (ns := [G, 4]) (w := ((G / 2 ^ 2 % 2 * 2 ^ 2))) (h.text t) rfl rfl rfl rfl rfl (a_bit (k := 2) rfl (by decide)) ?_
  refine Go.alu (pc := 952) (ns := [((G / 2 ^ 2 % 2 * 2 ^ 2)), 0]) (w := (1 - G / 2 ^ 2 % 2)) (h.text t) rfl rfl rfl rfl rfl bit_eq ?_
  refine Go.alu (pc := 953) (ns := [(MoeGemm.count k (0 + G % 4)), (MoeGemm.count k (4 + G % 4)), (1 - G / 2 ^ 2 % 2)]) (w := (MoeGemm.count k (0 + G % 8))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 0) (i := 2)) ?_
  refine Go.alu (pc := 954) (ns := [(MoeGemm.count k 9), (MoeGemm.count k 8), (G % 2)]) (w := (MoeGemm.count k (8 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 8)) ?_
  refine Go.alu (pc := 955) (ns := [(MoeGemm.count k 11), (MoeGemm.count k 10), (G % 2)]) (w := (MoeGemm.count k (10 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 10)) ?_
  refine Go.alu (pc := 956) (ns := [(MoeGemm.count k (8 + G % 2)), (MoeGemm.count k (10 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemm.count k (8 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 8) (i := 1)) ?_
  refine Go.alu (pc := 957) (ns := [(MoeGemm.count k 13), (MoeGemm.count k 12), (G % 2)]) (w := (MoeGemm.count k (12 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 12)) ?_
  refine Go.alu (pc := 958) (ns := [(MoeGemm.count k 15), (MoeGemm.count k 14), (G % 2)]) (w := (MoeGemm.count k (14 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 14)) ?_
  refine Go.alu (pc := 959) (ns := [(MoeGemm.count k (12 + G % 2)), (MoeGemm.count k (14 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemm.count k (12 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 12) (i := 1)) ?_
  refine Go.alu (pc := 960) (ns := [(MoeGemm.count k (8 + G % 4)), (MoeGemm.count k (12 + G % 4)), (1 - G / 2 ^ 2 % 2)]) (w := (MoeGemm.count k (8 + G % 8))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 8) (i := 2)) ?_
  refine Go.alu (pc := 961) (ns := [G, 8]) (w := ((G / 2 ^ 3 % 2 * 2 ^ 3))) (h.text t) rfl rfl rfl rfl rfl (a_bit (k := 3) rfl (by decide)) ?_
  refine Go.alu (pc := 962) (ns := [((G / 2 ^ 3 % 2 * 2 ^ 3)), 0]) (w := (1 - G / 2 ^ 3 % 2)) (h.text t) rfl rfl rfl rfl rfl bit_eq ?_
  refine Go.alu (pc := 963) (ns := [(MoeGemm.count k (0 + G % 8)), (MoeGemm.count k (8 + G % 8)), (1 - G / 2 ^ 3 % 2)]) (w := (MoeGemm.count k (0 + G % 16))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 0) (i := 3)) ?_
  refine Go.alu (pc := 964) (ns := [(MoeGemm.count k 17), (MoeGemm.count k 16), (G % 2)]) (w := (MoeGemm.count k (16 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 16)) ?_
  refine Go.sel (b' := ((793, (MoeGemm.count k (16 + G % 2))) :: (792, (MoeGemm.count k (0 + G % 16))) :: (791, (1 - G / 2 ^ 3 % 2)) :: (781, (1 - G / 2 ^ 2 % 2)) :: (775, (1 - G / 2 ^ 1 % 2)) :: (771, (G % 2)) :: (14, 2) :: (16, (ln t)) :: (762, t.1) :: (763, (16 * (ln t))) :: (768, 0) :: (767, P) :: (766, it) :: (769, i) :: (765, G) :: (764, (pre k G)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 965) (ns := [(MoeGemm.count k 19), (MoeGemm.count k 18), (G % 2)]) (w := (MoeGemm.count k (18 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 18)) ?_
  refine Go.alu (pc := 966) (ns := [(MoeGemm.count k (16 + G % 2)), (MoeGemm.count k (18 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemm.count k (16 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 16) (i := 1)) ?_
  refine Go.alu (pc := 967) (ns := [(MoeGemm.count k 21), (MoeGemm.count k 20), (G % 2)]) (w := (MoeGemm.count k (20 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 20)) ?_
  refine Go.alu (pc := 968) (ns := [(MoeGemm.count k 23), (MoeGemm.count k 22), (G % 2)]) (w := (MoeGemm.count k (22 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 22)) ?_
  refine Go.alu (pc := 969) (ns := [(MoeGemm.count k (20 + G % 2)), (MoeGemm.count k (22 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemm.count k (20 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 20) (i := 1)) ?_
  refine Go.alu (pc := 970) (ns := [(MoeGemm.count k (16 + G % 4)), (MoeGemm.count k (20 + G % 4)), (1 - G / 2 ^ 2 % 2)]) (w := (MoeGemm.count k (16 + G % 8))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 16) (i := 2)) ?_
  refine Go.alu (pc := 971) (ns := [(MoeGemm.count k 25), (MoeGemm.count k 24), (G % 2)]) (w := (MoeGemm.count k (24 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 24)) ?_
  refine Go.alu (pc := 972) (ns := [(MoeGemm.count k 27), (MoeGemm.count k 26), (G % 2)]) (w := (MoeGemm.count k (26 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 26)) ?_
  refine Go.alu (pc := 973) (ns := [(MoeGemm.count k (24 + G % 2)), (MoeGemm.count k (26 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemm.count k (24 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 24) (i := 1)) ?_
  refine Go.alu (pc := 974) (ns := [(MoeGemm.count k 29), (MoeGemm.count k 28), (G % 2)]) (w := (MoeGemm.count k (28 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 28)) ?_
  refine Go.alu (pc := 975) (ns := [(MoeGemm.count k 31), (MoeGemm.count k 30), (G % 2)]) (w := (MoeGemm.count k (30 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 30)) ?_
  refine Go.alu (pc := 976) (ns := [(MoeGemm.count k (28 + G % 2)), (MoeGemm.count k (30 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemm.count k (28 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 28) (i := 1)) ?_
  refine Go.alu (pc := 977) (ns := [(MoeGemm.count k (24 + G % 4)), (MoeGemm.count k (28 + G % 4)), (1 - G / 2 ^ 2 % 2)]) (w := (MoeGemm.count k (24 + G % 8))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 24) (i := 2)) ?_
  refine Go.alu (pc := 978) (ns := [(MoeGemm.count k (16 + G % 8)), (MoeGemm.count k (24 + G % 8)), (1 - G / 2 ^ 3 % 2)]) (w := (MoeGemm.count k (16 + G % 16))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 16) (i := 3)) ?_
  refine Go.alu (pc := 979) (ns := [G, 16]) (w := ((G / 2 ^ 4 % 2 * 2 ^ 4))) (h.text t) rfl rfl rfl rfl rfl (a_bit (k := 4) rfl (by decide)) ?_
  refine Go.alu (pc := 980) (ns := [((G / 2 ^ 4 % 2 * 2 ^ 4)), 0]) (w := (1 - G / 2 ^ 4 % 2)) (h.text t) rfl rfl rfl rfl rfl bit_eq ?_
  refine Go.alu (pc := 981) (ns := [(MoeGemm.count k (0 + G % 16)), (MoeGemm.count k (16 + G % 16)), (1 - G / 2 ^ 4 % 2)]) (w := (MoeGemm.count k G)) (h.text t) rfl rfl rfl rfl rfl ((pick_bit (f := MoeGemm.count k) (b := 0) (i := 4)).trans (congrArg (MoeGemm.count k) (by omega))) ?_
  refine Go.alu (pc := 982) (ns := [(MoeGemm.count k G), 127]) (w := ((MoeGemm.count k G) + 127)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 983) (ns := [((MoeGemm.count k G) + 127), 7]) (w := (mbs k G)) (h.text t) rfl rfl rfl rfl rfl ((a_shr_div (P := 128) (by decide)).trans (by unfold mbs; omega)) ?_
  refine Go.alu (pc := 984) (ns := [(mbs k G), (pre k G)]) (w := (pre k (G + 1))) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 985) (ns := [(pre k (G + 1)), 5]) (w := (32 * (pre k (G + 1)))) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 32) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 986) (ns := [i, (32 * (pre k (G + 1)))]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_geu ..).trans (ind_zero (by omega))) ?_
  refine Go.past (pc := 987) (h.text t) rfl rfl rfl rfl ?_
  refine Go.sel (b' := ((14, 2) :: (16, (ln t)) :: (762, t.1) :: (763, (16 * (ln t))) :: (768, 0) :: (767, P) :: (766, it) :: (765, G) :: (764, (pre k G)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

theorem w2_next (h : Setup k d) {m : Nat} {i G it : Nat} (hi : i = t.1.val + 148 * it) (hb : i < 2 ^ 30) {P : Nat} (hG : G + 1 < 32) (hh : 32 * pre k (G + 1) ≤ i)
    (cont : Go k d t n 941 m 4 ((764, (pre k (G + 1))) :: (765, (G + 1)) :: (14, 2) :: (16, (ln t)) :: (762, t.1) :: (763, (16 * (ln t))) :: (768, 0) :: (767, P) :: (766, it) :: (769, i) :: cnts k) F) :
    Go k d t (n + 52) 941 m 4 ((14, 2) :: (16, (ln t)) :: (762, t.1) :: (763, (16 * (ln t))) :: (768, 0) :: (767, P) :: (766, it) :: (769, i) :: (765, G) :: (764, (pre k G)) :: cnts k) (F) := by
  have hA := arg_lt h; have hc := t.1.isLt
  have hp : pre k (G + 1) = pre k G + mbs k G := rfl; have hs := pre_small h (g := G + 1) (by omega); have hn := count_lt h (g := G) (by omega); have hm := roomM h
  refine Go.alu (pc := 941) (ns := [G, 1]) (w := ((G / 2 ^ 0 % 2 * 2 ^ 0))) (h.text t) rfl rfl rfl rfl rfl (a_bit (k := 0) rfl (by decide)) ?_
  refine Go.alu (pc := 942) (ns := [((G / 2 ^ 0 % 2 * 2 ^ 0)), 0]) (w := (G % 2)) (h.text t) rfl rfl rfl rfl rfl bit_ne ?_
  refine Go.alu (pc := 943) (ns := [(MoeGemm.count k 1), (MoeGemm.count k 0), (G % 2)]) (w := (MoeGemm.count k (0 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 0)) ?_
  refine Go.alu (pc := 944) (ns := [(MoeGemm.count k 3), (MoeGemm.count k 2), (G % 2)]) (w := (MoeGemm.count k (2 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 2)) ?_
  refine Go.alu (pc := 945) (ns := [G, 2]) (w := ((G / 2 ^ 1 % 2 * 2 ^ 1))) (h.text t) rfl rfl rfl rfl rfl (a_bit (k := 1) rfl (by decide)) ?_
  refine Go.alu (pc := 946) (ns := [((G / 2 ^ 1 % 2 * 2 ^ 1)), 0]) (w := (1 - G / 2 ^ 1 % 2)) (h.text t) rfl rfl rfl rfl rfl bit_eq ?_
  refine Go.alu (pc := 947) (ns := [(MoeGemm.count k (0 + G % 2)), (MoeGemm.count k (2 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemm.count k (0 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 0) (i := 1)) ?_
  refine Go.alu (pc := 948) (ns := [(MoeGemm.count k 5), (MoeGemm.count k 4), (G % 2)]) (w := (MoeGemm.count k (4 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 4)) ?_
  refine Go.alu (pc := 949) (ns := [(MoeGemm.count k 7), (MoeGemm.count k 6), (G % 2)]) (w := (MoeGemm.count k (6 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 6)) ?_
  refine Go.alu (pc := 950) (ns := [(MoeGemm.count k (4 + G % 2)), (MoeGemm.count k (6 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemm.count k (4 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 4) (i := 1)) ?_
  refine Go.alu (pc := 951) (ns := [G, 4]) (w := ((G / 2 ^ 2 % 2 * 2 ^ 2))) (h.text t) rfl rfl rfl rfl rfl (a_bit (k := 2) rfl (by decide)) ?_
  refine Go.alu (pc := 952) (ns := [((G / 2 ^ 2 % 2 * 2 ^ 2)), 0]) (w := (1 - G / 2 ^ 2 % 2)) (h.text t) rfl rfl rfl rfl rfl bit_eq ?_
  refine Go.alu (pc := 953) (ns := [(MoeGemm.count k (0 + G % 4)), (MoeGemm.count k (4 + G % 4)), (1 - G / 2 ^ 2 % 2)]) (w := (MoeGemm.count k (0 + G % 8))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 0) (i := 2)) ?_
  refine Go.alu (pc := 954) (ns := [(MoeGemm.count k 9), (MoeGemm.count k 8), (G % 2)]) (w := (MoeGemm.count k (8 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 8)) ?_
  refine Go.alu (pc := 955) (ns := [(MoeGemm.count k 11), (MoeGemm.count k 10), (G % 2)]) (w := (MoeGemm.count k (10 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 10)) ?_
  refine Go.alu (pc := 956) (ns := [(MoeGemm.count k (8 + G % 2)), (MoeGemm.count k (10 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemm.count k (8 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 8) (i := 1)) ?_
  refine Go.alu (pc := 957) (ns := [(MoeGemm.count k 13), (MoeGemm.count k 12), (G % 2)]) (w := (MoeGemm.count k (12 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 12)) ?_
  refine Go.alu (pc := 958) (ns := [(MoeGemm.count k 15), (MoeGemm.count k 14), (G % 2)]) (w := (MoeGemm.count k (14 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 14)) ?_
  refine Go.alu (pc := 959) (ns := [(MoeGemm.count k (12 + G % 2)), (MoeGemm.count k (14 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemm.count k (12 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 12) (i := 1)) ?_
  refine Go.alu (pc := 960) (ns := [(MoeGemm.count k (8 + G % 4)), (MoeGemm.count k (12 + G % 4)), (1 - G / 2 ^ 2 % 2)]) (w := (MoeGemm.count k (8 + G % 8))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 8) (i := 2)) ?_
  refine Go.alu (pc := 961) (ns := [G, 8]) (w := ((G / 2 ^ 3 % 2 * 2 ^ 3))) (h.text t) rfl rfl rfl rfl rfl (a_bit (k := 3) rfl (by decide)) ?_
  refine Go.alu (pc := 962) (ns := [((G / 2 ^ 3 % 2 * 2 ^ 3)), 0]) (w := (1 - G / 2 ^ 3 % 2)) (h.text t) rfl rfl rfl rfl rfl bit_eq ?_
  refine Go.alu (pc := 963) (ns := [(MoeGemm.count k (0 + G % 8)), (MoeGemm.count k (8 + G % 8)), (1 - G / 2 ^ 3 % 2)]) (w := (MoeGemm.count k (0 + G % 16))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 0) (i := 3)) ?_
  refine Go.alu (pc := 964) (ns := [(MoeGemm.count k 17), (MoeGemm.count k 16), (G % 2)]) (w := (MoeGemm.count k (16 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 16)) ?_
  refine Go.sel (b' := ((793, (MoeGemm.count k (16 + G % 2))) :: (792, (MoeGemm.count k (0 + G % 16))) :: (791, (1 - G / 2 ^ 3 % 2)) :: (781, (1 - G / 2 ^ 2 % 2)) :: (775, (1 - G / 2 ^ 1 % 2)) :: (771, (G % 2)) :: (14, 2) :: (16, (ln t)) :: (762, t.1) :: (763, (16 * (ln t))) :: (768, 0) :: (767, P) :: (766, it) :: (769, i) :: (765, G) :: (764, (pre k G)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 965) (ns := [(MoeGemm.count k 19), (MoeGemm.count k 18), (G % 2)]) (w := (MoeGemm.count k (18 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 18)) ?_
  refine Go.alu (pc := 966) (ns := [(MoeGemm.count k (16 + G % 2)), (MoeGemm.count k (18 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemm.count k (16 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 16) (i := 1)) ?_
  refine Go.alu (pc := 967) (ns := [(MoeGemm.count k 21), (MoeGemm.count k 20), (G % 2)]) (w := (MoeGemm.count k (20 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 20)) ?_
  refine Go.alu (pc := 968) (ns := [(MoeGemm.count k 23), (MoeGemm.count k 22), (G % 2)]) (w := (MoeGemm.count k (22 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 22)) ?_
  refine Go.alu (pc := 969) (ns := [(MoeGemm.count k (20 + G % 2)), (MoeGemm.count k (22 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemm.count k (20 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 20) (i := 1)) ?_
  refine Go.alu (pc := 970) (ns := [(MoeGemm.count k (16 + G % 4)), (MoeGemm.count k (20 + G % 4)), (1 - G / 2 ^ 2 % 2)]) (w := (MoeGemm.count k (16 + G % 8))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 16) (i := 2)) ?_
  refine Go.alu (pc := 971) (ns := [(MoeGemm.count k 25), (MoeGemm.count k 24), (G % 2)]) (w := (MoeGemm.count k (24 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 24)) ?_
  refine Go.alu (pc := 972) (ns := [(MoeGemm.count k 27), (MoeGemm.count k 26), (G % 2)]) (w := (MoeGemm.count k (26 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 26)) ?_
  refine Go.alu (pc := 973) (ns := [(MoeGemm.count k (24 + G % 2)), (MoeGemm.count k (26 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemm.count k (24 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 24) (i := 1)) ?_
  refine Go.alu (pc := 974) (ns := [(MoeGemm.count k 29), (MoeGemm.count k 28), (G % 2)]) (w := (MoeGemm.count k (28 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 28)) ?_
  refine Go.alu (pc := 975) (ns := [(MoeGemm.count k 31), (MoeGemm.count k 30), (G % 2)]) (w := (MoeGemm.count k (30 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 30)) ?_
  refine Go.alu (pc := 976) (ns := [(MoeGemm.count k (28 + G % 2)), (MoeGemm.count k (30 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemm.count k (28 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 28) (i := 1)) ?_
  refine Go.alu (pc := 977) (ns := [(MoeGemm.count k (24 + G % 4)), (MoeGemm.count k (28 + G % 4)), (1 - G / 2 ^ 2 % 2)]) (w := (MoeGemm.count k (24 + G % 8))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 24) (i := 2)) ?_
  refine Go.alu (pc := 978) (ns := [(MoeGemm.count k (16 + G % 8)), (MoeGemm.count k (24 + G % 8)), (1 - G / 2 ^ 3 % 2)]) (w := (MoeGemm.count k (16 + G % 16))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 16) (i := 3)) ?_
  refine Go.alu (pc := 979) (ns := [G, 16]) (w := ((G / 2 ^ 4 % 2 * 2 ^ 4))) (h.text t) rfl rfl rfl rfl rfl (a_bit (k := 4) rfl (by decide)) ?_
  refine Go.alu (pc := 980) (ns := [((G / 2 ^ 4 % 2 * 2 ^ 4)), 0]) (w := (1 - G / 2 ^ 4 % 2)) (h.text t) rfl rfl rfl rfl rfl bit_eq ?_
  refine Go.alu (pc := 981) (ns := [(MoeGemm.count k (0 + G % 16)), (MoeGemm.count k (16 + G % 16)), (1 - G / 2 ^ 4 % 2)]) (w := (MoeGemm.count k G)) (h.text t) rfl rfl rfl rfl rfl ((pick_bit (f := MoeGemm.count k) (b := 0) (i := 4)).trans (congrArg (MoeGemm.count k) (by omega))) ?_
  refine Go.alu (pc := 982) (ns := [(MoeGemm.count k G), 127]) (w := ((MoeGemm.count k G) + 127)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 983) (ns := [((MoeGemm.count k G) + 127), 7]) (w := (mbs k G)) (h.text t) rfl rfl rfl rfl rfl ((a_shr_div (P := 128) (by decide)).trans (by unfold mbs; omega)) ?_
  refine Go.alu (pc := 984) (ns := [(mbs k G), (pre k G)]) (w := (pre k (G + 1))) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 985) (ns := [(pre k (G + 1)), 5]) (w := (32 * (pre k (G + 1)))) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 32) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 986) (ns := [i, (32 * (pre k (G + 1)))]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_geu ..).trans (ind_one (by omega))) ?_
  refine Go.taken (pc := 987) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1742) (ns := [G, 1]) (w := (G + 1)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.sel (b' := ((765, (G + 1)) :: (813, (pre k (G + 1))) :: (14, 2) :: (16, (ln t)) :: (762, t.1) :: (763, (16 * (ln t))) :: (768, 0) :: (767, P) :: (766, it) :: (769, i) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 1743) (ns := [(G + 1), 32]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_eq ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 1744) (ns := [(pre k (G + 1))]) (w := (pre k (G + 1))) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1745) (h.text t) rfl rfl rfl rfl ?_
  refine Go.jump (pc := 1746) (h.text t) rfl rfl ?_
  refine Go.sel (b' := ((764, (pre k (G + 1))) :: (765, (G + 1)) :: (14, 2) :: (16, (ln t)) :: (762, t.1) :: (763, (16 * (ln t))) :: (768, 0) :: (767, P) :: (766, it) :: (769, i) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

theorem w2_end (h : Setup k d) {m : Nat} {i it : Nat} (hi : i = t.1.val + 148 * it) (hb : i < 2 ^ 30) {P : Nat} (hh : 32 * pre k 32 ≤ i)
    (cont : Go k d t n 1733 m 4 [(14, 2)] F) :
    Go k d t (n + 51) 941 m 4 ((14, 2) :: (16, (ln t)) :: (762, t.1) :: (763, (16 * (ln t))) :: (768, 0) :: (767, P) :: (766, it) :: (769, i) :: (765, 31) :: (764, (pre k 31)) :: cnts k) (F) := by
  have hA := arg_lt h; have hc := t.1.isLt
  have hp : pre k (31 + 1) = pre k 31 + mbs k 31 := rfl; have hs := pre_small h (g := 31 + 1) (by omega); have hn := count_lt h (g := 31) (by omega); have hm := roomM h
  have h32 : pre k (31 + 1) = pre k 32 := rfl
  refine Go.alu (pc := 941) (ns := [31, 1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 942) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 943) (ns := [(MoeGemm.count k 1), (MoeGemm.count k 0), 1]) (w := (MoeGemm.count k 1)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 944) (ns := [(MoeGemm.count k 3), (MoeGemm.count k 2), 1]) (w := (MoeGemm.count k 3)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 945) (ns := [31, 2]) (w := 2) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 946) (ns := [2, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 947) (ns := [(MoeGemm.count k 1), (MoeGemm.count k 3), 0]) (w := (MoeGemm.count k 3)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 948) (ns := [(MoeGemm.count k 5), (MoeGemm.count k 4), 1]) (w := (MoeGemm.count k 5)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 949) (ns := [(MoeGemm.count k 7), (MoeGemm.count k 6), 1]) (w := (MoeGemm.count k 7)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 950) (ns := [(MoeGemm.count k 5), (MoeGemm.count k 7), 0]) (w := (MoeGemm.count k 7)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 951) (ns := [31, 4]) (w := 4) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 952) (ns := [4, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 953) (ns := [(MoeGemm.count k 3), (MoeGemm.count k 7), 0]) (w := (MoeGemm.count k 7)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 954) (ns := [(MoeGemm.count k 9), (MoeGemm.count k 8), 1]) (w := (MoeGemm.count k 9)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 955) (ns := [(MoeGemm.count k 11), (MoeGemm.count k 10), 1]) (w := (MoeGemm.count k 11)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 956) (ns := [(MoeGemm.count k 9), (MoeGemm.count k 11), 0]) (w := (MoeGemm.count k 11)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 957) (ns := [(MoeGemm.count k 13), (MoeGemm.count k 12), 1]) (w := (MoeGemm.count k 13)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 958) (ns := [(MoeGemm.count k 15), (MoeGemm.count k 14), 1]) (w := (MoeGemm.count k 15)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 959) (ns := [(MoeGemm.count k 13), (MoeGemm.count k 15), 0]) (w := (MoeGemm.count k 15)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 960) (ns := [(MoeGemm.count k 11), (MoeGemm.count k 15), 0]) (w := (MoeGemm.count k 15)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 961) (ns := [31, 8]) (w := 8) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 962) (ns := [8, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 963) (ns := [(MoeGemm.count k 7), (MoeGemm.count k 15), 0]) (w := (MoeGemm.count k 15)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 964) (ns := [(MoeGemm.count k 17), (MoeGemm.count k 16), 1]) (w := (MoeGemm.count k 17)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := ((793, (MoeGemm.count k 17)) :: (792, (MoeGemm.count k 15)) :: (791, 0) :: (781, 0) :: (775, 0) :: (771, 1) :: (14, 2) :: (16, (ln t)) :: (762, t.1) :: (763, (16 * (ln t))) :: (768, 0) :: (767, P) :: (766, it) :: (769, i) :: (765, 31) :: (764, (pre k 31)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 965) (ns := [(MoeGemm.count k 19), (MoeGemm.count k 18), 1]) (w := (MoeGemm.count k 19)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 966) (ns := [(MoeGemm.count k 17), (MoeGemm.count k 19), 0]) (w := (MoeGemm.count k 19)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 967) (ns := [(MoeGemm.count k 21), (MoeGemm.count k 20), 1]) (w := (MoeGemm.count k 21)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 968) (ns := [(MoeGemm.count k 23), (MoeGemm.count k 22), 1]) (w := (MoeGemm.count k 23)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 969) (ns := [(MoeGemm.count k 21), (MoeGemm.count k 23), 0]) (w := (MoeGemm.count k 23)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 970) (ns := [(MoeGemm.count k 19), (MoeGemm.count k 23), 0]) (w := (MoeGemm.count k 23)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 971) (ns := [(MoeGemm.count k 25), (MoeGemm.count k 24), 1]) (w := (MoeGemm.count k 25)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 972) (ns := [(MoeGemm.count k 27), (MoeGemm.count k 26), 1]) (w := (MoeGemm.count k 27)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 973) (ns := [(MoeGemm.count k 25), (MoeGemm.count k 27), 0]) (w := (MoeGemm.count k 27)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 974) (ns := [(MoeGemm.count k 29), (MoeGemm.count k 28), 1]) (w := (MoeGemm.count k 29)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 975) (ns := [(MoeGemm.count k 31), (MoeGemm.count k 30), 1]) (w := (MoeGemm.count k 31)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 976) (ns := [(MoeGemm.count k 29), (MoeGemm.count k 31), 0]) (w := (MoeGemm.count k 31)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 977) (ns := [(MoeGemm.count k 27), (MoeGemm.count k 31), 0]) (w := (MoeGemm.count k 31)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 978) (ns := [(MoeGemm.count k 23), (MoeGemm.count k 31), 0]) (w := (MoeGemm.count k 31)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 979) (ns := [31, 16]) (w := 16) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 980) (ns := [16, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 981) (ns := [(MoeGemm.count k 15), (MoeGemm.count k 31), 0]) (w := (MoeGemm.count k 31)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 982) (ns := [(MoeGemm.count k 31), 127]) (w := ((MoeGemm.count k 31) + 127)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 983) (ns := [((MoeGemm.count k 31) + 127), 7]) (w := (mbs k 31)) (h.text t) rfl rfl rfl rfl rfl ((a_shr_div (P := 128) (by decide)).trans (by unfold mbs; omega)) ?_
  refine Go.alu (pc := 984) (ns := [(mbs k 31), (pre k 31)]) (w := (pre k 32)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 985) (ns := [(pre k 32), 5]) (w := (32 * (pre k 32))) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 32) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 986) (ns := [i, (32 * (pre k 32))]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_geu ..).trans (ind_one (by omega))) ?_
  refine Go.taken (pc := 987) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1742) (ns := [31, 1]) (w := 32) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := ((765, 32) :: (813, (pre k 32)) :: (14, 2) :: (16, (ln t)) :: (762, t.1) :: (763, (16 * (ln t))) :: (768, 0) :: (767, P) :: (766, it) :: (769, i) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 1743) (ns := [32, 32]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_eq ..).trans (ind_one (by omega))) ?_
  refine Go.alu (pc := 1744) (ns := [(pre k 32)]) (w := (pre k 32)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1745) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(14, 2)]) ⟨rfl, trivial⟩ ?_
  exact cont

theorem w2_loop0 (h : Setup k d) {m : Nat} {G it a P : Nat} (ha : a < 7) (hP : P = (7 * it + a) % 2) (hm : m = 6 + 2 * (14 * it + 2 * a + 0))
    (cont : Go k d t n 1084 (m + 2) 4 ((816, (8 * a + 4)) :: (767, P) :: (768, 4) :: (14, 2) :: (16, (ln t)) :: (762, t.1) :: (763, (16 * (ln t))) :: (764, (pre k G)) :: (765, G) :: (766, it) :: cnts k) F) :
    Go k d t (n + 95) 989 m 4 ((14, 2) :: (16, (ln t)) :: (762, t.1) :: (763, (16 * (ln t))) :: (764, (pre k G)) :: (765, G) :: (766, it) :: (768, 0) :: (767, P) :: (816, (8 * a)) :: cnts k) (step2 t.1 (56 * it + 8 * a + 0) ++ (step2 t.1 (56 * it + 8 * a + 1) ++ (step2 t.1 (56 * it + 8 * a + 2) ++ (step2 t.1 (56 * it + 8 * a + 3) ++ F)))) := by
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  have e0 : (56 * it + 8 * a + 0) % 8 = 0 := by omega
  have e1 : (56 * it + 8 * a + 0) / 8 = 7 * it + a := by omega
  have e2 : (56 * it + 8 * a + 0) / 4 = 14 * it + 2 * a + 0 := by omega
  have e3 : (56 * it + 8 * a + 0 + 3) / 4 = 14 * it + 2 * a + 0 := by omega
  have e4 : (((56 * it + 8 * a + 0) % 4 = 0) = True) := eq_true (by omega)
  have e5 : (56 * it + 8 * a + 1) % 8 = 1 := by omega
  have e6 : (56 * it + 8 * a + 1) / 8 = 7 * it + a := by omega
  have e7 : (56 * it + 8 * a + 1) / 4 = 14 * it + 2 * a + 0 := by omega
  have e8 : (56 * it + 8 * a + 1 + 3) / 4 = 14 * it + 2 * a + 1 := by omega
  have e9 : (((56 * it + 8 * a + 1) % 4 = 0) = False) := eq_false (by omega)
  have e10 : (56 * it + 8 * a + 2) % 8 = 2 := by omega
  have e11 : (56 * it + 8 * a + 2) / 8 = 7 * it + a := by omega
  have e12 : (56 * it + 8 * a + 2) / 4 = 14 * it + 2 * a + 0 := by omega
  have e13 : (56 * it + 8 * a + 2 + 3) / 4 = 14 * it + 2 * a + 1 := by omega
  have e14 : (((56 * it + 8 * a + 2) % 4 = 0) = False) := eq_false (by omega)
  have e15 : (56 * it + 8 * a + 3) % 8 = 3 := by omega
  have e16 : (56 * it + 8 * a + 3) / 8 = 7 * it + a := by omega
  have e17 : (56 * it + 8 * a + 3) / 4 = 14 * it + 2 * a + 0 := by omega
  have e18 : (56 * it + 8 * a + 3 + 3) / 4 = 14 * it + 2 * a + 1 := by omega
  have e19 : (((56 * it + 8 * a + 3) % 4 = 0) = False) := eq_false (by omega)
  simp only [step2, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, List.cons_append, List.nil_append, List.append_assoc, ↓reduceIte]
  refine Go.alu (pc := 989) (ns := [0, 3]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 990) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 991) (ns := [(adr t.1 0), 0]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 992) (ns := [(adr t.1 0), 213056]) (w := (adr t.1 213056)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 993) (ns := [10000000]) (w := 10000000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 994) (o := 213056) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.alu (pc := 995) (ns := [0, 504, (adr t.1 0)]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl (sMad (by omega) (by omega)) ?_
  refine Go.alu (pc := 996) (ns := [(ln t), 2]) (w := (4 * (ln t))) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 4) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 997) (ns := [(adr t.1 0), (4 * (ln t))]) (w := (adr t.1 (4 * (ln t)))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 998) (ns := [(adr t.1 (4 * (ln t))), 204800]) (w := (adr t.1 (4 * (ln t) + 204800))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 999) (ns := [(adr t.1 (4 * (ln t) + 204800))]) (w := (adr t.1 (4 * (ln t) + 204800))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.lds (pc := 1000) (o := (4 * (ln t) + 204800)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) (by unfold smBytes; omega) (by simp only [sfaAt, sfbAt] <;> omega) fun v828 => ?_
  refine Go.alu (pc := 1001) (ns := [(adr t.1 (4 * (ln t))), 204928]) (w := (adr t.1 (4 * (ln t) + 204928))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 1002) (ns := [(adr t.1 (4 * (ln t) + 204928))]) (w := (adr t.1 (4 * (ln t) + 204928))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.lds (pc := 1003) (o := (4 * (ln t) + 204928)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) (by unfold smBytes; omega) (by simp only [sfaAt, sfbAt] <;> omega) fun v831 => ?_
  refine Go.alu (pc := 1004) (ns := [(adr t.1 (4 * (ln t))), 205056]) (w := (adr t.1 (4 * (ln t) + 205056))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 1005) (ns := [(adr t.1 (4 * (ln t) + 205056))]) (w := (adr t.1 (4 * (ln t) + 205056))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.lds (pc := 1006) (o := (4 * (ln t) + 205056)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) (by unfold smBytes; omega) (by simp only [sfaAt, sfbAt] <;> omega) fun v834 => ?_
  refine Go.alu (pc := 1007) (ns := [(adr t.1 (4 * (ln t))), 205184]) (w := (adr t.1 (4 * (ln t) + 205184))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 1008) (ns := [(adr t.1 (4 * (ln t) + 205184))]) (w := (adr t.1 (4 * (ln t) + 205184))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.lds (pc := 1009) (o := (4 * (ln t) + 205184)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) (by unfold smBytes; omega) (by simp only [sfaAt, sfbAt] <;> omega) fun v837 => ?_
  refine Go.wbar (pc := 1010) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.alu (pc := 1011) (ns := [(adr t.1 0), (16 * (ln t))]) (w := (adr t.1 (16 * (ln t)))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 1012) (ns := [(adr t.1 (16 * (ln t))), 204800]) (w := (adr t.1 (16 * (ln t) + 204800))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.sel (b' := ((839, (adr t.1 (16 * (ln t) + 204800))) :: (838, (adr t.1 (16 * (ln t)))) :: (837, v837) :: (834, v834) :: (831, v831) :: (828, v828) :: (825, (adr t.1 (4 * (ln t)))) :: (821, 10000000) :: (819, (adr t.1 0)) :: (818, (adr t.1 0)) :: (14, 2) :: (16, (ln t)) :: (762, t.1) :: (763, (16 * (ln t))) :: (764, (pre k G)) :: (765, G) :: (766, it) :: (768, 0) :: (767, P) :: (816, (8 * a)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 1013) (ns := [(adr t.1 (16 * (ln t) + 204800))]) (w := (adr t.1 (16 * (ln t) + 204800))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.stv (pc := 1014) (o := (16 * (ln t) + 204800)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl rfl rfl (by unfold smBytes; omega) (by simp only [sfaAt, sfbAt] <;> omega) ?_
  refine Go.alu (pc := 1015) (ns := [(adr t.1 (4 * (ln t))), 208896]) (w := (adr t.1 (4 * (ln t) + 208896))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 1016) (ns := [(adr t.1 (4 * (ln t) + 208896))]) (w := (adr t.1 (4 * (ln t) + 208896))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.lds (pc := 1017) (o := (4 * (ln t) + 208896)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) (by unfold smBytes; omega) (by simp only [sfaAt, sfbAt] <;> omega) fun v843 => ?_
  refine Go.alu (pc := 1018) (ns := [(adr t.1 (4 * (ln t))), 209024]) (w := (adr t.1 (4 * (ln t) + 209024))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 1019) (ns := [(adr t.1 (4 * (ln t) + 209024))]) (w := (adr t.1 (4 * (ln t) + 209024))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.lds (pc := 1020) (o := (4 * (ln t) + 209024)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) (by unfold smBytes; omega) (by simp only [sfaAt, sfbAt] <;> omega) fun v846 => ?_
  refine Go.alu (pc := 1021) (ns := [(adr t.1 (4 * (ln t))), 209152]) (w := (adr t.1 (4 * (ln t) + 209152))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 1022) (ns := [(adr t.1 (4 * (ln t) + 209152))]) (w := (adr t.1 (4 * (ln t) + 209152))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.lds (pc := 1023) (o := (4 * (ln t) + 209152)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) (by unfold smBytes; omega) (by simp only [sfaAt, sfbAt] <;> omega) fun v849 => ?_
  refine Go.alu (pc := 1024) (ns := [(adr t.1 (4 * (ln t))), 209280]) (w := (adr t.1 (4 * (ln t) + 209280))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 1025) (ns := [(adr t.1 (4 * (ln t) + 209280))]) (w := (adr t.1 (4 * (ln t) + 209280))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.lds (pc := 1026) (o := (4 * (ln t) + 209280)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) (by unfold smBytes; omega) (by simp only [sfaAt, sfbAt] <;> omega) fun v852 => ?_
  refine Go.wbar (pc := 1027) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.alu (pc := 1028) (ns := [(adr t.1 (16 * (ln t))), 208896]) (w := (adr t.1 (16 * (ln t) + 208896))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 1029) (ns := [(adr t.1 (16 * (ln t) + 208896))]) (w := (adr t.1 (16 * (ln t) + 208896))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.stv (pc := 1030) (o := (16 * (ln t) + 208896)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl rfl rfl (by unfold smBytes; omega) (by simp only [sfaAt, sfbAt] <;> omega) ?_
  refine Go.fence (pc := 1031) h rfl rfl (by first | rfl | omega) ?_
  refine Go.fence (pc := 1032) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 1033) (ns := [(adr t.1 0), 212992]) (w := (adr t.1 212992)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.arrive (pc := 1034) (c := t.1) (o := 212992) (tx := 0) h rfl rfl (by first | rfl | omega) (.inl ⟨rfl, rfl⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v856 => ?_
  refine Go.alu (pc := 1035) (ns := [0, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1036) (ns := [0, 1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := ((858, 1) :: (857, 0) :: (821, 10000000) :: (818, (adr t.1 0)) :: (14, 2) :: (16, (ln t)) :: (762, t.1) :: (763, (16 * (ln t))) :: (764, (pre k G)) :: (765, G) :: (766, it) :: (767, P) :: (816, (8 * a)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 1037) (ns := [0, 1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1038) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1039) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1040) (ns := [P, 0]) (w := P) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.alu (pc := 1041) (ns := [1, 3]) (w := 8) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1042) (ns := [(adr t.1 0), 8]) (w := (adr t.1 8)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 1043) (ns := [(adr t.1 8), 213056]) (w := (adr t.1 213064)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.wait (pc := 1044) (o := 213064) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.fence (pc := 1045) h rfl rfl (by first | rfl | omega) ?_
  refine Go.fence (pc := 1046) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 1047) (ns := [(adr t.1 8), 212992]) (w := (adr t.1 213000)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.arrive (pc := 1048) (c := t.1) (o := 213000) (tx := 0) h rfl rfl (by first | rfl | omega) (.inl ⟨rfl, rfl⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v868 => ?_
  refine Go.alu (pc := 1049) (ns := [1, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1050) (ns := [1, 1]) (w := 2) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1051) (ns := [0, 2, 0]) (w := 2) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1052) (ns := [2, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1053) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1054) (ns := [P, 0]) (w := P) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.alu (pc := 1055) (ns := [2, 3]) (w := 16) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1056) (ns := [(adr t.1 0), 16]) (w := (adr t.1 16)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 1057) (ns := [(adr t.1 16), 213056]) (w := (adr t.1 213072)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.wait (pc := 1058) (o := 213072) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.fence (pc := 1059) h rfl rfl (by first | rfl | omega) ?_
  refine Go.fence (pc := 1060) h rfl rfl (by first | rfl | omega) ?_
  refine Go.sel (b' := ((876, (adr t.1 16)) :: (874, P) :: (871, 2) :: (821, 10000000) :: (818, (adr t.1 0)) :: (14, 2) :: (16, (ln t)) :: (762, t.1) :: (763, (16 * (ln t))) :: (764, (pre k G)) :: (765, G) :: (766, it) :: (816, (8 * a)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 1061) (ns := [(adr t.1 16), 212992]) (w := (adr t.1 213008)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.arrive (pc := 1062) (c := t.1) (o := 213008) (tx := 0) h rfl rfl (by first | rfl | omega) (.inl ⟨rfl, rfl⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v880 => ?_
  refine Go.alu (pc := 1063) (ns := [2, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1064) (ns := [2, 1]) (w := 3) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1065) (ns := [0, 3, 0]) (w := 3) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1066) (ns := [3, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1067) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1068) (ns := [P, 0]) (w := P) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.alu (pc := 1069) (ns := [3, 3]) (w := 24) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1070) (ns := [(adr t.1 0), 24]) (w := (adr t.1 24)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 1071) (ns := [(adr t.1 24), 213056]) (w := (adr t.1 213080)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.wait (pc := 1072) (o := 213080) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.fence (pc := 1073) h rfl rfl (by first | rfl | omega) ?_
  refine Go.fence (pc := 1074) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 1075) (ns := [(adr t.1 24), 212992]) (w := (adr t.1 213016)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.arrive (pc := 1076) (c := t.1) (o := 213016) (tx := 0) h rfl rfl (by first | rfl | omega) (.inl ⟨rfl, rfl⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v892 => ?_
  refine Go.alu (pc := 1077) (ns := [3, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1078) (ns := [3, 1]) (w := 4) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1079) (ns := [0, 4, 0]) (w := 4) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1080) (ns := [4, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1081) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1082) (ns := [P, 0]) (w := P) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.alu (pc := 1083) (ns := [(8 * a), 4]) (w := (8 * a + 4)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.sel (b' := ((816, (8 * a + 4)) :: (767, P) :: (768, 4) :: (14, 2) :: (16, (ln t)) :: (762, t.1) :: (763, (16 * (ln t))) :: (764, (pre k G)) :: (765, G) :: (766, it) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

theorem w2_loop4 (h : Setup k d) {m : Nat} {G it a P : Nat} (ha : a < 7) (hP : P = (7 * it + a) % 2) (hm : m = 6 + 2 * (14 * it + 2 * a + 1))
    (cont : Go k d t n 1084 (m + 2) 4 ((816, (8 * a + 8)) :: (767, (1 - P)) :: (768, 0) :: (14, 2) :: (16, (ln t)) :: (762, t.1) :: (763, (16 * (ln t))) :: (764, (pre k G)) :: (765, G) :: (766, it) :: cnts k) F) :
    Go k d t (n + 95) 989 m 4 ((14, 2) :: (16, (ln t)) :: (762, t.1) :: (763, (16 * (ln t))) :: (764, (pre k G)) :: (765, G) :: (766, it) :: (768, 4) :: (767, P) :: (816, (8 * a + 4)) :: cnts k) (step2 t.1 (56 * it + 8 * a + 4) ++ (step2 t.1 (56 * it + 8 * a + 5) ++ (step2 t.1 (56 * it + 8 * a + 6) ++ (step2 t.1 (56 * it + 8 * a + 7) ++ F)))) := by
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  have e0 : (56 * it + 8 * a + 4) % 8 = 4 := by omega
  have e1 : (56 * it + 8 * a + 4) / 8 = 7 * it + a := by omega
  have e2 : (56 * it + 8 * a + 4) / 4 = 14 * it + 2 * a + 1 := by omega
  have e3 : (56 * it + 8 * a + 4 + 3) / 4 = 14 * it + 2 * a + 1 := by omega
  have e4 : (((56 * it + 8 * a + 4) % 4 = 0) = True) := eq_true (by omega)
  have e5 : (56 * it + 8 * a + 5) % 8 = 5 := by omega
  have e6 : (56 * it + 8 * a + 5) / 8 = 7 * it + a := by omega
  have e7 : (56 * it + 8 * a + 5) / 4 = 14 * it + 2 * a + 1 := by omega
  have e8 : (56 * it + 8 * a + 5 + 3) / 4 = 14 * it + 2 * a + 2 := by omega
  have e9 : (((56 * it + 8 * a + 5) % 4 = 0) = False) := eq_false (by omega)
  have e10 : (56 * it + 8 * a + 6) % 8 = 6 := by omega
  have e11 : (56 * it + 8 * a + 6) / 8 = 7 * it + a := by omega
  have e12 : (56 * it + 8 * a + 6) / 4 = 14 * it + 2 * a + 1 := by omega
  have e13 : (56 * it + 8 * a + 6 + 3) / 4 = 14 * it + 2 * a + 2 := by omega
  have e14 : (((56 * it + 8 * a + 6) % 4 = 0) = False) := eq_false (by omega)
  have e15 : (56 * it + 8 * a + 7) % 8 = 7 := by omega
  have e16 : (56 * it + 8 * a + 7) / 8 = 7 * it + a := by omega
  have e17 : (56 * it + 8 * a + 7) / 4 = 14 * it + 2 * a + 1 := by omega
  have e18 : (56 * it + 8 * a + 7 + 3) / 4 = 14 * it + 2 * a + 2 := by omega
  have e19 : (((56 * it + 8 * a + 7) % 4 = 0) = False) := eq_false (by omega)
  simp only [step2, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, List.cons_append, List.nil_append, List.append_assoc, ↓reduceIte]
  refine Go.alu (pc := 989) (ns := [4, 3]) (w := 32) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 990) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 991) (ns := [(adr t.1 0), 32]) (w := (adr t.1 32)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 992) (ns := [(adr t.1 32), 213056]) (w := (adr t.1 213088)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 993) (ns := [10000000]) (w := 10000000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 994) (o := 213088) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.alu (pc := 995) (ns := [4, 504, (adr t.1 32)]) (w := (adr t.1 2048)) (h.text t) rfl rfl rfl rfl rfl (sMad (by omega) (by omega)) ?_
  refine Go.alu (pc := 996) (ns := [(ln t), 2]) (w := (4 * (ln t))) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 4) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 997) (ns := [(adr t.1 2048), (4 * (ln t))]) (w := (adr t.1 (4 * (ln t) + 2048))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 998) (ns := [(adr t.1 (4 * (ln t) + 2048)), 204800]) (w := (adr t.1 (4 * (ln t) + 206848))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 999) (ns := [(adr t.1 (4 * (ln t) + 206848))]) (w := (adr t.1 (4 * (ln t) + 206848))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.lds (pc := 1000) (o := (4 * (ln t) + 206848)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) (by unfold smBytes; omega) (by simp only [sfaAt, sfbAt] <;> omega) fun v828 => ?_
  refine Go.alu (pc := 1001) (ns := [(adr t.1 (4 * (ln t) + 2048)), 204928]) (w := (adr t.1 (4 * (ln t) + 206976))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 1002) (ns := [(adr t.1 (4 * (ln t) + 206976))]) (w := (adr t.1 (4 * (ln t) + 206976))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.lds (pc := 1003) (o := (4 * (ln t) + 206976)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) (by unfold smBytes; omega) (by simp only [sfaAt, sfbAt] <;> omega) fun v831 => ?_
  refine Go.alu (pc := 1004) (ns := [(adr t.1 (4 * (ln t) + 2048)), 205056]) (w := (adr t.1 (4 * (ln t) + 207104))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 1005) (ns := [(adr t.1 (4 * (ln t) + 207104))]) (w := (adr t.1 (4 * (ln t) + 207104))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.lds (pc := 1006) (o := (4 * (ln t) + 207104)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) (by unfold smBytes; omega) (by simp only [sfaAt, sfbAt] <;> omega) fun v834 => ?_
  refine Go.alu (pc := 1007) (ns := [(adr t.1 (4 * (ln t) + 2048)), 205184]) (w := (adr t.1 (4 * (ln t) + 207232))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 1008) (ns := [(adr t.1 (4 * (ln t) + 207232))]) (w := (adr t.1 (4 * (ln t) + 207232))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.lds (pc := 1009) (o := (4 * (ln t) + 207232)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) (by unfold smBytes; omega) (by simp only [sfaAt, sfbAt] <;> omega) fun v837 => ?_
  refine Go.wbar (pc := 1010) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.alu (pc := 1011) (ns := [(adr t.1 2048), (16 * (ln t))]) (w := (adr t.1 (16 * (ln t) + 2048))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 1012) (ns := [(adr t.1 (16 * (ln t) + 2048)), 204800]) (w := (adr t.1 (16 * (ln t) + 206848))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.sel (b' := ((839, (adr t.1 (16 * (ln t) + 206848))) :: (838, (adr t.1 (16 * (ln t) + 2048))) :: (837, v837) :: (834, v834) :: (831, v831) :: (828, v828) :: (825, (adr t.1 (4 * (ln t) + 2048))) :: (821, 10000000) :: (819, (adr t.1 32)) :: (818, (adr t.1 0)) :: (14, 2) :: (16, (ln t)) :: (762, t.1) :: (763, (16 * (ln t))) :: (764, (pre k G)) :: (765, G) :: (766, it) :: (768, 4) :: (767, P) :: (816, (8 * a + 4)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 1013) (ns := [(adr t.1 (16 * (ln t) + 206848))]) (w := (adr t.1 (16 * (ln t) + 206848))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.stv (pc := 1014) (o := (16 * (ln t) + 206848)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl rfl rfl (by unfold smBytes; omega) (by simp only [sfaAt, sfbAt] <;> omega) ?_
  refine Go.alu (pc := 1015) (ns := [(adr t.1 (4 * (ln t) + 2048)), 208896]) (w := (adr t.1 (4 * (ln t) + 210944))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 1016) (ns := [(adr t.1 (4 * (ln t) + 210944))]) (w := (adr t.1 (4 * (ln t) + 210944))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.lds (pc := 1017) (o := (4 * (ln t) + 210944)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) (by unfold smBytes; omega) (by simp only [sfaAt, sfbAt] <;> omega) fun v843 => ?_
  refine Go.alu (pc := 1018) (ns := [(adr t.1 (4 * (ln t) + 2048)), 209024]) (w := (adr t.1 (4 * (ln t) + 211072))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 1019) (ns := [(adr t.1 (4 * (ln t) + 211072))]) (w := (adr t.1 (4 * (ln t) + 211072))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.lds (pc := 1020) (o := (4 * (ln t) + 211072)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) (by unfold smBytes; omega) (by simp only [sfaAt, sfbAt] <;> omega) fun v846 => ?_
  refine Go.alu (pc := 1021) (ns := [(adr t.1 (4 * (ln t) + 2048)), 209152]) (w := (adr t.1 (4 * (ln t) + 211200))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 1022) (ns := [(adr t.1 (4 * (ln t) + 211200))]) (w := (adr t.1 (4 * (ln t) + 211200))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.lds (pc := 1023) (o := (4 * (ln t) + 211200)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) (by unfold smBytes; omega) (by simp only [sfaAt, sfbAt] <;> omega) fun v849 => ?_
  refine Go.alu (pc := 1024) (ns := [(adr t.1 (4 * (ln t) + 2048)), 209280]) (w := (adr t.1 (4 * (ln t) + 211328))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 1025) (ns := [(adr t.1 (4 * (ln t) + 211328))]) (w := (adr t.1 (4 * (ln t) + 211328))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.lds (pc := 1026) (o := (4 * (ln t) + 211328)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) (by unfold smBytes; omega) (by simp only [sfaAt, sfbAt] <;> omega) fun v852 => ?_
  refine Go.wbar (pc := 1027) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.alu (pc := 1028) (ns := [(adr t.1 (16 * (ln t) + 2048)), 208896]) (w := (adr t.1 (16 * (ln t) + 210944))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 1029) (ns := [(adr t.1 (16 * (ln t) + 210944))]) (w := (adr t.1 (16 * (ln t) + 210944))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.stv (pc := 1030) (o := (16 * (ln t) + 210944)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl rfl rfl (by unfold smBytes; omega) (by simp only [sfaAt, sfbAt] <;> omega) ?_
  refine Go.fence (pc := 1031) h rfl rfl (by first | rfl | omega) ?_
  refine Go.fence (pc := 1032) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 1033) (ns := [(adr t.1 32), 212992]) (w := (adr t.1 213024)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.arrive (pc := 1034) (c := t.1) (o := 213024) (tx := 0) h rfl rfl (by first | rfl | omega) (.inl ⟨rfl, rfl⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v856 => ?_
  refine Go.alu (pc := 1035) (ns := [4, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1036) (ns := [4, 1]) (w := 5) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := ((858, 5) :: (857, 0) :: (821, 10000000) :: (818, (adr t.1 0)) :: (14, 2) :: (16, (ln t)) :: (762, t.1) :: (763, (16 * (ln t))) :: (764, (pre k G)) :: (765, G) :: (766, it) :: (767, P) :: (816, (8 * a + 4)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 1037) (ns := [0, 5, 0]) (w := 5) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1038) (ns := [5, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1039) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1040) (ns := [P, 0]) (w := P) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.alu (pc := 1041) (ns := [5, 3]) (w := 40) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1042) (ns := [(adr t.1 0), 40]) (w := (adr t.1 40)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 1043) (ns := [(adr t.1 40), 213056]) (w := (adr t.1 213096)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.wait (pc := 1044) (o := 213096) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.fence (pc := 1045) h rfl rfl (by first | rfl | omega) ?_
  refine Go.fence (pc := 1046) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 1047) (ns := [(adr t.1 40), 212992]) (w := (adr t.1 213032)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.arrive (pc := 1048) (c := t.1) (o := 213032) (tx := 0) h rfl rfl (by first | rfl | omega) (.inl ⟨rfl, rfl⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v868 => ?_
  refine Go.alu (pc := 1049) (ns := [5, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1050) (ns := [5, 1]) (w := 6) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1051) (ns := [0, 6, 0]) (w := 6) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1052) (ns := [6, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1053) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1054) (ns := [P, 0]) (w := P) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.alu (pc := 1055) (ns := [6, 3]) (w := 48) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1056) (ns := [(adr t.1 0), 48]) (w := (adr t.1 48)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 1057) (ns := [(adr t.1 48), 213056]) (w := (adr t.1 213104)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.wait (pc := 1058) (o := 213104) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.fence (pc := 1059) h rfl rfl (by first | rfl | omega) ?_
  refine Go.fence (pc := 1060) h rfl rfl (by first | rfl | omega) ?_
  refine Go.sel (b' := ((876, (adr t.1 48)) :: (874, P) :: (871, 6) :: (821, 10000000) :: (818, (adr t.1 0)) :: (14, 2) :: (16, (ln t)) :: (762, t.1) :: (763, (16 * (ln t))) :: (764, (pre k G)) :: (765, G) :: (766, it) :: (816, (8 * a + 4)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 1061) (ns := [(adr t.1 48), 212992]) (w := (adr t.1 213040)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.arrive (pc := 1062) (c := t.1) (o := 213040) (tx := 0) h rfl rfl (by first | rfl | omega) (.inl ⟨rfl, rfl⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v880 => ?_
  refine Go.alu (pc := 1063) (ns := [6, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1064) (ns := [6, 1]) (w := 7) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1065) (ns := [0, 7, 0]) (w := 7) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1066) (ns := [7, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1067) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1068) (ns := [P, 0]) (w := P) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.alu (pc := 1069) (ns := [7, 3]) (w := 56) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1070) (ns := [(adr t.1 0), 56]) (w := (adr t.1 56)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 1071) (ns := [(adr t.1 56), 213056]) (w := (adr t.1 213112)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.wait (pc := 1072) (o := 213112) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.fence (pc := 1073) h rfl rfl (by first | rfl | omega) ?_
  refine Go.fence (pc := 1074) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 1075) (ns := [(adr t.1 56), 212992]) (w := (adr t.1 213048)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.arrive (pc := 1076) (c := t.1) (o := 213048) (tx := 0) h rfl rfl (by first | rfl | omega) (.inl ⟨rfl, rfl⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v892 => ?_
  refine Go.alu (pc := 1077) (ns := [7, 7]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1078) (ns := [7, 1]) (w := 8) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1079) (ns := [0, 8, 1]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1080) (ns := [0, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1081) (ns := [1, 0, 1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1082) (ns := [P, 1]) (w := (1 - P)) (h.text t) rfl rfl rfl rfl rfl ((a_flip (by omega) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1083) (ns := [(8 * a + 4), 4]) (w := (8 * a + 8)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.sel (b' := ((816, (8 * a + 8)) :: (767, (1 - P)) :: (768, 0) :: (14, 2) :: (16, (ln t)) :: (762, t.1) :: (763, (16 * (ln t))) :: (764, (pre k G)) :: (765, G) :: (766, it) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

theorem w2_again (h : Setup k d) {m : Nat} {G it s P v : Nat} (hv : v < 56)
    (cont : Go k d t n 989 m 4 ((14, 2) :: (16, (ln t)) :: (762, t.1) :: (763, (16 * (ln t))) :: (764, (pre k G)) :: (765, G) :: (766, it) :: (768, s) :: (767, P) :: (816, v) :: cnts k) F) :
    Go k d t (n + 3) 1084 m 4 ((14, 2) :: (16, (ln t)) :: (762, t.1) :: (763, (16 * (ln t))) :: (764, (pre k G)) :: (765, G) :: (766, it) :: (768, s) :: (767, P) :: (816, v) :: cnts k) (F) := by
  refine Go.alu (pc := 1084) (ns := [v, 56]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_eq ..).trans (ind_zero (by omega))) ?_
  refine Go.past (pc := 1085) (h.text t) rfl rfl rfl rfl ?_
  refine Go.jump (pc := 1086) (h.text t) rfl rfl ?_
  refine Go.sel (b' := ((14, 2) :: (16, (ln t)) :: (762, t.1) :: (763, (16 * (ln t))) :: (764, (pre k G)) :: (765, G) :: (766, it) :: (768, s) :: (767, P) :: (816, v) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

theorem w2_leave (h : Setup k d) {m : Nat} {G it s P v : Nat} (hv : v = 56) (hb : it < 2 ^ 24)
    (cont : Go k d t n 940 m 4 ((766, (it + 1)) :: (14, 2) :: (16, (ln t)) :: (762, t.1) :: (763, (16 * (ln t))) :: (764, (pre k G)) :: (765, G) :: (768, s) :: (767, P) :: cnts k) F) :
    Go k d t (n + 3) 1084 m 4 ((14, 2) :: (16, (ln t)) :: (762, t.1) :: (763, (16 * (ln t))) :: (764, (pre k G)) :: (765, G) :: (766, it) :: (768, s) :: (767, P) :: (816, v) :: cnts k) (F) := by
  refine Go.alu (pc := 1084) (ns := [v, 56]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_eq ..).trans (ind_one (by omega))) ?_
  refine Go.taken (pc := 1085) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 939) (ns := [it, 1]) (w := (it + 1)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.sel (b' := ((766, (it + 1)) :: (14, 2) :: (16, (ln t)) :: (762, t.1) :: (763, (16 * (ln t))) :: (764, (pre k G)) :: (765, G) :: (768, s) :: (767, P) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

theorem w2_place (h : Setup k d) {m : Nat} {G it P : Nat}
    (cont : Go k d t n 989 m 4 ((816, 0) :: (14, 2) :: (16, (ln t)) :: (762, t.1) :: (763, (16 * (ln t))) :: (764, (pre k G)) :: (765, G) :: (766, it) :: (768, 0) :: (767, P) :: cnts k) F) :
    Go k d t (n + 1) 988 m 4 ((14, 2) :: (16, (ln t)) :: (762, t.1) :: (763, (16 * (ln t))) :: (764, (pre k G)) :: (765, G) :: (766, it) :: (768, 0) :: (767, P) :: cnts k) (F) := by
  refine Go.alu (pc := 988) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := ((816, 0) :: (14, 2) :: (16, (ln t)) :: (762, t.1) :: (763, (16 * (ln t))) :: (764, (pre k G)) :: (765, G) :: (766, it) :: (768, 0) :: (767, P) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

end
end Lachesis.MoeGemm
