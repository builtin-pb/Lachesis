import Kernels.MoeGemmSecond.Walk

/-! # The block that has the copies made: its tiles

Written by `scripts/walk0.py`. -/

namespace Lachesis.MoeGemmSecond
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {n : Nat} {F : List Entry}

theorem w0_head (h : Setup k d) {m : Nat} {i G it I : Nat} (hi : i = t.1.val + 148 * it) (hI : (I + 1) % 4294967296 = it) (hb : i < 2 ^ 30) {P rk : Nat} (hG : G < 32)
    (cont : Go k d t n 205 m 4 ((155, (pre k G)) :: (154, 32) :: (153, 1) :: (151, i) :: (149, it) :: (0, rk) :: (5, (k.arg 1)) :: (14, 0) :: (127, t.1) :: (131, 4398048608256) :: (135, 4398048870400) :: (139, 4398048083968) :: (143, 4398048346112) :: (147, 0) :: (148, P) :: (146, G) :: cnts k) F) :
    Go k d t (n + 8) 197 m 4 ((0, rk) :: (5, (k.arg 1)) :: (14, 0) :: (127, t.1) :: (131, 4398048608256) :: (135, 4398048870400) :: (139, 4398048083968) :: (143, 4398048346112) :: (147, 0) :: (148, P) :: (144, I) :: (146, G) :: (145, (pre k G)) :: cnts k) (F) := by
  have hA := arg_lt h; have hc := t.1.isLt
  refine Go.alu (pc := 197) (ns := [I, 1]) (w := it) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 198) (ns := [I, 148, t.1]) (w := (((I * 148 + t.1) % 4294967296))) (h.text t) rfl rfl rfl rfl rfl ((a_mad ..).trans rfl) ?_
  refine Go.alu (pc := 199) (ns := [(((I * 148 + t.1) % 4294967296)), 148]) (w := i) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 200) (ns := [G, 32]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_eq ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 201) (ns := [1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 202) (ns := [32]) (w := 32) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 203) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 204) (ns := [(pre k G)]) (w := (pre k G)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := ((155, (pre k G)) :: (154, 32) :: (153, 1) :: (151, i) :: (149, it) :: (0, rk) :: (5, (k.arg 1)) :: (14, 0) :: (127, t.1) :: (131, 4398048608256) :: (135, 4398048870400) :: (139, 4398048083968) :: (143, 4398048346112) :: (147, 0) :: (148, P) :: (146, G) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

theorem w0_out (h : Setup k d) {m : Nat} {i it I : Nat} (hi : i = t.1.val + 148 * it) (hI : (I + 1) % 4294967296 = it) (hb : i < 2 ^ 30) {P rk : Nat}
    (cont : Go k d t n 274 m 4 [(14, 0), (147, 0), (148, P)] F) :
    Go k d t (n + 9) 197 m 4 ((0, rk) :: (5, (k.arg 1)) :: (14, 0) :: (127, t.1) :: (131, 4398048608256) :: (135, 4398048870400) :: (139, 4398048083968) :: (143, 4398048346112) :: (147, 0) :: (148, P) :: (144, I) :: (146, 32) :: (145, (pre k 32)) :: cnts k) (F) := by
  have hA := arg_lt h; have hc := t.1.isLt
  refine Go.alu (pc := 197) (ns := [I, 1]) (w := it) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 198) (ns := [I, 148, t.1]) (w := (((I * 148 + t.1) % 4294967296))) (h.text t) rfl rfl rfl rfl rfl ((a_mad ..).trans rfl) ?_
  refine Go.alu (pc := 199) (ns := [(((I * 148 + t.1) % 4294967296)), 148]) (w := i) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 200) (ns := [32, 32]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_eq ..).trans (ind_one (by omega))) ?_
  refine Go.alu (pc := 201) (ns := [1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 202) (ns := [32]) (w := 32) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 203) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 272) (ns := [1]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 273) (h.text t) rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(14, 0), (147, 0), (148, P)]) ⟨rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem w0_found (h : Setup k d) {m : Nat} {i G it I : Nat} (hi : i = t.1.val + 148 * it) (hI : (I + 1) % 4294967296 = it) (hb : i < 2 ^ 30) {P rk : Nat} (hG : G < 32) (hh : i < 56 * pre k (G + 1))
    (cont : Go k d t n 257 m 4 ((198, (mbs k G)) :: (0, rk) :: (5, (k.arg 1)) :: (14, 0) :: (127, t.1) :: (131, 4398048608256) :: (135, 4398048870400) :: (139, 4398048083968) :: (143, 4398048346112) :: (147, 0) :: (148, P) :: (149, it) :: (151, i) :: (146, G) :: (155, (pre k G)) :: cnts k) F) :
    Go k d t (n + 47) 205 m 4 ((0, rk) :: (5, (k.arg 1)) :: (14, 0) :: (127, t.1) :: (131, 4398048608256) :: (135, 4398048870400) :: (139, 4398048083968) :: (143, 4398048346112) :: (147, 0) :: (148, P) :: (153, 1) :: (154, 32) :: (149, it) :: (151, i) :: (146, G) :: (155, (pre k G)) :: cnts k) (F) := by
  have hA := arg_lt h; have hc := t.1.isLt
  have hp : pre k (G + 1) = pre k G + mbs k G := rfl; have hs := pre_small h (g := G + 1) (by omega); have hn := count_lt h (g := G) (by omega); have hm := roomM h
  refine Go.alu (pc := 205) (ns := [G, 1]) (w := ((G / 2 ^ 0 % 2 * 2 ^ 0))) (h.text t) rfl rfl rfl rfl rfl (a_bit (k := 0) rfl (by decide)) ?_
  refine Go.alu (pc := 206) (ns := [((G / 2 ^ 0 % 2 * 2 ^ 0)), 0]) (w := (G % 2)) (h.text t) rfl rfl rfl rfl rfl bit_ne ?_
  refine Go.alu (pc := 207) (ns := [(MoeGemmSecond.count k 1), (MoeGemmSecond.count k 0), (G % 2)]) (w := (MoeGemmSecond.count k (0 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemmSecond.count k) (b := 0)) ?_
  refine Go.alu (pc := 208) (ns := [(MoeGemmSecond.count k 3), (MoeGemmSecond.count k 2), (G % 2)]) (w := (MoeGemmSecond.count k (2 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemmSecond.count k) (b := 2)) ?_
  refine Go.alu (pc := 209) (ns := [G, 2]) (w := ((G / 2 ^ 1 % 2 * 2 ^ 1))) (h.text t) rfl rfl rfl rfl rfl (a_bit (k := 1) rfl (by decide)) ?_
  refine Go.alu (pc := 210) (ns := [((G / 2 ^ 1 % 2 * 2 ^ 1)), 0]) (w := (1 - G / 2 ^ 1 % 2)) (h.text t) rfl rfl rfl rfl rfl bit_eq ?_
  refine Go.alu (pc := 211) (ns := [(MoeGemmSecond.count k (0 + G % 2)), (MoeGemmSecond.count k (2 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemmSecond.count k (0 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemmSecond.count k) (b := 0) (i := 1)) ?_
  refine Go.alu (pc := 212) (ns := [(MoeGemmSecond.count k 5), (MoeGemmSecond.count k 4), (G % 2)]) (w := (MoeGemmSecond.count k (4 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemmSecond.count k) (b := 4)) ?_
  refine Go.alu (pc := 213) (ns := [(MoeGemmSecond.count k 7), (MoeGemmSecond.count k 6), (G % 2)]) (w := (MoeGemmSecond.count k (6 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemmSecond.count k) (b := 6)) ?_
  refine Go.alu (pc := 214) (ns := [(MoeGemmSecond.count k (4 + G % 2)), (MoeGemmSecond.count k (6 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemmSecond.count k (4 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemmSecond.count k) (b := 4) (i := 1)) ?_
  refine Go.alu (pc := 215) (ns := [G, 4]) (w := ((G / 2 ^ 2 % 2 * 2 ^ 2))) (h.text t) rfl rfl rfl rfl rfl (a_bit (k := 2) rfl (by decide)) ?_
  refine Go.alu (pc := 216) (ns := [((G / 2 ^ 2 % 2 * 2 ^ 2)), 0]) (w := (1 - G / 2 ^ 2 % 2)) (h.text t) rfl rfl rfl rfl rfl bit_eq ?_
  refine Go.alu (pc := 217) (ns := [(MoeGemmSecond.count k (0 + G % 4)), (MoeGemmSecond.count k (4 + G % 4)), (1 - G / 2 ^ 2 % 2)]) (w := (MoeGemmSecond.count k (0 + G % 8))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemmSecond.count k) (b := 0) (i := 2)) ?_
  refine Go.alu (pc := 218) (ns := [(MoeGemmSecond.count k 9), (MoeGemmSecond.count k 8), (G % 2)]) (w := (MoeGemmSecond.count k (8 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemmSecond.count k) (b := 8)) ?_
  refine Go.alu (pc := 219) (ns := [(MoeGemmSecond.count k 11), (MoeGemmSecond.count k 10), (G % 2)]) (w := (MoeGemmSecond.count k (10 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemmSecond.count k) (b := 10)) ?_
  refine Go.alu (pc := 220) (ns := [(MoeGemmSecond.count k (8 + G % 2)), (MoeGemmSecond.count k (10 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemmSecond.count k (8 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemmSecond.count k) (b := 8) (i := 1)) ?_
  refine Go.alu (pc := 221) (ns := [(MoeGemmSecond.count k 13), (MoeGemmSecond.count k 12), (G % 2)]) (w := (MoeGemmSecond.count k (12 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemmSecond.count k) (b := 12)) ?_
  refine Go.alu (pc := 222) (ns := [(MoeGemmSecond.count k 15), (MoeGemmSecond.count k 14), (G % 2)]) (w := (MoeGemmSecond.count k (14 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemmSecond.count k) (b := 14)) ?_
  refine Go.alu (pc := 223) (ns := [(MoeGemmSecond.count k (12 + G % 2)), (MoeGemmSecond.count k (14 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemmSecond.count k (12 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemmSecond.count k) (b := 12) (i := 1)) ?_
  refine Go.alu (pc := 224) (ns := [(MoeGemmSecond.count k (8 + G % 4)), (MoeGemmSecond.count k (12 + G % 4)), (1 - G / 2 ^ 2 % 2)]) (w := (MoeGemmSecond.count k (8 + G % 8))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemmSecond.count k) (b := 8) (i := 2)) ?_
  refine Go.alu (pc := 225) (ns := [G, 8]) (w := ((G / 2 ^ 3 % 2 * 2 ^ 3))) (h.text t) rfl rfl rfl rfl rfl (a_bit (k := 3) rfl (by decide)) ?_
  refine Go.alu (pc := 226) (ns := [((G / 2 ^ 3 % 2 * 2 ^ 3)), 0]) (w := (1 - G / 2 ^ 3 % 2)) (h.text t) rfl rfl rfl rfl rfl bit_eq ?_
  refine Go.alu (pc := 227) (ns := [(MoeGemmSecond.count k (0 + G % 8)), (MoeGemmSecond.count k (8 + G % 8)), (1 - G / 2 ^ 3 % 2)]) (w := (MoeGemmSecond.count k (0 + G % 16))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemmSecond.count k) (b := 0) (i := 3)) ?_
  refine Go.alu (pc := 228) (ns := [(MoeGemmSecond.count k 17), (MoeGemmSecond.count k 16), (G % 2)]) (w := (MoeGemmSecond.count k (16 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemmSecond.count k) (b := 16)) ?_
  refine Go.sel (b' := ((179, (MoeGemmSecond.count k (16 + G % 2))) :: (178, (MoeGemmSecond.count k (0 + G % 16))) :: (177, (1 - G / 2 ^ 3 % 2)) :: (167, (1 - G / 2 ^ 2 % 2)) :: (161, (1 - G / 2 ^ 1 % 2)) :: (157, (G % 2)) :: (0, rk) :: (5, (k.arg 1)) :: (14, 0) :: (127, t.1) :: (131, 4398048608256) :: (135, 4398048870400) :: (139, 4398048083968) :: (143, 4398048346112) :: (147, 0) :: (148, P) :: (153, 1) :: (154, 32) :: (149, it) :: (151, i) :: (146, G) :: (155, (pre k G)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 229) (ns := [(MoeGemmSecond.count k 19), (MoeGemmSecond.count k 18), (G % 2)]) (w := (MoeGemmSecond.count k (18 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemmSecond.count k) (b := 18)) ?_
  refine Go.alu (pc := 230) (ns := [(MoeGemmSecond.count k (16 + G % 2)), (MoeGemmSecond.count k (18 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemmSecond.count k (16 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemmSecond.count k) (b := 16) (i := 1)) ?_
  refine Go.alu (pc := 231) (ns := [(MoeGemmSecond.count k 21), (MoeGemmSecond.count k 20), (G % 2)]) (w := (MoeGemmSecond.count k (20 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemmSecond.count k) (b := 20)) ?_
  refine Go.alu (pc := 232) (ns := [(MoeGemmSecond.count k 23), (MoeGemmSecond.count k 22), (G % 2)]) (w := (MoeGemmSecond.count k (22 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemmSecond.count k) (b := 22)) ?_
  refine Go.alu (pc := 233) (ns := [(MoeGemmSecond.count k (20 + G % 2)), (MoeGemmSecond.count k (22 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemmSecond.count k (20 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemmSecond.count k) (b := 20) (i := 1)) ?_
  refine Go.alu (pc := 234) (ns := [(MoeGemmSecond.count k (16 + G % 4)), (MoeGemmSecond.count k (20 + G % 4)), (1 - G / 2 ^ 2 % 2)]) (w := (MoeGemmSecond.count k (16 + G % 8))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemmSecond.count k) (b := 16) (i := 2)) ?_
  refine Go.alu (pc := 235) (ns := [(MoeGemmSecond.count k 25), (MoeGemmSecond.count k 24), (G % 2)]) (w := (MoeGemmSecond.count k (24 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemmSecond.count k) (b := 24)) ?_
  refine Go.alu (pc := 236) (ns := [(MoeGemmSecond.count k 27), (MoeGemmSecond.count k 26), (G % 2)]) (w := (MoeGemmSecond.count k (26 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemmSecond.count k) (b := 26)) ?_
  refine Go.alu (pc := 237) (ns := [(MoeGemmSecond.count k (24 + G % 2)), (MoeGemmSecond.count k (26 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemmSecond.count k (24 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemmSecond.count k) (b := 24) (i := 1)) ?_
  refine Go.alu (pc := 238) (ns := [(MoeGemmSecond.count k 29), (MoeGemmSecond.count k 28), (G % 2)]) (w := (MoeGemmSecond.count k (28 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemmSecond.count k) (b := 28)) ?_
  refine Go.alu (pc := 239) (ns := [(MoeGemmSecond.count k 31), (MoeGemmSecond.count k 30), (G % 2)]) (w := (MoeGemmSecond.count k (30 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemmSecond.count k) (b := 30)) ?_
  refine Go.alu (pc := 240) (ns := [(MoeGemmSecond.count k (28 + G % 2)), (MoeGemmSecond.count k (30 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemmSecond.count k (28 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemmSecond.count k) (b := 28) (i := 1)) ?_
  refine Go.alu (pc := 241) (ns := [(MoeGemmSecond.count k (24 + G % 4)), (MoeGemmSecond.count k (28 + G % 4)), (1 - G / 2 ^ 2 % 2)]) (w := (MoeGemmSecond.count k (24 + G % 8))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemmSecond.count k) (b := 24) (i := 2)) ?_
  refine Go.alu (pc := 242) (ns := [(MoeGemmSecond.count k (16 + G % 8)), (MoeGemmSecond.count k (24 + G % 8)), (1 - G / 2 ^ 3 % 2)]) (w := (MoeGemmSecond.count k (16 + G % 16))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemmSecond.count k) (b := 16) (i := 3)) ?_
  refine Go.alu (pc := 243) (ns := [G, 16]) (w := ((G / 2 ^ 4 % 2 * 2 ^ 4))) (h.text t) rfl rfl rfl rfl rfl (a_bit (k := 4) rfl (by decide)) ?_
  refine Go.alu (pc := 244) (ns := [((G / 2 ^ 4 % 2 * 2 ^ 4)), 0]) (w := (1 - G / 2 ^ 4 % 2)) (h.text t) rfl rfl rfl rfl rfl bit_eq ?_
  refine Go.alu (pc := 245) (ns := [(MoeGemmSecond.count k (0 + G % 16)), (MoeGemmSecond.count k (16 + G % 16)), (1 - G / 2 ^ 4 % 2)]) (w := (MoeGemmSecond.count k G)) (h.text t) rfl rfl rfl rfl rfl ((pick_bit (f := MoeGemmSecond.count k) (b := 0) (i := 4)).trans (congrArg (MoeGemmSecond.count k) (by omega))) ?_
  refine Go.alu (pc := 246) (ns := [(MoeGemmSecond.count k G), 127]) (w := ((MoeGemmSecond.count k G) + 127)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 247) (ns := [((MoeGemmSecond.count k G) + 127), 7]) (w := (mbs k G)) (h.text t) rfl rfl rfl rfl rfl ((a_shr_div (P := 128) (by decide)).trans (by unfold mbs; omega)) ?_
  refine Go.alu (pc := 248) (ns := [(mbs k G), (pre k G)]) (w := (pre k (G + 1))) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 249) (ns := [(pre k (G + 1)), 56]) (w := (56 * (pre k (G + 1)))) (h.text t) rfl rfl rfl rfl rfl ((a_mul ..).trans (by omega)) ?_
  refine Go.alu (pc := 250) (ns := [i, (56 * (pre k (G + 1)))]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_ltu ..).trans (ind_one (by omega))) ?_
  refine Go.taken (pc := 251) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := ((198, (mbs k G)) :: (0, rk) :: (5, (k.arg 1)) :: (14, 0) :: (127, t.1) :: (131, 4398048608256) :: (135, 4398048870400) :: (139, 4398048083968) :: (143, 4398048346112) :: (147, 0) :: (148, P) :: (149, it) :: (151, i) :: (146, G) :: (155, (pre k G)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

theorem w0_next (h : Setup k d) {m : Nat} {i G it I : Nat} (hi : i = t.1.val + 148 * it) (hI : (I + 1) % 4294967296 = it) (hb : i < 2 ^ 30) {P rk : Nat} (hG : G + 1 < 32) (hh : 56 * pre k (G + 1) ≤ i)
    (cont : Go k d t n 205 m 4 ((155, (pre k (G + 1))) :: (146, (G + 1)) :: (0, rk) :: (5, (k.arg 1)) :: (14, 0) :: (127, t.1) :: (131, 4398048608256) :: (135, 4398048870400) :: (139, 4398048083968) :: (143, 4398048346112) :: (147, 0) :: (148, P) :: (153, 1) :: (154, 32) :: (149, it) :: (151, i) :: cnts k) F) :
    Go k d t (n + 52) 205 m 4 ((0, rk) :: (5, (k.arg 1)) :: (14, 0) :: (127, t.1) :: (131, 4398048608256) :: (135, 4398048870400) :: (139, 4398048083968) :: (143, 4398048346112) :: (147, 0) :: (148, P) :: (153, 1) :: (154, 32) :: (149, it) :: (151, i) :: (146, G) :: (155, (pre k G)) :: cnts k) (F) := by
  have hA := arg_lt h; have hc := t.1.isLt
  have hp : pre k (G + 1) = pre k G + mbs k G := rfl; have hs := pre_small h (g := G + 1) (by omega); have hn := count_lt h (g := G) (by omega); have hm := roomM h
  refine Go.alu (pc := 205) (ns := [G, 1]) (w := ((G / 2 ^ 0 % 2 * 2 ^ 0))) (h.text t) rfl rfl rfl rfl rfl (a_bit (k := 0) rfl (by decide)) ?_
  refine Go.alu (pc := 206) (ns := [((G / 2 ^ 0 % 2 * 2 ^ 0)), 0]) (w := (G % 2)) (h.text t) rfl rfl rfl rfl rfl bit_ne ?_
  refine Go.alu (pc := 207) (ns := [(MoeGemmSecond.count k 1), (MoeGemmSecond.count k 0), (G % 2)]) (w := (MoeGemmSecond.count k (0 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemmSecond.count k) (b := 0)) ?_
  refine Go.alu (pc := 208) (ns := [(MoeGemmSecond.count k 3), (MoeGemmSecond.count k 2), (G % 2)]) (w := (MoeGemmSecond.count k (2 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemmSecond.count k) (b := 2)) ?_
  refine Go.alu (pc := 209) (ns := [G, 2]) (w := ((G / 2 ^ 1 % 2 * 2 ^ 1))) (h.text t) rfl rfl rfl rfl rfl (a_bit (k := 1) rfl (by decide)) ?_
  refine Go.alu (pc := 210) (ns := [((G / 2 ^ 1 % 2 * 2 ^ 1)), 0]) (w := (1 - G / 2 ^ 1 % 2)) (h.text t) rfl rfl rfl rfl rfl bit_eq ?_
  refine Go.alu (pc := 211) (ns := [(MoeGemmSecond.count k (0 + G % 2)), (MoeGemmSecond.count k (2 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemmSecond.count k (0 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemmSecond.count k) (b := 0) (i := 1)) ?_
  refine Go.alu (pc := 212) (ns := [(MoeGemmSecond.count k 5), (MoeGemmSecond.count k 4), (G % 2)]) (w := (MoeGemmSecond.count k (4 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemmSecond.count k) (b := 4)) ?_
  refine Go.alu (pc := 213) (ns := [(MoeGemmSecond.count k 7), (MoeGemmSecond.count k 6), (G % 2)]) (w := (MoeGemmSecond.count k (6 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemmSecond.count k) (b := 6)) ?_
  refine Go.alu (pc := 214) (ns := [(MoeGemmSecond.count k (4 + G % 2)), (MoeGemmSecond.count k (6 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemmSecond.count k (4 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemmSecond.count k) (b := 4) (i := 1)) ?_
  refine Go.alu (pc := 215) (ns := [G, 4]) (w := ((G / 2 ^ 2 % 2 * 2 ^ 2))) (h.text t) rfl rfl rfl rfl rfl (a_bit (k := 2) rfl (by decide)) ?_
  refine Go.alu (pc := 216) (ns := [((G / 2 ^ 2 % 2 * 2 ^ 2)), 0]) (w := (1 - G / 2 ^ 2 % 2)) (h.text t) rfl rfl rfl rfl rfl bit_eq ?_
  refine Go.alu (pc := 217) (ns := [(MoeGemmSecond.count k (0 + G % 4)), (MoeGemmSecond.count k (4 + G % 4)), (1 - G / 2 ^ 2 % 2)]) (w := (MoeGemmSecond.count k (0 + G % 8))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemmSecond.count k) (b := 0) (i := 2)) ?_
  refine Go.alu (pc := 218) (ns := [(MoeGemmSecond.count k 9), (MoeGemmSecond.count k 8), (G % 2)]) (w := (MoeGemmSecond.count k (8 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemmSecond.count k) (b := 8)) ?_
  refine Go.alu (pc := 219) (ns := [(MoeGemmSecond.count k 11), (MoeGemmSecond.count k 10), (G % 2)]) (w := (MoeGemmSecond.count k (10 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemmSecond.count k) (b := 10)) ?_
  refine Go.alu (pc := 220) (ns := [(MoeGemmSecond.count k (8 + G % 2)), (MoeGemmSecond.count k (10 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemmSecond.count k (8 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemmSecond.count k) (b := 8) (i := 1)) ?_
  refine Go.alu (pc := 221) (ns := [(MoeGemmSecond.count k 13), (MoeGemmSecond.count k 12), (G % 2)]) (w := (MoeGemmSecond.count k (12 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemmSecond.count k) (b := 12)) ?_
  refine Go.alu (pc := 222) (ns := [(MoeGemmSecond.count k 15), (MoeGemmSecond.count k 14), (G % 2)]) (w := (MoeGemmSecond.count k (14 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemmSecond.count k) (b := 14)) ?_
  refine Go.alu (pc := 223) (ns := [(MoeGemmSecond.count k (12 + G % 2)), (MoeGemmSecond.count k (14 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemmSecond.count k (12 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemmSecond.count k) (b := 12) (i := 1)) ?_
  refine Go.alu (pc := 224) (ns := [(MoeGemmSecond.count k (8 + G % 4)), (MoeGemmSecond.count k (12 + G % 4)), (1 - G / 2 ^ 2 % 2)]) (w := (MoeGemmSecond.count k (8 + G % 8))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemmSecond.count k) (b := 8) (i := 2)) ?_
  refine Go.alu (pc := 225) (ns := [G, 8]) (w := ((G / 2 ^ 3 % 2 * 2 ^ 3))) (h.text t) rfl rfl rfl rfl rfl (a_bit (k := 3) rfl (by decide)) ?_
  refine Go.alu (pc := 226) (ns := [((G / 2 ^ 3 % 2 * 2 ^ 3)), 0]) (w := (1 - G / 2 ^ 3 % 2)) (h.text t) rfl rfl rfl rfl rfl bit_eq ?_
  refine Go.alu (pc := 227) (ns := [(MoeGemmSecond.count k (0 + G % 8)), (MoeGemmSecond.count k (8 + G % 8)), (1 - G / 2 ^ 3 % 2)]) (w := (MoeGemmSecond.count k (0 + G % 16))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemmSecond.count k) (b := 0) (i := 3)) ?_
  refine Go.alu (pc := 228) (ns := [(MoeGemmSecond.count k 17), (MoeGemmSecond.count k 16), (G % 2)]) (w := (MoeGemmSecond.count k (16 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemmSecond.count k) (b := 16)) ?_
  refine Go.sel (b' := ((179, (MoeGemmSecond.count k (16 + G % 2))) :: (178, (MoeGemmSecond.count k (0 + G % 16))) :: (177, (1 - G / 2 ^ 3 % 2)) :: (167, (1 - G / 2 ^ 2 % 2)) :: (161, (1 - G / 2 ^ 1 % 2)) :: (157, (G % 2)) :: (0, rk) :: (5, (k.arg 1)) :: (14, 0) :: (127, t.1) :: (131, 4398048608256) :: (135, 4398048870400) :: (139, 4398048083968) :: (143, 4398048346112) :: (147, 0) :: (148, P) :: (153, 1) :: (154, 32) :: (149, it) :: (151, i) :: (146, G) :: (155, (pre k G)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 229) (ns := [(MoeGemmSecond.count k 19), (MoeGemmSecond.count k 18), (G % 2)]) (w := (MoeGemmSecond.count k (18 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemmSecond.count k) (b := 18)) ?_
  refine Go.alu (pc := 230) (ns := [(MoeGemmSecond.count k (16 + G % 2)), (MoeGemmSecond.count k (18 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemmSecond.count k (16 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemmSecond.count k) (b := 16) (i := 1)) ?_
  refine Go.alu (pc := 231) (ns := [(MoeGemmSecond.count k 21), (MoeGemmSecond.count k 20), (G % 2)]) (w := (MoeGemmSecond.count k (20 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemmSecond.count k) (b := 20)) ?_
  refine Go.alu (pc := 232) (ns := [(MoeGemmSecond.count k 23), (MoeGemmSecond.count k 22), (G % 2)]) (w := (MoeGemmSecond.count k (22 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemmSecond.count k) (b := 22)) ?_
  refine Go.alu (pc := 233) (ns := [(MoeGemmSecond.count k (20 + G % 2)), (MoeGemmSecond.count k (22 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemmSecond.count k (20 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemmSecond.count k) (b := 20) (i := 1)) ?_
  refine Go.alu (pc := 234) (ns := [(MoeGemmSecond.count k (16 + G % 4)), (MoeGemmSecond.count k (20 + G % 4)), (1 - G / 2 ^ 2 % 2)]) (w := (MoeGemmSecond.count k (16 + G % 8))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemmSecond.count k) (b := 16) (i := 2)) ?_
  refine Go.alu (pc := 235) (ns := [(MoeGemmSecond.count k 25), (MoeGemmSecond.count k 24), (G % 2)]) (w := (MoeGemmSecond.count k (24 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemmSecond.count k) (b := 24)) ?_
  refine Go.alu (pc := 236) (ns := [(MoeGemmSecond.count k 27), (MoeGemmSecond.count k 26), (G % 2)]) (w := (MoeGemmSecond.count k (26 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemmSecond.count k) (b := 26)) ?_
  refine Go.alu (pc := 237) (ns := [(MoeGemmSecond.count k (24 + G % 2)), (MoeGemmSecond.count k (26 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemmSecond.count k (24 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemmSecond.count k) (b := 24) (i := 1)) ?_
  refine Go.alu (pc := 238) (ns := [(MoeGemmSecond.count k 29), (MoeGemmSecond.count k 28), (G % 2)]) (w := (MoeGemmSecond.count k (28 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemmSecond.count k) (b := 28)) ?_
  refine Go.alu (pc := 239) (ns := [(MoeGemmSecond.count k 31), (MoeGemmSecond.count k 30), (G % 2)]) (w := (MoeGemmSecond.count k (30 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemmSecond.count k) (b := 30)) ?_
  refine Go.alu (pc := 240) (ns := [(MoeGemmSecond.count k (28 + G % 2)), (MoeGemmSecond.count k (30 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemmSecond.count k (28 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemmSecond.count k) (b := 28) (i := 1)) ?_
  refine Go.alu (pc := 241) (ns := [(MoeGemmSecond.count k (24 + G % 4)), (MoeGemmSecond.count k (28 + G % 4)), (1 - G / 2 ^ 2 % 2)]) (w := (MoeGemmSecond.count k (24 + G % 8))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemmSecond.count k) (b := 24) (i := 2)) ?_
  refine Go.alu (pc := 242) (ns := [(MoeGemmSecond.count k (16 + G % 8)), (MoeGemmSecond.count k (24 + G % 8)), (1 - G / 2 ^ 3 % 2)]) (w := (MoeGemmSecond.count k (16 + G % 16))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemmSecond.count k) (b := 16) (i := 3)) ?_
  refine Go.alu (pc := 243) (ns := [G, 16]) (w := ((G / 2 ^ 4 % 2 * 2 ^ 4))) (h.text t) rfl rfl rfl rfl rfl (a_bit (k := 4) rfl (by decide)) ?_
  refine Go.alu (pc := 244) (ns := [((G / 2 ^ 4 % 2 * 2 ^ 4)), 0]) (w := (1 - G / 2 ^ 4 % 2)) (h.text t) rfl rfl rfl rfl rfl bit_eq ?_
  refine Go.alu (pc := 245) (ns := [(MoeGemmSecond.count k (0 + G % 16)), (MoeGemmSecond.count k (16 + G % 16)), (1 - G / 2 ^ 4 % 2)]) (w := (MoeGemmSecond.count k G)) (h.text t) rfl rfl rfl rfl rfl ((pick_bit (f := MoeGemmSecond.count k) (b := 0) (i := 4)).trans (congrArg (MoeGemmSecond.count k) (by omega))) ?_
  refine Go.alu (pc := 246) (ns := [(MoeGemmSecond.count k G), 127]) (w := ((MoeGemmSecond.count k G) + 127)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 247) (ns := [((MoeGemmSecond.count k G) + 127), 7]) (w := (mbs k G)) (h.text t) rfl rfl rfl rfl rfl ((a_shr_div (P := 128) (by decide)).trans (by unfold mbs; omega)) ?_
  refine Go.alu (pc := 248) (ns := [(mbs k G), (pre k G)]) (w := (pre k (G + 1))) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 249) (ns := [(pre k (G + 1)), 56]) (w := (56 * (pre k (G + 1)))) (h.text t) rfl rfl rfl rfl rfl ((a_mul ..).trans (by omega)) ?_
  refine Go.alu (pc := 250) (ns := [i, (56 * (pre k (G + 1)))]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_ltu ..).trans (ind_zero (by omega))) ?_
  refine Go.past (pc := 251) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 252) (ns := [G, 1]) (w := (G + 1)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.sel (b' := ((146, (G + 1)) :: (145, (pre k (G + 1))) :: (0, rk) :: (5, (k.arg 1)) :: (14, 0) :: (127, t.1) :: (131, 4398048608256) :: (135, 4398048870400) :: (139, 4398048083968) :: (143, 4398048346112) :: (147, 0) :: (148, P) :: (153, 1) :: (154, 32) :: (149, it) :: (151, i) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 253) (ns := [(G + 1), 32]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_eq ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 254) (ns := [(pre k (G + 1))]) (w := (pre k (G + 1))) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 255) (h.text t) rfl rfl rfl rfl ?_
  refine Go.jump (pc := 256) (h.text t) rfl rfl ?_
  refine Go.sel (b' := ((155, (pre k (G + 1))) :: (146, (G + 1)) :: (0, rk) :: (5, (k.arg 1)) :: (14, 0) :: (127, t.1) :: (131, 4398048608256) :: (135, 4398048870400) :: (139, 4398048083968) :: (143, 4398048346112) :: (147, 0) :: (148, P) :: (153, 1) :: (154, 32) :: (149, it) :: (151, i) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

theorem w0_end (h : Setup k d) {m : Nat} {i it I : Nat} (hi : i = t.1.val + 148 * it) (hI : (I + 1) % 4294967296 = it) (hb : i < 2 ^ 30) {P rk : Nat} (hh : 56 * pre k 32 ≤ i)
    (cont : Go k d t n 274 m 4 [(14, 0), (147, 0), (148, P)] F) :
    Go k d t (n + 53) 205 m 4 ((0, rk) :: (5, (k.arg 1)) :: (14, 0) :: (127, t.1) :: (131, 4398048608256) :: (135, 4398048870400) :: (139, 4398048083968) :: (143, 4398048346112) :: (147, 0) :: (148, P) :: (153, 1) :: (154, 32) :: (149, it) :: (151, i) :: (146, 31) :: (155, (pre k 31)) :: cnts k) (F) := by
  have hA := arg_lt h; have hc := t.1.isLt
  have hp : pre k (31 + 1) = pre k 31 + mbs k 31 := rfl; have hs := pre_small h (g := 31 + 1) (by omega); have hn := count_lt h (g := 31) (by omega); have hm := roomM h
  have h32 : pre k (31 + 1) = pre k 32 := rfl
  refine Go.alu (pc := 205) (ns := [31, 1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 206) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 207) (ns := [(MoeGemmSecond.count k 1), (MoeGemmSecond.count k 0), 1]) (w := (MoeGemmSecond.count k 1)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 208) (ns := [(MoeGemmSecond.count k 3), (MoeGemmSecond.count k 2), 1]) (w := (MoeGemmSecond.count k 3)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 209) (ns := [31, 2]) (w := 2) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 210) (ns := [2, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 211) (ns := [(MoeGemmSecond.count k 1), (MoeGemmSecond.count k 3), 0]) (w := (MoeGemmSecond.count k 3)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 212) (ns := [(MoeGemmSecond.count k 5), (MoeGemmSecond.count k 4), 1]) (w := (MoeGemmSecond.count k 5)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 213) (ns := [(MoeGemmSecond.count k 7), (MoeGemmSecond.count k 6), 1]) (w := (MoeGemmSecond.count k 7)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 214) (ns := [(MoeGemmSecond.count k 5), (MoeGemmSecond.count k 7), 0]) (w := (MoeGemmSecond.count k 7)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 215) (ns := [31, 4]) (w := 4) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 216) (ns := [4, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 217) (ns := [(MoeGemmSecond.count k 3), (MoeGemmSecond.count k 7), 0]) (w := (MoeGemmSecond.count k 7)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 218) (ns := [(MoeGemmSecond.count k 9), (MoeGemmSecond.count k 8), 1]) (w := (MoeGemmSecond.count k 9)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 219) (ns := [(MoeGemmSecond.count k 11), (MoeGemmSecond.count k 10), 1]) (w := (MoeGemmSecond.count k 11)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 220) (ns := [(MoeGemmSecond.count k 9), (MoeGemmSecond.count k 11), 0]) (w := (MoeGemmSecond.count k 11)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 221) (ns := [(MoeGemmSecond.count k 13), (MoeGemmSecond.count k 12), 1]) (w := (MoeGemmSecond.count k 13)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 222) (ns := [(MoeGemmSecond.count k 15), (MoeGemmSecond.count k 14), 1]) (w := (MoeGemmSecond.count k 15)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 223) (ns := [(MoeGemmSecond.count k 13), (MoeGemmSecond.count k 15), 0]) (w := (MoeGemmSecond.count k 15)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 224) (ns := [(MoeGemmSecond.count k 11), (MoeGemmSecond.count k 15), 0]) (w := (MoeGemmSecond.count k 15)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 225) (ns := [31, 8]) (w := 8) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 226) (ns := [8, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 227) (ns := [(MoeGemmSecond.count k 7), (MoeGemmSecond.count k 15), 0]) (w := (MoeGemmSecond.count k 15)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 228) (ns := [(MoeGemmSecond.count k 17), (MoeGemmSecond.count k 16), 1]) (w := (MoeGemmSecond.count k 17)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := ((179, (MoeGemmSecond.count k 17)) :: (178, (MoeGemmSecond.count k 15)) :: (177, 0) :: (167, 0) :: (161, 0) :: (157, 1) :: (0, rk) :: (5, (k.arg 1)) :: (14, 0) :: (127, t.1) :: (131, 4398048608256) :: (135, 4398048870400) :: (139, 4398048083968) :: (143, 4398048346112) :: (147, 0) :: (148, P) :: (153, 1) :: (154, 32) :: (149, it) :: (151, i) :: (146, 31) :: (155, (pre k 31)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 229) (ns := [(MoeGemmSecond.count k 19), (MoeGemmSecond.count k 18), 1]) (w := (MoeGemmSecond.count k 19)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 230) (ns := [(MoeGemmSecond.count k 17), (MoeGemmSecond.count k 19), 0]) (w := (MoeGemmSecond.count k 19)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 231) (ns := [(MoeGemmSecond.count k 21), (MoeGemmSecond.count k 20), 1]) (w := (MoeGemmSecond.count k 21)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 232) (ns := [(MoeGemmSecond.count k 23), (MoeGemmSecond.count k 22), 1]) (w := (MoeGemmSecond.count k 23)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 233) (ns := [(MoeGemmSecond.count k 21), (MoeGemmSecond.count k 23), 0]) (w := (MoeGemmSecond.count k 23)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 234) (ns := [(MoeGemmSecond.count k 19), (MoeGemmSecond.count k 23), 0]) (w := (MoeGemmSecond.count k 23)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 235) (ns := [(MoeGemmSecond.count k 25), (MoeGemmSecond.count k 24), 1]) (w := (MoeGemmSecond.count k 25)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 236) (ns := [(MoeGemmSecond.count k 27), (MoeGemmSecond.count k 26), 1]) (w := (MoeGemmSecond.count k 27)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 237) (ns := [(MoeGemmSecond.count k 25), (MoeGemmSecond.count k 27), 0]) (w := (MoeGemmSecond.count k 27)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 238) (ns := [(MoeGemmSecond.count k 29), (MoeGemmSecond.count k 28), 1]) (w := (MoeGemmSecond.count k 29)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 239) (ns := [(MoeGemmSecond.count k 31), (MoeGemmSecond.count k 30), 1]) (w := (MoeGemmSecond.count k 31)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 240) (ns := [(MoeGemmSecond.count k 29), (MoeGemmSecond.count k 31), 0]) (w := (MoeGemmSecond.count k 31)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 241) (ns := [(MoeGemmSecond.count k 27), (MoeGemmSecond.count k 31), 0]) (w := (MoeGemmSecond.count k 31)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 242) (ns := [(MoeGemmSecond.count k 23), (MoeGemmSecond.count k 31), 0]) (w := (MoeGemmSecond.count k 31)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 243) (ns := [31, 16]) (w := 16) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 244) (ns := [16, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 245) (ns := [(MoeGemmSecond.count k 15), (MoeGemmSecond.count k 31), 0]) (w := (MoeGemmSecond.count k 31)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 246) (ns := [(MoeGemmSecond.count k 31), 127]) (w := ((MoeGemmSecond.count k 31) + 127)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 247) (ns := [((MoeGemmSecond.count k 31) + 127), 7]) (w := (mbs k 31)) (h.text t) rfl rfl rfl rfl rfl ((a_shr_div (P := 128) (by decide)).trans (by unfold mbs; omega)) ?_
  refine Go.alu (pc := 248) (ns := [(mbs k 31), (pre k 31)]) (w := (pre k 32)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 249) (ns := [(pre k 32), 56]) (w := (56 * (pre k 32))) (h.text t) rfl rfl rfl rfl rfl ((a_mul ..).trans (by omega)) ?_
  refine Go.alu (pc := 250) (ns := [i, (56 * (pre k 32))]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_ltu ..).trans (ind_zero (by omega))) ?_
  refine Go.past (pc := 251) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 252) (ns := [31, 1]) (w := 32) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := ((146, 32) :: (145, (pre k 32)) :: (0, rk) :: (5, (k.arg 1)) :: (14, 0) :: (127, t.1) :: (131, 4398048608256) :: (135, 4398048870400) :: (139, 4398048083968) :: (143, 4398048346112) :: (147, 0) :: (148, P) :: (153, 1) :: (154, 32) :: (149, it) :: (151, i) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 253) (ns := [32, 32]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_eq ..).trans (ind_one (by omega))) ?_
  refine Go.alu (pc := 254) (ns := [(pre k 32)]) (w := (pre k 32)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 255) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 272) (ns := [1]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 273) (h.text t) rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(14, 0), (147, 0), (148, P)]) ⟨rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem w0_place (h : Setup k d) {m : Nat} {i G it μ ρ ω X Y : Nat} (hb : i < 2 ^ 30) (hG : Here k i G) (hT : TileAt k i G μ ρ ω X Y) {P rk : Nat}
    (cont : Go k d t n 358 m 4 ((297, 384) :: (296, (4 * G)) :: (295, (7168 * G + X)) :: (294, X) :: (293, Y) :: (292, (128 * (ρ % (16 * μ) / ω))) :: (154, G) :: (145, (pre k G)) :: (0, rk) :: (5, (k.arg 1)) :: (14, 0) :: (127, t.1) :: (131, 4398048608256) :: (135, 4398048870400) :: (139, 4398048083968) :: (143, 4398048346112) :: (147, 0) :: (148, P) :: (149, it) :: cnts k) F) :
    Go k d t (n + 23) 257 m 4 ((0, rk) :: (5, (k.arg 1)) :: (14, 0) :: (127, t.1) :: (131, 4398048608256) :: (135, 4398048870400) :: (139, 4398048083968) :: (143, 4398048346112) :: (147, 0) :: (148, P) :: (149, it) :: (151, i) :: (146, G) :: (155, (pre k G)) :: (198, (mbs k G)) :: cnts k) (F) := by
  have hG1 := hG.lt; have hG2 := hT.low; have hG3 := hT.yb; have hG4 := roomM h; have hG5 := hT.eY; have hG6 := h.host.room; have hG7 := hT.em; have hG8 := hT.er; have hG9 := hT.eX
  have hB1 := hT.pos; have hB2 := hT.rlt; have hB3 := hT.mle; have hB4 := hT.q; have hB5 := hT.row; have hB6 := hG.lo; have hB7 : k.arg 1 = M k := rfl; have hB9 : G * k.arg 1 = G * M k := rfl; have hB8 : 0 < 16 * μ := by omega
  have hC1 := hT.width; have hC2 := hT.wide; have hC3 : ρ % (16 * μ) / ω * ω + ρ % (16 * μ) % ω = ρ % (16 * μ) := by rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
  have hC4 := Nat.mod_lt (ρ % (16 * μ)) (show 0 < ω by omega)
  have hD : ρ / (16 * μ) * (16 * μ) + ρ % (16 * μ) = ρ := by rw [Nat.mul_comm]; exact Nat.div_add_mod ρ (16 * μ)
  have hE := Nat.mod_lt ρ hB8
  refine Go.alu (pc := 257) (ns := [(pre k G), 4294967240, i]) (w := ρ) (h.text t) rfl rfl rfl rfl rfl ((a_mad ..).trans (by omega)) ?_
  refine Go.alu (pc := 258) (ns := [(mbs k G), 4]) (w := ((16 * μ))) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 16) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 259) (ns := [ρ, ((16 * μ))]) (w := ((ρ / (16 * μ)))) (h.text t) rfl rfl rfl rfl (div_ok (by omega)) ((a_div_nat (by omega) (by omega)).trans rfl) ?_
  refine Go.alu (pc := 260) (ns := [((ρ / (16 * μ))), 4]) (w := (16 * (ρ / (16 * μ)))) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 16) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 261) (ns := [((ρ / (16 * μ))), ((16 * μ))]) (w := (((ρ / (16 * μ)) * (16 * μ)))) (h.text t) rfl rfl rfl rfl rfl ((a_mul ..).trans (Nat.mod_eq_of_lt (by omega))) ?_
  refine Go.alu (pc := 262) (ns := [ρ, (((ρ / (16 * μ)) * (16 * μ)))]) (w := ((ρ % (16 * μ)))) (h.text t) rfl rfl rfl rfl rfl ((a_sub_nat (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 263) (ns := [56, (16 * (ρ / (16 * μ)))]) (w := ((56 - 16 * (ρ / (16 * μ))))) (h.text t) rfl rfl rfl rfl rfl ((a_sub_nat (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 264) (ns := [((56 - 16 * (ρ / (16 * μ)))), 16]) (w := ω) (h.text t) rfl rfl rfl rfl rfl ((a_min (by omega) (by omega)).trans hC1.symm) ?_
  refine Go.alu (pc := 265) (ns := [((ρ % (16 * μ))), ω]) (w := ((ρ % (16 * μ) / ω))) (h.text t) rfl rfl rfl rfl (div_ok (by omega)) ((a_div_nat (by omega) (by omega)).trans rfl) ?_
  refine Go.alu (pc := 266) (ns := [((ρ % (16 * μ) / ω)), ω]) (w := ((ρ % (16 * μ) / ω * ω))) (h.text t) rfl rfl rfl rfl rfl ((a_mul ..).trans (Nat.mod_eq_of_lt (by omega))) ?_
  refine Go.alu (pc := 267) (ns := [((ρ % (16 * μ))), ((ρ % (16 * μ) / ω * ω))]) (w := ((ρ % (16 * μ) % ω))) (h.text t) rfl rfl rfl rfl rfl ((a_sub_nat (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 268) (ns := [(16 * (ρ / (16 * μ))), ((ρ % (16 * μ) % ω))]) (w := ((ρ / (16 * μ) * 16 + ρ % (16 * μ) % ω))) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 269) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 270) (ns := [(pre k G)]) (w := (pre k G)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 271) (ns := [G]) (w := G) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 272) (ns := [0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 273) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 352) (ns := [((ρ % (16 * μ) / ω)), 7]) (w := (128 * (ρ % (16 * μ) / ω))) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 128) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 353) (ns := [G, (k.arg 1), (128 * (ρ % (16 * μ) / ω))]) (w := Y) (h.text t) rfl rfl rfl rfl rfl ((a_mad ..).trans (by omega)) ?_
  refine Go.alu (pc := 354) (ns := [((ρ / (16 * μ) * 16 + ρ % (16 * μ) % ω)), 7]) (w := X) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 128) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 355) (ns := [G, 7168, X]) (w := (7168 * G + X)) (h.text t) rfl rfl rfl rfl rfl ((a_mad ..).trans (by omega)) ?_
  refine Go.alu (pc := 356) (ns := [G, 2]) (w := (4 * G)) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 4) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 357) (ns := [384]) (w := 384) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := ((297, 384) :: (296, (4 * G)) :: (295, (7168 * G + X)) :: (294, X) :: (293, Y) :: (292, (128 * (ρ % (16 * μ) / ω))) :: (154, G) :: (145, (pre k G)) :: (0, rk) :: (5, (k.arg 1)) :: (14, 0) :: (127, t.1) :: (131, 4398048608256) :: (135, 4398048870400) :: (139, 4398048083968) :: (143, 4398048346112) :: (147, 0) :: (148, P) :: (149, it) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

theorem w0_again (h : Setup k d) {m : Nat} {G it X Y s P rk a144 a148 a149 v : Nat} (hv : v ≠ 2432 ∧ v < 8192)
    (cont : Go k d t n 358 m 4 ((0, rk) :: (5, (k.arg 1)) :: (14, 0) :: (127, t.1) :: (131, 4398048608256) :: (135, 4398048870400) :: (139, 4398048083968) :: (143, 4398048346112) :: (147, s) :: (148, P) :: (145, (pre k G)) :: (149, it) :: (154, G) :: (292, a144) :: (293, Y) :: (294, X) :: (295, a148) :: (296, a149) :: (297, v) :: cnts k) F) :
    Go k d t (n + 3) 493 m 4 ((0, rk) :: (5, (k.arg 1)) :: (14, 0) :: (127, t.1) :: (131, 4398048608256) :: (135, 4398048870400) :: (139, 4398048083968) :: (143, 4398048346112) :: (147, s) :: (148, P) :: (145, (pre k G)) :: (149, it) :: (154, G) :: (292, a144) :: (293, Y) :: (294, X) :: (295, a148) :: (296, a149) :: (297, v) :: cnts k) (F) := by
  refine Go.alu (pc := 493) (ns := [v, 2432]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_eq ..).trans (ind_zero (by omega))) ?_
  refine Go.past (pc := 494) (h.text t) rfl rfl rfl rfl ?_
  refine Go.jump (pc := 495) (h.text t) rfl rfl ?_
  refine Go.sel (b' := ((0, rk) :: (5, (k.arg 1)) :: (14, 0) :: (127, t.1) :: (131, 4398048608256) :: (135, 4398048870400) :: (139, 4398048083968) :: (143, 4398048346112) :: (147, s) :: (148, P) :: (145, (pre k G)) :: (149, it) :: (154, G) :: (292, a144) :: (293, Y) :: (294, X) :: (295, a148) :: (296, a149) :: (297, v) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

theorem w0_leave (h : Setup k d) {m : Nat} {G it X Y s P rk a144 a148 a149 v : Nat} (hv : v = 2432)
    (cont : Go k d t n 197 m 4 ((144, it) :: (146, G) :: (0, rk) :: (5, (k.arg 1)) :: (14, 0) :: (127, t.1) :: (131, 4398048608256) :: (135, 4398048870400) :: (139, 4398048083968) :: (143, 4398048346112) :: (147, s) :: (148, P) :: (145, (pre k G)) :: cnts k) F) :
    Go k d t (n + 5) 493 m 4 ((0, rk) :: (5, (k.arg 1)) :: (14, 0) :: (127, t.1) :: (131, 4398048608256) :: (135, 4398048870400) :: (139, 4398048083968) :: (143, 4398048346112) :: (147, s) :: (148, P) :: (145, (pre k G)) :: (149, it) :: (154, G) :: (292, a144) :: (293, Y) :: (294, X) :: (295, a148) :: (296, a149) :: (297, v) :: cnts k) (F) := by
  refine Go.alu (pc := 493) (ns := [v, 2432]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_eq ..).trans (ind_one (by omega))) ?_
  refine Go.taken (pc := 494) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 496) (ns := [G]) (w := G) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 497) (ns := [it]) (w := it) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.jump (pc := 498) (h.text t) rfl rfl ?_
  refine Go.sel (b' := ((144, it) :: (146, G) :: (0, rk) :: (5, (k.arg 1)) :: (14, 0) :: (127, t.1) :: (131, 4398048608256) :: (135, 4398048870400) :: (139, 4398048083968) :: (143, 4398048346112) :: (147, s) :: (148, P) :: (145, (pre k G)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

theorem w0_drain (h : Setup k d) {I P : Nat} (hP : P = 2 * I % 2)
    (cont : Go k d t n 1730 6 4 [(14, 0)] F) :
    Go k d t (n + 78) 274 6 4 [(14, 0), (147, 0), (148, P)] (tail0 I ++ F) := by
  simp only [tail0, show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
  refine Go.alu (pc := 274) (ns := [P, 1]) (w := (1 - P)) (h.text t) rfl rfl rfl rfl rfl ((a_flip (by omega) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 275) (ns := [0, 3]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 276) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 277) (ns := [(adr t.1 0), 0]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 278) (ns := [(adr t.1 0), 213120]) (w := (adr t.1 213120)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 279) (ns := [10000000]) (w := 10000000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 280) (o := 213120) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.alu (pc := 281) (ns := [0, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 282) (ns := [0, 1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 283) (ns := [0, 1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 284) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 285) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 286) (ns := [(1 - P), 0]) (w := (1 - P)) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.alu (pc := 287) (ns := [1, 3]) (w := 8) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 288) (ns := [(adr t.1 0), 8]) (w := (adr t.1 8)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 289) (ns := [(adr t.1 8), 213120]) (w := (adr t.1 213128)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.wait (pc := 290) (o := 213128) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.alu (pc := 291) (ns := [1, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 292) (ns := [1, 1]) (w := 2) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 293) (ns := [0, 2, 0]) (w := 2) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 294) (ns := [2, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 295) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 296) (ns := [(1 - P), 0]) (w := (1 - P)) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.alu (pc := 297) (ns := [2, 3]) (w := 16) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(238, 16), (237, (1 - P)), (234, 2), (220, 10000000), (217, (adr t.1 0)), (14, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 298) (ns := [(adr t.1 0), 16]) (w := (adr t.1 16)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 299) (ns := [(adr t.1 16), 213120]) (w := (adr t.1 213136)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.wait (pc := 300) (o := 213136) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.alu (pc := 301) (ns := [2, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 302) (ns := [2, 1]) (w := 3) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 303) (ns := [0, 3, 0]) (w := 3) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 304) (ns := [3, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 305) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 306) (ns := [(1 - P), 0]) (w := (1 - P)) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.alu (pc := 307) (ns := [3, 3]) (w := 24) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 308) (ns := [(adr t.1 0), 24]) (w := (adr t.1 24)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 309) (ns := [(adr t.1 24), 213120]) (w := (adr t.1 213144)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.wait (pc := 310) (o := 213144) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.alu (pc := 311) (ns := [3, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 312) (ns := [3, 1]) (w := 4) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 313) (ns := [0, 4, 0]) (w := 4) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 314) (ns := [4, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 315) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 316) (ns := [(1 - P), 0]) (w := (1 - P)) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.alu (pc := 317) (ns := [4, 3]) (w := 32) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 318) (ns := [(adr t.1 0), 32]) (w := (adr t.1 32)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 319) (ns := [(adr t.1 32), 213120]) (w := (adr t.1 213152)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.wait (pc := 320) (o := 213152) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.alu (pc := 321) (ns := [4, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(262, 0), (257, (1 - P)), (254, 4), (220, 10000000), (217, (adr t.1 0)), (14, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 322) (ns := [4, 1]) (w := 5) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 323) (ns := [0, 5, 0]) (w := 5) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 324) (ns := [5, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 325) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 326) (ns := [(1 - P), 0]) (w := (1 - P)) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.alu (pc := 327) (ns := [5, 3]) (w := 40) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 328) (ns := [(adr t.1 0), 40]) (w := (adr t.1 40)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 329) (ns := [(adr t.1 40), 213120]) (w := (adr t.1 213160)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.wait (pc := 330) (o := 213160) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.alu (pc := 331) (ns := [5, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 332) (ns := [5, 1]) (w := 6) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 333) (ns := [0, 6, 0]) (w := 6) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 334) (ns := [6, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 335) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 336) (ns := [(1 - P), 0]) (w := (1 - P)) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.alu (pc := 337) (ns := [6, 3]) (w := 48) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 338) (ns := [(adr t.1 0), 48]) (w := (adr t.1 48)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 339) (ns := [(adr t.1 48), 213120]) (w := (adr t.1 213168)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.wait (pc := 340) (o := 213168) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.alu (pc := 341) (ns := [6, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 342) (ns := [6, 1]) (w := 7) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 343) (ns := [0, 7, 0]) (w := 7) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 344) (ns := [7, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 345) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(286, 0), (284, 7), (277, (1 - P)), (220, 10000000), (217, (adr t.1 0)), (14, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 346) (ns := [(1 - P), 0]) (w := (1 - P)) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.alu (pc := 347) (ns := [7, 3]) (w := 56) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 348) (ns := [(adr t.1 0), 56]) (w := (adr t.1 56)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 349) (ns := [(adr t.1 56), 213120]) (w := (adr t.1 213176)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.wait (pc := 350) (o := 213176) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.jump (pc := 351) (h.text t) rfl rfl ?_
  refine Go.sel (b' := [(14, 0)]) ⟨rfl, trivial⟩ ?_
  exact cont

end
end Lachesis.MoeGemmSecond
