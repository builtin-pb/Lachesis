import Kernels.MoeGemm.Walk

/-! # The warp that multiplies: its tiles

Written by `scripts/walk1.py`. -/

namespace Lachesis.MoeGemm
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {n : Nat} {F : List Entry}

theorem w1_head (h : Setup k d) {m : Nat} {i G it : Nat} (hi : i = t.1.val + 148 * it) (hb : i < 2 ^ 30) {P : Nat}
    (cont : Go k d t n 528 m 4 ((429, i) :: (14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (427, 0) :: (426, P) :: (425, it) :: (424, G) :: (422, (pre k G)) :: cnts k) F) :
    Go k d t (n + 1) 527 m 4 ((14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (427, 0) :: (426, P) :: (425, it) :: (424, G) :: (422, (pre k G)) :: cnts k) (F) := by
  have hA := arg_lt h; have hc := t.1.isLt
  refine Go.alu (pc := 527) (ns := [it, 148, t.1]) (w := i) (h.text t) rfl rfl rfl rfl rfl ((a_mad ..).trans (by omega)) ?_
  refine Go.sel (b' := ((429, i) :: (14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (427, 0) :: (426, P) :: (425, it) :: (424, G) :: (422, (pre k G)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

theorem w1_found (h : Setup k d) {m : Nat} {i G it : Nat} (hi : i = t.1.val + 148 * it) (hb : i < 2 ^ 30) {P : Nat} (hG : G < 32) (hh : i < 32 * pre k (G + 1))
    (cont : Go k d t n 600 m 4 ((14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (427, 0) :: (426, P) :: (425, it) :: (424, G) :: (422, (pre k G)) :: cnts k) F) :
    Go k d t (n + 47) 528 m 4 ((14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (427, 0) :: (426, P) :: (425, it) :: (429, i) :: (424, G) :: (422, (pre k G)) :: cnts k) (F) := by
  have hA := arg_lt h; have hc := t.1.isLt
  have hp : pre k (G + 1) = pre k G + mbs k G := rfl; have hs := pre_small h (g := G + 1) (by omega); have hn := count_lt h (g := G) (by omega); have hm := roomM h
  refine Go.alu (pc := 528) (ns := [G, 1]) (w := ((G / 2 ^ 0 % 2 * 2 ^ 0))) (h.text t) rfl rfl rfl rfl rfl (a_bit (k := 0) rfl (by decide)) ?_
  refine Go.alu (pc := 529) (ns := [((G / 2 ^ 0 % 2 * 2 ^ 0)), 0]) (w := (G % 2)) (h.text t) rfl rfl rfl rfl rfl bit_ne ?_
  refine Go.alu (pc := 530) (ns := [(MoeGemm.count k 1), (MoeGemm.count k 0), (G % 2)]) (w := (MoeGemm.count k (0 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 0)) ?_
  refine Go.alu (pc := 531) (ns := [(MoeGemm.count k 3), (MoeGemm.count k 2), (G % 2)]) (w := (MoeGemm.count k (2 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 2)) ?_
  refine Go.alu (pc := 532) (ns := [G, 2]) (w := ((G / 2 ^ 1 % 2 * 2 ^ 1))) (h.text t) rfl rfl rfl rfl rfl (a_bit (k := 1) rfl (by decide)) ?_
  refine Go.alu (pc := 533) (ns := [((G / 2 ^ 1 % 2 * 2 ^ 1)), 0]) (w := (1 - G / 2 ^ 1 % 2)) (h.text t) rfl rfl rfl rfl rfl bit_eq ?_
  refine Go.alu (pc := 534) (ns := [(MoeGemm.count k (0 + G % 2)), (MoeGemm.count k (2 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemm.count k (0 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 0) (i := 1)) ?_
  refine Go.alu (pc := 535) (ns := [(MoeGemm.count k 5), (MoeGemm.count k 4), (G % 2)]) (w := (MoeGemm.count k (4 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 4)) ?_
  refine Go.alu (pc := 536) (ns := [(MoeGemm.count k 7), (MoeGemm.count k 6), (G % 2)]) (w := (MoeGemm.count k (6 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 6)) ?_
  refine Go.alu (pc := 537) (ns := [(MoeGemm.count k (4 + G % 2)), (MoeGemm.count k (6 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemm.count k (4 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 4) (i := 1)) ?_
  refine Go.alu (pc := 538) (ns := [G, 4]) (w := ((G / 2 ^ 2 % 2 * 2 ^ 2))) (h.text t) rfl rfl rfl rfl rfl (a_bit (k := 2) rfl (by decide)) ?_
  refine Go.alu (pc := 539) (ns := [((G / 2 ^ 2 % 2 * 2 ^ 2)), 0]) (w := (1 - G / 2 ^ 2 % 2)) (h.text t) rfl rfl rfl rfl rfl bit_eq ?_
  refine Go.alu (pc := 540) (ns := [(MoeGemm.count k (0 + G % 4)), (MoeGemm.count k (4 + G % 4)), (1 - G / 2 ^ 2 % 2)]) (w := (MoeGemm.count k (0 + G % 8))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 0) (i := 2)) ?_
  refine Go.alu (pc := 541) (ns := [(MoeGemm.count k 9), (MoeGemm.count k 8), (G % 2)]) (w := (MoeGemm.count k (8 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 8)) ?_
  refine Go.alu (pc := 542) (ns := [(MoeGemm.count k 11), (MoeGemm.count k 10), (G % 2)]) (w := (MoeGemm.count k (10 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 10)) ?_
  refine Go.alu (pc := 543) (ns := [(MoeGemm.count k (8 + G % 2)), (MoeGemm.count k (10 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemm.count k (8 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 8) (i := 1)) ?_
  refine Go.alu (pc := 544) (ns := [(MoeGemm.count k 13), (MoeGemm.count k 12), (G % 2)]) (w := (MoeGemm.count k (12 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 12)) ?_
  refine Go.alu (pc := 545) (ns := [(MoeGemm.count k 15), (MoeGemm.count k 14), (G % 2)]) (w := (MoeGemm.count k (14 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 14)) ?_
  refine Go.alu (pc := 546) (ns := [(MoeGemm.count k (12 + G % 2)), (MoeGemm.count k (14 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemm.count k (12 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 12) (i := 1)) ?_
  refine Go.alu (pc := 547) (ns := [(MoeGemm.count k (8 + G % 4)), (MoeGemm.count k (12 + G % 4)), (1 - G / 2 ^ 2 % 2)]) (w := (MoeGemm.count k (8 + G % 8))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 8) (i := 2)) ?_
  refine Go.alu (pc := 548) (ns := [G, 8]) (w := ((G / 2 ^ 3 % 2 * 2 ^ 3))) (h.text t) rfl rfl rfl rfl rfl (a_bit (k := 3) rfl (by decide)) ?_
  refine Go.alu (pc := 549) (ns := [((G / 2 ^ 3 % 2 * 2 ^ 3)), 0]) (w := (1 - G / 2 ^ 3 % 2)) (h.text t) rfl rfl rfl rfl rfl bit_eq ?_
  refine Go.alu (pc := 550) (ns := [(MoeGemm.count k (0 + G % 8)), (MoeGemm.count k (8 + G % 8)), (1 - G / 2 ^ 3 % 2)]) (w := (MoeGemm.count k (0 + G % 16))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 0) (i := 3)) ?_
  refine Go.alu (pc := 551) (ns := [(MoeGemm.count k 17), (MoeGemm.count k 16), (G % 2)]) (w := (MoeGemm.count k (16 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 16)) ?_
  refine Go.sel (b' := ((453, (MoeGemm.count k (16 + G % 2))) :: (452, (MoeGemm.count k (0 + G % 16))) :: (451, (1 - G / 2 ^ 3 % 2)) :: (441, (1 - G / 2 ^ 2 % 2)) :: (435, (1 - G / 2 ^ 1 % 2)) :: (431, (G % 2)) :: (14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (427, 0) :: (426, P) :: (425, it) :: (429, i) :: (424, G) :: (422, (pre k G)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 552) (ns := [(MoeGemm.count k 19), (MoeGemm.count k 18), (G % 2)]) (w := (MoeGemm.count k (18 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 18)) ?_
  refine Go.alu (pc := 553) (ns := [(MoeGemm.count k (16 + G % 2)), (MoeGemm.count k (18 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemm.count k (16 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 16) (i := 1)) ?_
  refine Go.alu (pc := 554) (ns := [(MoeGemm.count k 21), (MoeGemm.count k 20), (G % 2)]) (w := (MoeGemm.count k (20 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 20)) ?_
  refine Go.alu (pc := 555) (ns := [(MoeGemm.count k 23), (MoeGemm.count k 22), (G % 2)]) (w := (MoeGemm.count k (22 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 22)) ?_
  refine Go.alu (pc := 556) (ns := [(MoeGemm.count k (20 + G % 2)), (MoeGemm.count k (22 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemm.count k (20 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 20) (i := 1)) ?_
  refine Go.alu (pc := 557) (ns := [(MoeGemm.count k (16 + G % 4)), (MoeGemm.count k (20 + G % 4)), (1 - G / 2 ^ 2 % 2)]) (w := (MoeGemm.count k (16 + G % 8))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 16) (i := 2)) ?_
  refine Go.alu (pc := 558) (ns := [(MoeGemm.count k 25), (MoeGemm.count k 24), (G % 2)]) (w := (MoeGemm.count k (24 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 24)) ?_
  refine Go.alu (pc := 559) (ns := [(MoeGemm.count k 27), (MoeGemm.count k 26), (G % 2)]) (w := (MoeGemm.count k (26 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 26)) ?_
  refine Go.alu (pc := 560) (ns := [(MoeGemm.count k (24 + G % 2)), (MoeGemm.count k (26 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemm.count k (24 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 24) (i := 1)) ?_
  refine Go.alu (pc := 561) (ns := [(MoeGemm.count k 29), (MoeGemm.count k 28), (G % 2)]) (w := (MoeGemm.count k (28 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 28)) ?_
  refine Go.alu (pc := 562) (ns := [(MoeGemm.count k 31), (MoeGemm.count k 30), (G % 2)]) (w := (MoeGemm.count k (30 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 30)) ?_
  refine Go.alu (pc := 563) (ns := [(MoeGemm.count k (28 + G % 2)), (MoeGemm.count k (30 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemm.count k (28 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 28) (i := 1)) ?_
  refine Go.alu (pc := 564) (ns := [(MoeGemm.count k (24 + G % 4)), (MoeGemm.count k (28 + G % 4)), (1 - G / 2 ^ 2 % 2)]) (w := (MoeGemm.count k (24 + G % 8))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 24) (i := 2)) ?_
  refine Go.alu (pc := 565) (ns := [(MoeGemm.count k (16 + G % 8)), (MoeGemm.count k (24 + G % 8)), (1 - G / 2 ^ 3 % 2)]) (w := (MoeGemm.count k (16 + G % 16))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 16) (i := 3)) ?_
  refine Go.alu (pc := 566) (ns := [G, 16]) (w := ((G / 2 ^ 4 % 2 * 2 ^ 4))) (h.text t) rfl rfl rfl rfl rfl (a_bit (k := 4) rfl (by decide)) ?_
  refine Go.alu (pc := 567) (ns := [((G / 2 ^ 4 % 2 * 2 ^ 4)), 0]) (w := (1 - G / 2 ^ 4 % 2)) (h.text t) rfl rfl rfl rfl rfl bit_eq ?_
  refine Go.alu (pc := 568) (ns := [(MoeGemm.count k (0 + G % 16)), (MoeGemm.count k (16 + G % 16)), (1 - G / 2 ^ 4 % 2)]) (w := (MoeGemm.count k G)) (h.text t) rfl rfl rfl rfl rfl ((pick_bit (f := MoeGemm.count k) (b := 0) (i := 4)).trans (congrArg (MoeGemm.count k) (by omega))) ?_
  refine Go.alu (pc := 569) (ns := [(MoeGemm.count k G), 127]) (w := ((MoeGemm.count k G) + 127)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 570) (ns := [((MoeGemm.count k G) + 127), 7]) (w := (mbs k G)) (h.text t) rfl rfl rfl rfl rfl ((a_shr_div (P := 128) (by decide)).trans (by unfold mbs; omega)) ?_
  refine Go.alu (pc := 571) (ns := [(mbs k G), (pre k G)]) (w := (pre k (G + 1))) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 572) (ns := [(pre k (G + 1)), 5]) (w := (32 * (pre k (G + 1)))) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 32) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 573) (ns := [i, (32 * (pre k (G + 1)))]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_ltu ..).trans (ind_one (by omega))) ?_
  refine Go.taken (pc := 574) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := ((14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (427, 0) :: (426, P) :: (425, it) :: (424, G) :: (422, (pre k G)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

theorem w1_next (h : Setup k d) {m : Nat} {i G it : Nat} (hi : i = t.1.val + 148 * it) (hb : i < 2 ^ 30) {P : Nat} (hG : G + 1 < 32) (hh : 32 * pre k (G + 1) ≤ i)
    (cont : Go k d t n 528 m 4 ((422, (pre k (G + 1))) :: (424, (G + 1)) :: (14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (427, 0) :: (426, P) :: (425, it) :: (429, i) :: cnts k) F) :
    Go k d t (n + 52) 528 m 4 ((14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (427, 0) :: (426, P) :: (425, it) :: (429, i) :: (424, G) :: (422, (pre k G)) :: cnts k) (F) := by
  have hA := arg_lt h; have hc := t.1.isLt
  have hp : pre k (G + 1) = pre k G + mbs k G := rfl; have hs := pre_small h (g := G + 1) (by omega); have hn := count_lt h (g := G) (by omega); have hm := roomM h
  refine Go.alu (pc := 528) (ns := [G, 1]) (w := ((G / 2 ^ 0 % 2 * 2 ^ 0))) (h.text t) rfl rfl rfl rfl rfl (a_bit (k := 0) rfl (by decide)) ?_
  refine Go.alu (pc := 529) (ns := [((G / 2 ^ 0 % 2 * 2 ^ 0)), 0]) (w := (G % 2)) (h.text t) rfl rfl rfl rfl rfl bit_ne ?_
  refine Go.alu (pc := 530) (ns := [(MoeGemm.count k 1), (MoeGemm.count k 0), (G % 2)]) (w := (MoeGemm.count k (0 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 0)) ?_
  refine Go.alu (pc := 531) (ns := [(MoeGemm.count k 3), (MoeGemm.count k 2), (G % 2)]) (w := (MoeGemm.count k (2 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 2)) ?_
  refine Go.alu (pc := 532) (ns := [G, 2]) (w := ((G / 2 ^ 1 % 2 * 2 ^ 1))) (h.text t) rfl rfl rfl rfl rfl (a_bit (k := 1) rfl (by decide)) ?_
  refine Go.alu (pc := 533) (ns := [((G / 2 ^ 1 % 2 * 2 ^ 1)), 0]) (w := (1 - G / 2 ^ 1 % 2)) (h.text t) rfl rfl rfl rfl rfl bit_eq ?_
  refine Go.alu (pc := 534) (ns := [(MoeGemm.count k (0 + G % 2)), (MoeGemm.count k (2 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemm.count k (0 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 0) (i := 1)) ?_
  refine Go.alu (pc := 535) (ns := [(MoeGemm.count k 5), (MoeGemm.count k 4), (G % 2)]) (w := (MoeGemm.count k (4 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 4)) ?_
  refine Go.alu (pc := 536) (ns := [(MoeGemm.count k 7), (MoeGemm.count k 6), (G % 2)]) (w := (MoeGemm.count k (6 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 6)) ?_
  refine Go.alu (pc := 537) (ns := [(MoeGemm.count k (4 + G % 2)), (MoeGemm.count k (6 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemm.count k (4 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 4) (i := 1)) ?_
  refine Go.alu (pc := 538) (ns := [G, 4]) (w := ((G / 2 ^ 2 % 2 * 2 ^ 2))) (h.text t) rfl rfl rfl rfl rfl (a_bit (k := 2) rfl (by decide)) ?_
  refine Go.alu (pc := 539) (ns := [((G / 2 ^ 2 % 2 * 2 ^ 2)), 0]) (w := (1 - G / 2 ^ 2 % 2)) (h.text t) rfl rfl rfl rfl rfl bit_eq ?_
  refine Go.alu (pc := 540) (ns := [(MoeGemm.count k (0 + G % 4)), (MoeGemm.count k (4 + G % 4)), (1 - G / 2 ^ 2 % 2)]) (w := (MoeGemm.count k (0 + G % 8))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 0) (i := 2)) ?_
  refine Go.alu (pc := 541) (ns := [(MoeGemm.count k 9), (MoeGemm.count k 8), (G % 2)]) (w := (MoeGemm.count k (8 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 8)) ?_
  refine Go.alu (pc := 542) (ns := [(MoeGemm.count k 11), (MoeGemm.count k 10), (G % 2)]) (w := (MoeGemm.count k (10 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 10)) ?_
  refine Go.alu (pc := 543) (ns := [(MoeGemm.count k (8 + G % 2)), (MoeGemm.count k (10 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemm.count k (8 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 8) (i := 1)) ?_
  refine Go.alu (pc := 544) (ns := [(MoeGemm.count k 13), (MoeGemm.count k 12), (G % 2)]) (w := (MoeGemm.count k (12 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 12)) ?_
  refine Go.alu (pc := 545) (ns := [(MoeGemm.count k 15), (MoeGemm.count k 14), (G % 2)]) (w := (MoeGemm.count k (14 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 14)) ?_
  refine Go.alu (pc := 546) (ns := [(MoeGemm.count k (12 + G % 2)), (MoeGemm.count k (14 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemm.count k (12 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 12) (i := 1)) ?_
  refine Go.alu (pc := 547) (ns := [(MoeGemm.count k (8 + G % 4)), (MoeGemm.count k (12 + G % 4)), (1 - G / 2 ^ 2 % 2)]) (w := (MoeGemm.count k (8 + G % 8))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 8) (i := 2)) ?_
  refine Go.alu (pc := 548) (ns := [G, 8]) (w := ((G / 2 ^ 3 % 2 * 2 ^ 3))) (h.text t) rfl rfl rfl rfl rfl (a_bit (k := 3) rfl (by decide)) ?_
  refine Go.alu (pc := 549) (ns := [((G / 2 ^ 3 % 2 * 2 ^ 3)), 0]) (w := (1 - G / 2 ^ 3 % 2)) (h.text t) rfl rfl rfl rfl rfl bit_eq ?_
  refine Go.alu (pc := 550) (ns := [(MoeGemm.count k (0 + G % 8)), (MoeGemm.count k (8 + G % 8)), (1 - G / 2 ^ 3 % 2)]) (w := (MoeGemm.count k (0 + G % 16))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 0) (i := 3)) ?_
  refine Go.alu (pc := 551) (ns := [(MoeGemm.count k 17), (MoeGemm.count k 16), (G % 2)]) (w := (MoeGemm.count k (16 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 16)) ?_
  refine Go.sel (b' := ((453, (MoeGemm.count k (16 + G % 2))) :: (452, (MoeGemm.count k (0 + G % 16))) :: (451, (1 - G / 2 ^ 3 % 2)) :: (441, (1 - G / 2 ^ 2 % 2)) :: (435, (1 - G / 2 ^ 1 % 2)) :: (431, (G % 2)) :: (14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (427, 0) :: (426, P) :: (425, it) :: (429, i) :: (424, G) :: (422, (pre k G)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 552) (ns := [(MoeGemm.count k 19), (MoeGemm.count k 18), (G % 2)]) (w := (MoeGemm.count k (18 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 18)) ?_
  refine Go.alu (pc := 553) (ns := [(MoeGemm.count k (16 + G % 2)), (MoeGemm.count k (18 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemm.count k (16 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 16) (i := 1)) ?_
  refine Go.alu (pc := 554) (ns := [(MoeGemm.count k 21), (MoeGemm.count k 20), (G % 2)]) (w := (MoeGemm.count k (20 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 20)) ?_
  refine Go.alu (pc := 555) (ns := [(MoeGemm.count k 23), (MoeGemm.count k 22), (G % 2)]) (w := (MoeGemm.count k (22 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 22)) ?_
  refine Go.alu (pc := 556) (ns := [(MoeGemm.count k (20 + G % 2)), (MoeGemm.count k (22 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemm.count k (20 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 20) (i := 1)) ?_
  refine Go.alu (pc := 557) (ns := [(MoeGemm.count k (16 + G % 4)), (MoeGemm.count k (20 + G % 4)), (1 - G / 2 ^ 2 % 2)]) (w := (MoeGemm.count k (16 + G % 8))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 16) (i := 2)) ?_
  refine Go.alu (pc := 558) (ns := [(MoeGemm.count k 25), (MoeGemm.count k 24), (G % 2)]) (w := (MoeGemm.count k (24 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 24)) ?_
  refine Go.alu (pc := 559) (ns := [(MoeGemm.count k 27), (MoeGemm.count k 26), (G % 2)]) (w := (MoeGemm.count k (26 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 26)) ?_
  refine Go.alu (pc := 560) (ns := [(MoeGemm.count k (24 + G % 2)), (MoeGemm.count k (26 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemm.count k (24 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 24) (i := 1)) ?_
  refine Go.alu (pc := 561) (ns := [(MoeGemm.count k 29), (MoeGemm.count k 28), (G % 2)]) (w := (MoeGemm.count k (28 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 28)) ?_
  refine Go.alu (pc := 562) (ns := [(MoeGemm.count k 31), (MoeGemm.count k 30), (G % 2)]) (w := (MoeGemm.count k (30 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemm.count k) (b := 30)) ?_
  refine Go.alu (pc := 563) (ns := [(MoeGemm.count k (28 + G % 2)), (MoeGemm.count k (30 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemm.count k (28 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 28) (i := 1)) ?_
  refine Go.alu (pc := 564) (ns := [(MoeGemm.count k (24 + G % 4)), (MoeGemm.count k (28 + G % 4)), (1 - G / 2 ^ 2 % 2)]) (w := (MoeGemm.count k (24 + G % 8))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 24) (i := 2)) ?_
  refine Go.alu (pc := 565) (ns := [(MoeGemm.count k (16 + G % 8)), (MoeGemm.count k (24 + G % 8)), (1 - G / 2 ^ 3 % 2)]) (w := (MoeGemm.count k (16 + G % 16))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemm.count k) (b := 16) (i := 3)) ?_
  refine Go.alu (pc := 566) (ns := [G, 16]) (w := ((G / 2 ^ 4 % 2 * 2 ^ 4))) (h.text t) rfl rfl rfl rfl rfl (a_bit (k := 4) rfl (by decide)) ?_
  refine Go.alu (pc := 567) (ns := [((G / 2 ^ 4 % 2 * 2 ^ 4)), 0]) (w := (1 - G / 2 ^ 4 % 2)) (h.text t) rfl rfl rfl rfl rfl bit_eq ?_
  refine Go.alu (pc := 568) (ns := [(MoeGemm.count k (0 + G % 16)), (MoeGemm.count k (16 + G % 16)), (1 - G / 2 ^ 4 % 2)]) (w := (MoeGemm.count k G)) (h.text t) rfl rfl rfl rfl rfl ((pick_bit (f := MoeGemm.count k) (b := 0) (i := 4)).trans (congrArg (MoeGemm.count k) (by omega))) ?_
  refine Go.alu (pc := 569) (ns := [(MoeGemm.count k G), 127]) (w := ((MoeGemm.count k G) + 127)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 570) (ns := [((MoeGemm.count k G) + 127), 7]) (w := (mbs k G)) (h.text t) rfl rfl rfl rfl rfl ((a_shr_div (P := 128) (by decide)).trans (by unfold mbs; omega)) ?_
  refine Go.alu (pc := 571) (ns := [(mbs k G), (pre k G)]) (w := (pre k (G + 1))) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 572) (ns := [(pre k (G + 1)), 5]) (w := (32 * (pre k (G + 1)))) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 32) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 573) (ns := [i, (32 * (pre k (G + 1)))]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_ltu ..).trans (ind_zero (by omega))) ?_
  refine Go.past (pc := 574) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 575) (ns := [G, 1]) (w := (G + 1)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.sel (b' := ((424, (G + 1)) :: (473, (pre k (G + 1))) :: (14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (427, 0) :: (426, P) :: (425, it) :: (429, i) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 576) (ns := [(G + 1), 32]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_eq ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 577) (ns := [(pre k (G + 1))]) (w := (pre k (G + 1))) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 578) (h.text t) rfl rfl rfl rfl ?_
  refine Go.jump (pc := 579) (h.text t) rfl rfl ?_
  refine Go.sel (b' := ((422, (pre k (G + 1))) :: (424, (G + 1)) :: (14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (427, 0) :: (426, P) :: (425, it) :: (429, i) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

theorem w1_end (h : Setup k d) {m : Nat} {i it : Nat} (hi : i = t.1.val + 148 * it) (hb : i < 2 ^ 30) {P : Nat} (hh : 32 * pre k 32 ≤ i)
    (cont : Go k d t n 580 m 4 [(14, 1), (425, it)] F) :
    Go k d t (n + 51) 528 m 4 ((14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (427, 0) :: (426, P) :: (425, it) :: (429, i) :: (424, 31) :: (422, (pre k 31)) :: cnts k) (F) := by
  have hA := arg_lt h; have hc := t.1.isLt
  have hp : pre k (31 + 1) = pre k 31 + mbs k 31 := rfl; have hs := pre_small h (g := 31 + 1) (by omega); have hn := count_lt h (g := 31) (by omega); have hm := roomM h
  have h32 : pre k (31 + 1) = pre k 32 := rfl
  refine Go.alu (pc := 528) (ns := [31, 1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 529) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 530) (ns := [(MoeGemm.count k 1), (MoeGemm.count k 0), 1]) (w := (MoeGemm.count k 1)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 531) (ns := [(MoeGemm.count k 3), (MoeGemm.count k 2), 1]) (w := (MoeGemm.count k 3)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 532) (ns := [31, 2]) (w := 2) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 533) (ns := [2, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 534) (ns := [(MoeGemm.count k 1), (MoeGemm.count k 3), 0]) (w := (MoeGemm.count k 3)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 535) (ns := [(MoeGemm.count k 5), (MoeGemm.count k 4), 1]) (w := (MoeGemm.count k 5)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 536) (ns := [(MoeGemm.count k 7), (MoeGemm.count k 6), 1]) (w := (MoeGemm.count k 7)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 537) (ns := [(MoeGemm.count k 5), (MoeGemm.count k 7), 0]) (w := (MoeGemm.count k 7)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 538) (ns := [31, 4]) (w := 4) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 539) (ns := [4, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 540) (ns := [(MoeGemm.count k 3), (MoeGemm.count k 7), 0]) (w := (MoeGemm.count k 7)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 541) (ns := [(MoeGemm.count k 9), (MoeGemm.count k 8), 1]) (w := (MoeGemm.count k 9)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 542) (ns := [(MoeGemm.count k 11), (MoeGemm.count k 10), 1]) (w := (MoeGemm.count k 11)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 543) (ns := [(MoeGemm.count k 9), (MoeGemm.count k 11), 0]) (w := (MoeGemm.count k 11)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 544) (ns := [(MoeGemm.count k 13), (MoeGemm.count k 12), 1]) (w := (MoeGemm.count k 13)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 545) (ns := [(MoeGemm.count k 15), (MoeGemm.count k 14), 1]) (w := (MoeGemm.count k 15)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 546) (ns := [(MoeGemm.count k 13), (MoeGemm.count k 15), 0]) (w := (MoeGemm.count k 15)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 547) (ns := [(MoeGemm.count k 11), (MoeGemm.count k 15), 0]) (w := (MoeGemm.count k 15)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 548) (ns := [31, 8]) (w := 8) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 549) (ns := [8, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 550) (ns := [(MoeGemm.count k 7), (MoeGemm.count k 15), 0]) (w := (MoeGemm.count k 15)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 551) (ns := [(MoeGemm.count k 17), (MoeGemm.count k 16), 1]) (w := (MoeGemm.count k 17)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := ((453, (MoeGemm.count k 17)) :: (452, (MoeGemm.count k 15)) :: (451, 0) :: (441, 0) :: (435, 0) :: (431, 1) :: (14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (427, 0) :: (426, P) :: (425, it) :: (429, i) :: (424, 31) :: (422, (pre k 31)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 552) (ns := [(MoeGemm.count k 19), (MoeGemm.count k 18), 1]) (w := (MoeGemm.count k 19)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 553) (ns := [(MoeGemm.count k 17), (MoeGemm.count k 19), 0]) (w := (MoeGemm.count k 19)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 554) (ns := [(MoeGemm.count k 21), (MoeGemm.count k 20), 1]) (w := (MoeGemm.count k 21)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 555) (ns := [(MoeGemm.count k 23), (MoeGemm.count k 22), 1]) (w := (MoeGemm.count k 23)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 556) (ns := [(MoeGemm.count k 21), (MoeGemm.count k 23), 0]) (w := (MoeGemm.count k 23)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 557) (ns := [(MoeGemm.count k 19), (MoeGemm.count k 23), 0]) (w := (MoeGemm.count k 23)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 558) (ns := [(MoeGemm.count k 25), (MoeGemm.count k 24), 1]) (w := (MoeGemm.count k 25)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 559) (ns := [(MoeGemm.count k 27), (MoeGemm.count k 26), 1]) (w := (MoeGemm.count k 27)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 560) (ns := [(MoeGemm.count k 25), (MoeGemm.count k 27), 0]) (w := (MoeGemm.count k 27)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 561) (ns := [(MoeGemm.count k 29), (MoeGemm.count k 28), 1]) (w := (MoeGemm.count k 29)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 562) (ns := [(MoeGemm.count k 31), (MoeGemm.count k 30), 1]) (w := (MoeGemm.count k 31)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 563) (ns := [(MoeGemm.count k 29), (MoeGemm.count k 31), 0]) (w := (MoeGemm.count k 31)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 564) (ns := [(MoeGemm.count k 27), (MoeGemm.count k 31), 0]) (w := (MoeGemm.count k 31)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 565) (ns := [(MoeGemm.count k 23), (MoeGemm.count k 31), 0]) (w := (MoeGemm.count k 31)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 566) (ns := [31, 16]) (w := 16) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 567) (ns := [16, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 568) (ns := [(MoeGemm.count k 15), (MoeGemm.count k 31), 0]) (w := (MoeGemm.count k 31)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 569) (ns := [(MoeGemm.count k 31), 127]) (w := ((MoeGemm.count k 31) + 127)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 570) (ns := [((MoeGemm.count k 31) + 127), 7]) (w := (mbs k 31)) (h.text t) rfl rfl rfl rfl rfl ((a_shr_div (P := 128) (by decide)).trans (by unfold mbs; omega)) ?_
  refine Go.alu (pc := 571) (ns := [(mbs k 31), (pre k 31)]) (w := (pre k 32)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 572) (ns := [(pre k 32), 5]) (w := (32 * (pre k 32))) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 32) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 573) (ns := [i, (32 * (pre k 32))]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_ltu ..).trans (ind_zero (by omega))) ?_
  refine Go.past (pc := 574) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 575) (ns := [31, 1]) (w := 32) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := ((424, 32) :: (473, (pre k 32)) :: (14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (427, 0) :: (426, P) :: (425, it) :: (429, i) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 576) (ns := [32, 32]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_eq ..).trans (ind_one (by omega))) ?_
  refine Go.alu (pc := 577) (ns := [(pre k 32)]) (w := (pre k 32)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 578) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(14, 1), (425, it)]) ⟨rfl, rfl, trivial⟩ ?_
  exact cont

theorem w1_open (h : Setup k d) {m q : Nat} {G it P : Nat} (hb : it < 2 ^ 24)
    (cont : Go k d t n 615 m 4 ((509, 0) :: (508, (adr t.1 (8 * (it % 2) + 213184))) :: (507, (128 * (it % 2))) :: (14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (422, (pre k G)) :: (424, G) :: (425, it) :: (427, 0) :: (426, P) :: cnts k) F) :
    Go k d t (n + 15) 600 m 4 ((14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (422, (pre k G)) :: (424, G) :: (425, it) :: (427, 0) :: (426, P) :: cnts k) (⟨1, q, m, .wait (temptyAt (it % 2)) (odd (it / 2)) .relaxed .cluster⟩ :: ⟨1, q + 2, m, .fence .tcAfter⟩ :: F) := by
  refine Go.alu (pc := 600) (ns := [it, 1]) (w := (it / 2)) (h.text t) rfl rfl rfl rfl rfl ((a_shr_div (P := 2) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 601) (ns := [(it / 2)]) (w := (4294967295 - it / 2)) (h.text t) rfl rfl rfl rfl rfl ((a_not ..).trans (by omega)) ?_
  refine Go.alu (pc := 602) (ns := [(4294967295 - it / 2), 1]) (w := (1 - it / 2 % 2)) (h.text t) rfl rfl rfl rfl rfl ((a_low (k := 1) rfl (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 603) (ns := [it, 3]) (w := (8 * it)) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 604) (ns := [(8 * it), 8]) (w := (8 * (it % 2))) (h.text t) rfl rfl rfl rfl rfl ((a_bit (k := 3) rfl (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 605) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 606) (ns := [(adr t.1 0), (8 * (it % 2))]) (w := (adr t.1 (8 * (it % 2)))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 607) (ns := [(adr t.1 (8 * (it % 2))), 213200]) (w := (adr t.1 (8 * (it % 2) + 213200))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 608) (ns := [10000000]) (w := 10000000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 609) (o := (8 * (it % 2) + 213200)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.fence (pc := 610) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 611) (ns := [it, 7]) (w := (128 * it)) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 128) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 612) (ns := [(128 * it), 128]) (w := (128 * (it % 2))) (h.text t) rfl rfl rfl rfl rfl ((a_bit (k := 7) rfl (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 613) (ns := [(adr t.1 (8 * (it % 2))), 213184]) (w := (adr t.1 (8 * (it % 2) + 213184))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 614) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := ((509, 0) :: (508, (adr t.1 (8 * (it % 2) + 213184))) :: (507, (128 * (it % 2))) :: (14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (422, (pre k G)) :: (424, G) :: (425, it) :: (427, 0) :: (426, P) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

theorem w1_again3 (h : Setup k d) {m : Nat} {G it P v : Nat} (hP : P < 2) (hv : v < 52)
    (cont : Go k d t n 615 m 4 ((426, P) :: (427, 4) :: (509, (v + 4)) :: (14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (422, (pre k G)) :: (424, G) :: (425, it) :: (507, (128 * (it % 2))) :: (508, (adr t.1 (8 * (it % 2) + 213184))) :: cnts k) F) :
    Go k d t (n + 10) 921 m 4 ((14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (422, (pre k G)) :: (424, G) :: (425, it) :: (507, (128 * (it % 2))) :: (508, (adr t.1 (8 * (it % 2) + 213184))) :: (694, 3) :: (697, P) :: (509, v) :: cnts k) (F) := by
  refine Go.alu (pc := 921) (ns := [v, 4]) (w := (v + 4)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 922) (ns := [3, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 923) (ns := [3, 1]) (w := 4) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 924) (ns := [0, 4, 0]) (w := 4) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 925) (ns := [4, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 926) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 927) (ns := [P, 0]) (w := P) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.alu (pc := 928) (ns := [(v + 4), 56]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_eq ..).trans (ind_zero (by omega))) ?_
  refine Go.past (pc := 929) (h.text t) rfl rfl rfl rfl ?_
  refine Go.jump (pc := 930) (h.text t) rfl rfl ?_
  refine Go.sel (b' := ((426, P) :: (427, 4) :: (509, (v + 4)) :: (14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (422, (pre k G)) :: (424, G) :: (425, it) :: (507, (128 * (it % 2))) :: (508, (adr t.1 (8 * (it % 2) + 213184))) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

theorem w1_again7 (h : Setup k d) {m : Nat} {G it P v : Nat} (hP : P < 2) (hv : v < 52)
    (cont : Go k d t n 615 m 4 ((426, (1 - P)) :: (427, 0) :: (509, (v + 4)) :: (14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (422, (pre k G)) :: (424, G) :: (425, it) :: (507, (128 * (it % 2))) :: (508, (adr t.1 (8 * (it % 2) + 213184))) :: cnts k) F) :
    Go k d t (n + 10) 921 m 4 ((14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (422, (pre k G)) :: (424, G) :: (425, it) :: (507, (128 * (it % 2))) :: (508, (adr t.1 (8 * (it % 2) + 213184))) :: (694, 7) :: (697, P) :: (509, v) :: cnts k) (F) := by
  refine Go.alu (pc := 921) (ns := [v, 4]) (w := (v + 4)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 922) (ns := [7, 7]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 923) (ns := [7, 1]) (w := 8) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 924) (ns := [0, 8, 1]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 925) (ns := [0, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 926) (ns := [1, 0, 1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 927) (ns := [P, 1]) (w := (1 - P)) (h.text t) rfl rfl rfl rfl rfl ((a_flip (by omega) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 928) (ns := [(v + 4), 56]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_eq ..).trans (ind_zero (by omega))) ?_
  refine Go.past (pc := 929) (h.text t) rfl rfl rfl rfl ?_
  refine Go.jump (pc := 930) (h.text t) rfl rfl ?_
  refine Go.sel (b' := ((426, (1 - P)) :: (427, 0) :: (509, (v + 4)) :: (14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (422, (pre k G)) :: (424, G) :: (425, it) :: (507, (128 * (it % 2))) :: (508, (adr t.1 (8 * (it % 2) + 213184))) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

theorem w1_leave (h : Setup k d) {m : Nat} {G it P v : Nat} (hP : P < 2) (hv : v = 52) (hb : it < 2 ^ 24) (hG : G < 32)
    (cont : Go k d t n 527 m 4 ((425, (it + 1)) :: (426, (1 - P)) :: (427, 0) :: (14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (422, (pre k G)) :: (424, G) :: cnts k) F) :
    Go k d t (n + 12) 921 m 4 ((14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (422, (pre k G)) :: (424, G) :: (425, it) :: (507, (128 * (it % 2))) :: (508, (adr t.1 (8 * (it % 2) + 213184))) :: (694, 7) :: (697, P) :: (509, v) :: cnts k) (F) := by
  refine Go.alu (pc := 921) (ns := [v, 4]) (w := (v + 4)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 922) (ns := [7, 7]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 923) (ns := [7, 1]) (w := 8) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 924) (ns := [0, 8, 1]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 925) (ns := [0, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 926) (ns := [1, 0, 1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 927) (ns := [P, 1]) (w := (1 - P)) (h.text t) rfl rfl rfl rfl rfl ((a_flip (by omega) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 928) (ns := [(v + 4), 56]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_eq ..).trans (ind_one (by omega))) ?_
  refine Go.taken (pc := 929) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 524) (ns := [it, 1]) (w := (it + 1)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 525) (ns := [G, 32]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_eq ..).trans (ind_zero (by omega))) ?_
  refine Go.past (pc := 526) (h.text t) rfl rfl rfl rfl ?_
  refine Go.sel (b' := ((425, (it + 1)) :: (426, (1 - P)) :: (427, 0) :: (14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (422, (pre k G)) :: (424, G) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

theorem w1_enter (h : Setup k d) (hr : t.1.val % 2 = 0) {m : Nat}
    (cont : Go k d t n 527 m 4 ((427, 0) :: (426, 0) :: (425, 0) :: (424, 0) :: (423, t.1) :: (422, 0) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (14, 1) :: cnts k) F) :
    Go k d t (n + 23) 501 m 4 ((5, (k.arg 1)) :: (11, 0) :: (14, 1) :: (16, (ln t)) :: (17, 4294967293) :: (3, t.1) :: (10, 2621440) :: cnts k) (F) := by
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.alu (pc := 501) (ns := [0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 502) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 503) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 504) (ns := [(adr t.1 0), 8192]) (w := (adr t.1 8192)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 505) (ns := [(adr t.1 8192), 4]) (w := 576) (h.text t) rfl rfl rfl rfl rfl (sShr hr (by omega) (by omega)) ?_
  refine Go.alu (pc := 506) (ns := [576, 16320]) (w := 576) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 507) (ns := [(adr t.1 0), 73728]) (w := (adr t.1 73728)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 508) (ns := [(adr t.1 73728), 4]) (w := 4672) (h.text t) rfl rfl rfl rfl rfl (sShr hr (by omega) (by omega)) ?_
  refine Go.alu (pc := 509) (ns := [4672, 16320]) (w := 4672) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 510) (ns := [(ln t), 8]) (w := (if ln t < 8 then 1 else 0)) (h.text t) rfl rfl rfl rfl rfl (ltIf (by omega) (by decide)) ?_
  refine Go.alu (pc := 511) (ns := [(ln t), 9]) (w := (512 * (ln t))) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 512) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 512) (ns := [(512 * (ln t)), 576]) (w := (512 * (ln t) + 576)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 513) (ns := [(512 * (ln t) + 576), 0, (if ln t < 8 then 1 else 0)]) (w := ((if ln t < 8 then 576 + 512 * ln t else 0))) (h.text t) rfl rfl rfl rfl rfl (selIf (Nat.add_comm _ _)) ?_
  refine Go.alu (pc := 514) (ns := [(ln t), 10]) (w := (1024 * (ln t))) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 1024) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 515) (ns := [(1024 * (ln t)), 4672]) (w := (1024 * (ln t) + 4672)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 516) (ns := [(1024 * (ln t) + 4672), 0, (if ln t < 8 then 1 else 0)]) (w := ((if ln t < 8 then 4672 + 1024 * ln t else 0))) (h.text t) rfl rfl rfl rfl rfl (selIf (Nat.add_comm _ _)) ?_
  refine Go.alu (pc := 517) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 518) (ns := [t.1]) (w := t.1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 519) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 520) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 521) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 522) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.jump (pc := 523) (h.text t) rfl rfl ?_
  refine Go.sel (b' := ((427, 0) :: (426, 0) :: (425, 0) :: (424, 0) :: (423, t.1) :: (422, 0) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (14, 1) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

theorem w1_drain (h : Setup k d) {it : Nat} (hb : it < 2 ^ 24)
    (cont : Go k d t n 1733 (6 + 449 * it) 4 [(14, 1)] F) :
    Go k d t (n + 20) 580 (6 + 449 * it) 4 [(14, 1), (425, it)] (tail1 it ++ F) := by
  simp only [tail1, List.cons_append, List.nil_append]
  refine Go.alu (pc := 580) (ns := [it, 1]) (w := (it / 2)) (h.text t) rfl rfl rfl rfl rfl ((a_shr_div (P := 2) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 581) (ns := [(it / 2)]) (w := (4294967295 - it / 2)) (h.text t) rfl rfl rfl rfl rfl ((a_not ..).trans (by omega)) ?_
  refine Go.alu (pc := 582) (ns := [(4294967295 - it / 2), 1]) (w := (1 - it / 2 % 2)) (h.text t) rfl rfl rfl rfl rfl ((a_low (k := 1) rfl (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 583) (ns := [it, 3]) (w := (8 * it)) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 584) (ns := [(8 * it), 8]) (w := (8 * (it % 2))) (h.text t) rfl rfl rfl rfl rfl ((a_bit (k := 3) rfl (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 585) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 586) (ns := [(adr t.1 0), (8 * (it % 2))]) (w := (adr t.1 (8 * (it % 2)))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 587) (ns := [(adr t.1 (8 * (it % 2))), 213200]) (w := (adr t.1 (8 * (it % 2) + 213200))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 588) (ns := [10000000]) (w := 10000000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 589) (o := (8 * (it % 2) + 213200)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.alu (pc := 590) (ns := [it, 1]) (w := (it + 1)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 591) (ns := [(it + 1), 1]) (w := ((it + 1) / 2)) (h.text t) rfl rfl rfl rfl rfl ((a_shr_div (P := 2) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 592) (ns := [((it + 1) / 2)]) (w := (4294967295 - (it + 1) / 2)) (h.text t) rfl rfl rfl rfl rfl ((a_not ..).trans (by omega)) ?_
  refine Go.alu (pc := 593) (ns := [(4294967295 - (it + 1) / 2), 1]) (w := (1 - (it + 1) / 2 % 2)) (h.text t) rfl rfl rfl rfl rfl ((a_low (k := 1) rfl (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 594) (ns := [(it + 1), 3]) (w := (8 * it + 8)) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 595) (ns := [(8 * it + 8), 8]) (w := (8 * ((it + 1) % 2))) (h.text t) rfl rfl rfl rfl rfl ((a_bit (k := 3) rfl (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 596) (ns := [(adr t.1 0), (8 * ((it + 1) % 2))]) (w := (adr t.1 (8 * ((it + 1) % 2)))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 597) (ns := [(adr t.1 (8 * ((it + 1) % 2))), 213200]) (w := (adr t.1 (8 * ((it + 1) % 2) + 213200))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.wait (pc := 598) (o := (8 * ((it + 1) % 2) + 213200)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.jump (pc := 599) (h.text t) rfl rfl ?_
  refine Go.sel (b' := [(14, 1)]) ⟨rfl, trivial⟩ ?_
  exact cont

end
end Lachesis.MoeGemm
