import Kernels.MoeGemmSecond.Walk

/-! # The warp that multiplies: its tiles

Written by `scripts/walk1.py`. -/

namespace Lachesis.MoeGemmSecond
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {n : Nat} {F : List Entry}

theorem w1_head (h : Setup k d) {m : Nat} {i G it : Nat} (hi : i = t.1.val + 148 * it) (hb : i < 2 ^ 30) {P : Nat}
    (cont : Go k d t n 526 m 4 ((427, i) :: (14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (425, 0) :: (424, P) :: (423, it) :: (422, G) :: (420, (pre k G)) :: cnts k) F) :
    Go k d t (n + 1) 525 m 4 ((14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (425, 0) :: (424, P) :: (423, it) :: (422, G) :: (420, (pre k G)) :: cnts k) (F) := by
  have hA := arg_lt h; have hc := t.1.isLt
  refine Go.alu (pc := 525) (ns := [it, 148, t.1]) (w := i) (h.text t) rfl rfl rfl rfl rfl ((a_mad ..).trans (by omega)) ?_
  refine Go.sel (b' := ((427, i) :: (14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (425, 0) :: (424, P) :: (423, it) :: (422, G) :: (420, (pre k G)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

theorem w1_found (h : Setup k d) {m : Nat} {i G it : Nat} (hi : i = t.1.val + 148 * it) (hb : i < 2 ^ 30) {P : Nat} (hG : G < 32) (hh : i < 56 * pre k (G + 1))
    (cont : Go k d t n 598 m 4 ((14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (425, 0) :: (424, P) :: (423, it) :: (422, G) :: (420, (pre k G)) :: cnts k) F) :
    Go k d t (n + 47) 526 m 4 ((14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (425, 0) :: (424, P) :: (423, it) :: (427, i) :: (422, G) :: (420, (pre k G)) :: cnts k) (F) := by
  have hA := arg_lt h; have hc := t.1.isLt
  have hp : pre k (G + 1) = pre k G + mbs k G := rfl; have hs := pre_small h (g := G + 1) (by omega); have hn := count_lt h (g := G) (by omega); have hm := roomM h
  refine Go.alu (pc := 526) (ns := [G, 1]) (w := ((G / 2 ^ 0 % 2 * 2 ^ 0))) (h.text t) rfl rfl rfl rfl rfl (a_bit (k := 0) rfl (by decide)) ?_
  refine Go.alu (pc := 527) (ns := [((G / 2 ^ 0 % 2 * 2 ^ 0)), 0]) (w := (G % 2)) (h.text t) rfl rfl rfl rfl rfl bit_ne ?_
  refine Go.alu (pc := 528) (ns := [(MoeGemmSecond.count k 1), (MoeGemmSecond.count k 0), (G % 2)]) (w := (MoeGemmSecond.count k (0 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemmSecond.count k) (b := 0)) ?_
  refine Go.alu (pc := 529) (ns := [(MoeGemmSecond.count k 3), (MoeGemmSecond.count k 2), (G % 2)]) (w := (MoeGemmSecond.count k (2 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemmSecond.count k) (b := 2)) ?_
  refine Go.alu (pc := 530) (ns := [G, 2]) (w := ((G / 2 ^ 1 % 2 * 2 ^ 1))) (h.text t) rfl rfl rfl rfl rfl (a_bit (k := 1) rfl (by decide)) ?_
  refine Go.alu (pc := 531) (ns := [((G / 2 ^ 1 % 2 * 2 ^ 1)), 0]) (w := (1 - G / 2 ^ 1 % 2)) (h.text t) rfl rfl rfl rfl rfl bit_eq ?_
  refine Go.alu (pc := 532) (ns := [(MoeGemmSecond.count k (0 + G % 2)), (MoeGemmSecond.count k (2 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemmSecond.count k (0 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemmSecond.count k) (b := 0) (i := 1)) ?_
  refine Go.alu (pc := 533) (ns := [(MoeGemmSecond.count k 5), (MoeGemmSecond.count k 4), (G % 2)]) (w := (MoeGemmSecond.count k (4 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemmSecond.count k) (b := 4)) ?_
  refine Go.alu (pc := 534) (ns := [(MoeGemmSecond.count k 7), (MoeGemmSecond.count k 6), (G % 2)]) (w := (MoeGemmSecond.count k (6 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemmSecond.count k) (b := 6)) ?_
  refine Go.alu (pc := 535) (ns := [(MoeGemmSecond.count k (4 + G % 2)), (MoeGemmSecond.count k (6 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemmSecond.count k (4 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemmSecond.count k) (b := 4) (i := 1)) ?_
  refine Go.alu (pc := 536) (ns := [G, 4]) (w := ((G / 2 ^ 2 % 2 * 2 ^ 2))) (h.text t) rfl rfl rfl rfl rfl (a_bit (k := 2) rfl (by decide)) ?_
  refine Go.alu (pc := 537) (ns := [((G / 2 ^ 2 % 2 * 2 ^ 2)), 0]) (w := (1 - G / 2 ^ 2 % 2)) (h.text t) rfl rfl rfl rfl rfl bit_eq ?_
  refine Go.alu (pc := 538) (ns := [(MoeGemmSecond.count k (0 + G % 4)), (MoeGemmSecond.count k (4 + G % 4)), (1 - G / 2 ^ 2 % 2)]) (w := (MoeGemmSecond.count k (0 + G % 8))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemmSecond.count k) (b := 0) (i := 2)) ?_
  refine Go.alu (pc := 539) (ns := [(MoeGemmSecond.count k 9), (MoeGemmSecond.count k 8), (G % 2)]) (w := (MoeGemmSecond.count k (8 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemmSecond.count k) (b := 8)) ?_
  refine Go.alu (pc := 540) (ns := [(MoeGemmSecond.count k 11), (MoeGemmSecond.count k 10), (G % 2)]) (w := (MoeGemmSecond.count k (10 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemmSecond.count k) (b := 10)) ?_
  refine Go.alu (pc := 541) (ns := [(MoeGemmSecond.count k (8 + G % 2)), (MoeGemmSecond.count k (10 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemmSecond.count k (8 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemmSecond.count k) (b := 8) (i := 1)) ?_
  refine Go.alu (pc := 542) (ns := [(MoeGemmSecond.count k 13), (MoeGemmSecond.count k 12), (G % 2)]) (w := (MoeGemmSecond.count k (12 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemmSecond.count k) (b := 12)) ?_
  refine Go.alu (pc := 543) (ns := [(MoeGemmSecond.count k 15), (MoeGemmSecond.count k 14), (G % 2)]) (w := (MoeGemmSecond.count k (14 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemmSecond.count k) (b := 14)) ?_
  refine Go.alu (pc := 544) (ns := [(MoeGemmSecond.count k (12 + G % 2)), (MoeGemmSecond.count k (14 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemmSecond.count k (12 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemmSecond.count k) (b := 12) (i := 1)) ?_
  refine Go.alu (pc := 545) (ns := [(MoeGemmSecond.count k (8 + G % 4)), (MoeGemmSecond.count k (12 + G % 4)), (1 - G / 2 ^ 2 % 2)]) (w := (MoeGemmSecond.count k (8 + G % 8))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemmSecond.count k) (b := 8) (i := 2)) ?_
  refine Go.alu (pc := 546) (ns := [G, 8]) (w := ((G / 2 ^ 3 % 2 * 2 ^ 3))) (h.text t) rfl rfl rfl rfl rfl (a_bit (k := 3) rfl (by decide)) ?_
  refine Go.alu (pc := 547) (ns := [((G / 2 ^ 3 % 2 * 2 ^ 3)), 0]) (w := (1 - G / 2 ^ 3 % 2)) (h.text t) rfl rfl rfl rfl rfl bit_eq ?_
  refine Go.alu (pc := 548) (ns := [(MoeGemmSecond.count k (0 + G % 8)), (MoeGemmSecond.count k (8 + G % 8)), (1 - G / 2 ^ 3 % 2)]) (w := (MoeGemmSecond.count k (0 + G % 16))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemmSecond.count k) (b := 0) (i := 3)) ?_
  refine Go.alu (pc := 549) (ns := [(MoeGemmSecond.count k 17), (MoeGemmSecond.count k 16), (G % 2)]) (w := (MoeGemmSecond.count k (16 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemmSecond.count k) (b := 16)) ?_
  refine Go.sel (b' := ((451, (MoeGemmSecond.count k (16 + G % 2))) :: (450, (MoeGemmSecond.count k (0 + G % 16))) :: (449, (1 - G / 2 ^ 3 % 2)) :: (439, (1 - G / 2 ^ 2 % 2)) :: (433, (1 - G / 2 ^ 1 % 2)) :: (429, (G % 2)) :: (14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (425, 0) :: (424, P) :: (423, it) :: (427, i) :: (422, G) :: (420, (pre k G)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 550) (ns := [(MoeGemmSecond.count k 19), (MoeGemmSecond.count k 18), (G % 2)]) (w := (MoeGemmSecond.count k (18 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemmSecond.count k) (b := 18)) ?_
  refine Go.alu (pc := 551) (ns := [(MoeGemmSecond.count k (16 + G % 2)), (MoeGemmSecond.count k (18 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemmSecond.count k (16 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemmSecond.count k) (b := 16) (i := 1)) ?_
  refine Go.alu (pc := 552) (ns := [(MoeGemmSecond.count k 21), (MoeGemmSecond.count k 20), (G % 2)]) (w := (MoeGemmSecond.count k (20 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemmSecond.count k) (b := 20)) ?_
  refine Go.alu (pc := 553) (ns := [(MoeGemmSecond.count k 23), (MoeGemmSecond.count k 22), (G % 2)]) (w := (MoeGemmSecond.count k (22 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemmSecond.count k) (b := 22)) ?_
  refine Go.alu (pc := 554) (ns := [(MoeGemmSecond.count k (20 + G % 2)), (MoeGemmSecond.count k (22 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemmSecond.count k (20 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemmSecond.count k) (b := 20) (i := 1)) ?_
  refine Go.alu (pc := 555) (ns := [(MoeGemmSecond.count k (16 + G % 4)), (MoeGemmSecond.count k (20 + G % 4)), (1 - G / 2 ^ 2 % 2)]) (w := (MoeGemmSecond.count k (16 + G % 8))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemmSecond.count k) (b := 16) (i := 2)) ?_
  refine Go.alu (pc := 556) (ns := [(MoeGemmSecond.count k 25), (MoeGemmSecond.count k 24), (G % 2)]) (w := (MoeGemmSecond.count k (24 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemmSecond.count k) (b := 24)) ?_
  refine Go.alu (pc := 557) (ns := [(MoeGemmSecond.count k 27), (MoeGemmSecond.count k 26), (G % 2)]) (w := (MoeGemmSecond.count k (26 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemmSecond.count k) (b := 26)) ?_
  refine Go.alu (pc := 558) (ns := [(MoeGemmSecond.count k (24 + G % 2)), (MoeGemmSecond.count k (26 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemmSecond.count k (24 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemmSecond.count k) (b := 24) (i := 1)) ?_
  refine Go.alu (pc := 559) (ns := [(MoeGemmSecond.count k 29), (MoeGemmSecond.count k 28), (G % 2)]) (w := (MoeGemmSecond.count k (28 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemmSecond.count k) (b := 28)) ?_
  refine Go.alu (pc := 560) (ns := [(MoeGemmSecond.count k 31), (MoeGemmSecond.count k 30), (G % 2)]) (w := (MoeGemmSecond.count k (30 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemmSecond.count k) (b := 30)) ?_
  refine Go.alu (pc := 561) (ns := [(MoeGemmSecond.count k (28 + G % 2)), (MoeGemmSecond.count k (30 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemmSecond.count k (28 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemmSecond.count k) (b := 28) (i := 1)) ?_
  refine Go.alu (pc := 562) (ns := [(MoeGemmSecond.count k (24 + G % 4)), (MoeGemmSecond.count k (28 + G % 4)), (1 - G / 2 ^ 2 % 2)]) (w := (MoeGemmSecond.count k (24 + G % 8))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemmSecond.count k) (b := 24) (i := 2)) ?_
  refine Go.alu (pc := 563) (ns := [(MoeGemmSecond.count k (16 + G % 8)), (MoeGemmSecond.count k (24 + G % 8)), (1 - G / 2 ^ 3 % 2)]) (w := (MoeGemmSecond.count k (16 + G % 16))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemmSecond.count k) (b := 16) (i := 3)) ?_
  refine Go.alu (pc := 564) (ns := [G, 16]) (w := ((G / 2 ^ 4 % 2 * 2 ^ 4))) (h.text t) rfl rfl rfl rfl rfl (a_bit (k := 4) rfl (by decide)) ?_
  refine Go.alu (pc := 565) (ns := [((G / 2 ^ 4 % 2 * 2 ^ 4)), 0]) (w := (1 - G / 2 ^ 4 % 2)) (h.text t) rfl rfl rfl rfl rfl bit_eq ?_
  refine Go.alu (pc := 566) (ns := [(MoeGemmSecond.count k (0 + G % 16)), (MoeGemmSecond.count k (16 + G % 16)), (1 - G / 2 ^ 4 % 2)]) (w := (MoeGemmSecond.count k G)) (h.text t) rfl rfl rfl rfl rfl ((pick_bit (f := MoeGemmSecond.count k) (b := 0) (i := 4)).trans (congrArg (MoeGemmSecond.count k) (by omega))) ?_
  refine Go.alu (pc := 567) (ns := [(MoeGemmSecond.count k G), 127]) (w := ((MoeGemmSecond.count k G) + 127)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 568) (ns := [((MoeGemmSecond.count k G) + 127), 7]) (w := (mbs k G)) (h.text t) rfl rfl rfl rfl rfl ((a_shr_div (P := 128) (by decide)).trans (by unfold mbs; omega)) ?_
  refine Go.alu (pc := 569) (ns := [(mbs k G), (pre k G)]) (w := (pre k (G + 1))) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 570) (ns := [(pre k (G + 1)), 56]) (w := (56 * (pre k (G + 1)))) (h.text t) rfl rfl rfl rfl rfl ((a_mul ..).trans (by omega)) ?_
  refine Go.alu (pc := 571) (ns := [i, (56 * (pre k (G + 1)))]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_ltu ..).trans (ind_one (by omega))) ?_
  refine Go.taken (pc := 572) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := ((14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (425, 0) :: (424, P) :: (423, it) :: (422, G) :: (420, (pre k G)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

theorem w1_next (h : Setup k d) {m : Nat} {i G it : Nat} (hi : i = t.1.val + 148 * it) (hb : i < 2 ^ 30) {P : Nat} (hG : G + 1 < 32) (hh : 56 * pre k (G + 1) ≤ i)
    (cont : Go k d t n 526 m 4 ((420, (pre k (G + 1))) :: (422, (G + 1)) :: (14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (425, 0) :: (424, P) :: (423, it) :: (427, i) :: cnts k) F) :
    Go k d t (n + 52) 526 m 4 ((14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (425, 0) :: (424, P) :: (423, it) :: (427, i) :: (422, G) :: (420, (pre k G)) :: cnts k) (F) := by
  have hA := arg_lt h; have hc := t.1.isLt
  have hp : pre k (G + 1) = pre k G + mbs k G := rfl; have hs := pre_small h (g := G + 1) (by omega); have hn := count_lt h (g := G) (by omega); have hm := roomM h
  refine Go.alu (pc := 526) (ns := [G, 1]) (w := ((G / 2 ^ 0 % 2 * 2 ^ 0))) (h.text t) rfl rfl rfl rfl rfl (a_bit (k := 0) rfl (by decide)) ?_
  refine Go.alu (pc := 527) (ns := [((G / 2 ^ 0 % 2 * 2 ^ 0)), 0]) (w := (G % 2)) (h.text t) rfl rfl rfl rfl rfl bit_ne ?_
  refine Go.alu (pc := 528) (ns := [(MoeGemmSecond.count k 1), (MoeGemmSecond.count k 0), (G % 2)]) (w := (MoeGemmSecond.count k (0 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemmSecond.count k) (b := 0)) ?_
  refine Go.alu (pc := 529) (ns := [(MoeGemmSecond.count k 3), (MoeGemmSecond.count k 2), (G % 2)]) (w := (MoeGemmSecond.count k (2 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemmSecond.count k) (b := 2)) ?_
  refine Go.alu (pc := 530) (ns := [G, 2]) (w := ((G / 2 ^ 1 % 2 * 2 ^ 1))) (h.text t) rfl rfl rfl rfl rfl (a_bit (k := 1) rfl (by decide)) ?_
  refine Go.alu (pc := 531) (ns := [((G / 2 ^ 1 % 2 * 2 ^ 1)), 0]) (w := (1 - G / 2 ^ 1 % 2)) (h.text t) rfl rfl rfl rfl rfl bit_eq ?_
  refine Go.alu (pc := 532) (ns := [(MoeGemmSecond.count k (0 + G % 2)), (MoeGemmSecond.count k (2 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemmSecond.count k (0 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemmSecond.count k) (b := 0) (i := 1)) ?_
  refine Go.alu (pc := 533) (ns := [(MoeGemmSecond.count k 5), (MoeGemmSecond.count k 4), (G % 2)]) (w := (MoeGemmSecond.count k (4 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemmSecond.count k) (b := 4)) ?_
  refine Go.alu (pc := 534) (ns := [(MoeGemmSecond.count k 7), (MoeGemmSecond.count k 6), (G % 2)]) (w := (MoeGemmSecond.count k (6 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemmSecond.count k) (b := 6)) ?_
  refine Go.alu (pc := 535) (ns := [(MoeGemmSecond.count k (4 + G % 2)), (MoeGemmSecond.count k (6 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemmSecond.count k (4 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemmSecond.count k) (b := 4) (i := 1)) ?_
  refine Go.alu (pc := 536) (ns := [G, 4]) (w := ((G / 2 ^ 2 % 2 * 2 ^ 2))) (h.text t) rfl rfl rfl rfl rfl (a_bit (k := 2) rfl (by decide)) ?_
  refine Go.alu (pc := 537) (ns := [((G / 2 ^ 2 % 2 * 2 ^ 2)), 0]) (w := (1 - G / 2 ^ 2 % 2)) (h.text t) rfl rfl rfl rfl rfl bit_eq ?_
  refine Go.alu (pc := 538) (ns := [(MoeGemmSecond.count k (0 + G % 4)), (MoeGemmSecond.count k (4 + G % 4)), (1 - G / 2 ^ 2 % 2)]) (w := (MoeGemmSecond.count k (0 + G % 8))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemmSecond.count k) (b := 0) (i := 2)) ?_
  refine Go.alu (pc := 539) (ns := [(MoeGemmSecond.count k 9), (MoeGemmSecond.count k 8), (G % 2)]) (w := (MoeGemmSecond.count k (8 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemmSecond.count k) (b := 8)) ?_
  refine Go.alu (pc := 540) (ns := [(MoeGemmSecond.count k 11), (MoeGemmSecond.count k 10), (G % 2)]) (w := (MoeGemmSecond.count k (10 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemmSecond.count k) (b := 10)) ?_
  refine Go.alu (pc := 541) (ns := [(MoeGemmSecond.count k (8 + G % 2)), (MoeGemmSecond.count k (10 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemmSecond.count k (8 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemmSecond.count k) (b := 8) (i := 1)) ?_
  refine Go.alu (pc := 542) (ns := [(MoeGemmSecond.count k 13), (MoeGemmSecond.count k 12), (G % 2)]) (w := (MoeGemmSecond.count k (12 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemmSecond.count k) (b := 12)) ?_
  refine Go.alu (pc := 543) (ns := [(MoeGemmSecond.count k 15), (MoeGemmSecond.count k 14), (G % 2)]) (w := (MoeGemmSecond.count k (14 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemmSecond.count k) (b := 14)) ?_
  refine Go.alu (pc := 544) (ns := [(MoeGemmSecond.count k (12 + G % 2)), (MoeGemmSecond.count k (14 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemmSecond.count k (12 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemmSecond.count k) (b := 12) (i := 1)) ?_
  refine Go.alu (pc := 545) (ns := [(MoeGemmSecond.count k (8 + G % 4)), (MoeGemmSecond.count k (12 + G % 4)), (1 - G / 2 ^ 2 % 2)]) (w := (MoeGemmSecond.count k (8 + G % 8))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemmSecond.count k) (b := 8) (i := 2)) ?_
  refine Go.alu (pc := 546) (ns := [G, 8]) (w := ((G / 2 ^ 3 % 2 * 2 ^ 3))) (h.text t) rfl rfl rfl rfl rfl (a_bit (k := 3) rfl (by decide)) ?_
  refine Go.alu (pc := 547) (ns := [((G / 2 ^ 3 % 2 * 2 ^ 3)), 0]) (w := (1 - G / 2 ^ 3 % 2)) (h.text t) rfl rfl rfl rfl rfl bit_eq ?_
  refine Go.alu (pc := 548) (ns := [(MoeGemmSecond.count k (0 + G % 8)), (MoeGemmSecond.count k (8 + G % 8)), (1 - G / 2 ^ 3 % 2)]) (w := (MoeGemmSecond.count k (0 + G % 16))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemmSecond.count k) (b := 0) (i := 3)) ?_
  refine Go.alu (pc := 549) (ns := [(MoeGemmSecond.count k 17), (MoeGemmSecond.count k 16), (G % 2)]) (w := (MoeGemmSecond.count k (16 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemmSecond.count k) (b := 16)) ?_
  refine Go.sel (b' := ((451, (MoeGemmSecond.count k (16 + G % 2))) :: (450, (MoeGemmSecond.count k (0 + G % 16))) :: (449, (1 - G / 2 ^ 3 % 2)) :: (439, (1 - G / 2 ^ 2 % 2)) :: (433, (1 - G / 2 ^ 1 % 2)) :: (429, (G % 2)) :: (14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (425, 0) :: (424, P) :: (423, it) :: (427, i) :: (422, G) :: (420, (pre k G)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 550) (ns := [(MoeGemmSecond.count k 19), (MoeGemmSecond.count k 18), (G % 2)]) (w := (MoeGemmSecond.count k (18 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemmSecond.count k) (b := 18)) ?_
  refine Go.alu (pc := 551) (ns := [(MoeGemmSecond.count k (16 + G % 2)), (MoeGemmSecond.count k (18 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemmSecond.count k (16 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemmSecond.count k) (b := 16) (i := 1)) ?_
  refine Go.alu (pc := 552) (ns := [(MoeGemmSecond.count k 21), (MoeGemmSecond.count k 20), (G % 2)]) (w := (MoeGemmSecond.count k (20 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemmSecond.count k) (b := 20)) ?_
  refine Go.alu (pc := 553) (ns := [(MoeGemmSecond.count k 23), (MoeGemmSecond.count k 22), (G % 2)]) (w := (MoeGemmSecond.count k (22 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemmSecond.count k) (b := 22)) ?_
  refine Go.alu (pc := 554) (ns := [(MoeGemmSecond.count k (20 + G % 2)), (MoeGemmSecond.count k (22 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemmSecond.count k (20 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemmSecond.count k) (b := 20) (i := 1)) ?_
  refine Go.alu (pc := 555) (ns := [(MoeGemmSecond.count k (16 + G % 4)), (MoeGemmSecond.count k (20 + G % 4)), (1 - G / 2 ^ 2 % 2)]) (w := (MoeGemmSecond.count k (16 + G % 8))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemmSecond.count k) (b := 16) (i := 2)) ?_
  refine Go.alu (pc := 556) (ns := [(MoeGemmSecond.count k 25), (MoeGemmSecond.count k 24), (G % 2)]) (w := (MoeGemmSecond.count k (24 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemmSecond.count k) (b := 24)) ?_
  refine Go.alu (pc := 557) (ns := [(MoeGemmSecond.count k 27), (MoeGemmSecond.count k 26), (G % 2)]) (w := (MoeGemmSecond.count k (26 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemmSecond.count k) (b := 26)) ?_
  refine Go.alu (pc := 558) (ns := [(MoeGemmSecond.count k (24 + G % 2)), (MoeGemmSecond.count k (26 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemmSecond.count k (24 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemmSecond.count k) (b := 24) (i := 1)) ?_
  refine Go.alu (pc := 559) (ns := [(MoeGemmSecond.count k 29), (MoeGemmSecond.count k 28), (G % 2)]) (w := (MoeGemmSecond.count k (28 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemmSecond.count k) (b := 28)) ?_
  refine Go.alu (pc := 560) (ns := [(MoeGemmSecond.count k 31), (MoeGemmSecond.count k 30), (G % 2)]) (w := (MoeGemmSecond.count k (30 + G % 2))) (h.text t) rfl rfl rfl rfl rfl (pick_low (f := MoeGemmSecond.count k) (b := 30)) ?_
  refine Go.alu (pc := 561) (ns := [(MoeGemmSecond.count k (28 + G % 2)), (MoeGemmSecond.count k (30 + G % 2)), (1 - G / 2 ^ 1 % 2)]) (w := (MoeGemmSecond.count k (28 + G % 4))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemmSecond.count k) (b := 28) (i := 1)) ?_
  refine Go.alu (pc := 562) (ns := [(MoeGemmSecond.count k (24 + G % 4)), (MoeGemmSecond.count k (28 + G % 4)), (1 - G / 2 ^ 2 % 2)]) (w := (MoeGemmSecond.count k (24 + G % 8))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemmSecond.count k) (b := 24) (i := 2)) ?_
  refine Go.alu (pc := 563) (ns := [(MoeGemmSecond.count k (16 + G % 8)), (MoeGemmSecond.count k (24 + G % 8)), (1 - G / 2 ^ 3 % 2)]) (w := (MoeGemmSecond.count k (16 + G % 16))) (h.text t) rfl rfl rfl rfl rfl (pick_bit (f := MoeGemmSecond.count k) (b := 16) (i := 3)) ?_
  refine Go.alu (pc := 564) (ns := [G, 16]) (w := ((G / 2 ^ 4 % 2 * 2 ^ 4))) (h.text t) rfl rfl rfl rfl rfl (a_bit (k := 4) rfl (by decide)) ?_
  refine Go.alu (pc := 565) (ns := [((G / 2 ^ 4 % 2 * 2 ^ 4)), 0]) (w := (1 - G / 2 ^ 4 % 2)) (h.text t) rfl rfl rfl rfl rfl bit_eq ?_
  refine Go.alu (pc := 566) (ns := [(MoeGemmSecond.count k (0 + G % 16)), (MoeGemmSecond.count k (16 + G % 16)), (1 - G / 2 ^ 4 % 2)]) (w := (MoeGemmSecond.count k G)) (h.text t) rfl rfl rfl rfl rfl ((pick_bit (f := MoeGemmSecond.count k) (b := 0) (i := 4)).trans (congrArg (MoeGemmSecond.count k) (by omega))) ?_
  refine Go.alu (pc := 567) (ns := [(MoeGemmSecond.count k G), 127]) (w := ((MoeGemmSecond.count k G) + 127)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 568) (ns := [((MoeGemmSecond.count k G) + 127), 7]) (w := (mbs k G)) (h.text t) rfl rfl rfl rfl rfl ((a_shr_div (P := 128) (by decide)).trans (by unfold mbs; omega)) ?_
  refine Go.alu (pc := 569) (ns := [(mbs k G), (pre k G)]) (w := (pre k (G + 1))) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 570) (ns := [(pre k (G + 1)), 56]) (w := (56 * (pre k (G + 1)))) (h.text t) rfl rfl rfl rfl rfl ((a_mul ..).trans (by omega)) ?_
  refine Go.alu (pc := 571) (ns := [i, (56 * (pre k (G + 1)))]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_ltu ..).trans (ind_zero (by omega))) ?_
  refine Go.past (pc := 572) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 573) (ns := [G, 1]) (w := (G + 1)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.sel (b' := ((422, (G + 1)) :: (471, (pre k (G + 1))) :: (14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (425, 0) :: (424, P) :: (423, it) :: (427, i) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 574) (ns := [(G + 1), 32]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_eq ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 575) (ns := [(pre k (G + 1))]) (w := (pre k (G + 1))) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 576) (h.text t) rfl rfl rfl rfl ?_
  refine Go.jump (pc := 577) (h.text t) rfl rfl ?_
  refine Go.sel (b' := ((420, (pre k (G + 1))) :: (422, (G + 1)) :: (14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (425, 0) :: (424, P) :: (423, it) :: (427, i) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

theorem w1_end (h : Setup k d) {m : Nat} {i it : Nat} (hi : i = t.1.val + 148 * it) (hb : i < 2 ^ 30) {P : Nat} (hh : 56 * pre k 32 ≤ i)
    (cont : Go k d t n 578 m 4 [(14, 1), (423, it)] F) :
    Go k d t (n + 51) 526 m 4 ((14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (425, 0) :: (424, P) :: (423, it) :: (427, i) :: (422, 31) :: (420, (pre k 31)) :: cnts k) (F) := by
  have hA := arg_lt h; have hc := t.1.isLt
  have hp : pre k (31 + 1) = pre k 31 + mbs k 31 := rfl; have hs := pre_small h (g := 31 + 1) (by omega); have hn := count_lt h (g := 31) (by omega); have hm := roomM h
  have h32 : pre k (31 + 1) = pre k 32 := rfl
  refine Go.alu (pc := 526) (ns := [31, 1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 527) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 528) (ns := [(MoeGemmSecond.count k 1), (MoeGemmSecond.count k 0), 1]) (w := (MoeGemmSecond.count k 1)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 529) (ns := [(MoeGemmSecond.count k 3), (MoeGemmSecond.count k 2), 1]) (w := (MoeGemmSecond.count k 3)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 530) (ns := [31, 2]) (w := 2) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 531) (ns := [2, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 532) (ns := [(MoeGemmSecond.count k 1), (MoeGemmSecond.count k 3), 0]) (w := (MoeGemmSecond.count k 3)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 533) (ns := [(MoeGemmSecond.count k 5), (MoeGemmSecond.count k 4), 1]) (w := (MoeGemmSecond.count k 5)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 534) (ns := [(MoeGemmSecond.count k 7), (MoeGemmSecond.count k 6), 1]) (w := (MoeGemmSecond.count k 7)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 535) (ns := [(MoeGemmSecond.count k 5), (MoeGemmSecond.count k 7), 0]) (w := (MoeGemmSecond.count k 7)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 536) (ns := [31, 4]) (w := 4) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 537) (ns := [4, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 538) (ns := [(MoeGemmSecond.count k 3), (MoeGemmSecond.count k 7), 0]) (w := (MoeGemmSecond.count k 7)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 539) (ns := [(MoeGemmSecond.count k 9), (MoeGemmSecond.count k 8), 1]) (w := (MoeGemmSecond.count k 9)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 540) (ns := [(MoeGemmSecond.count k 11), (MoeGemmSecond.count k 10), 1]) (w := (MoeGemmSecond.count k 11)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 541) (ns := [(MoeGemmSecond.count k 9), (MoeGemmSecond.count k 11), 0]) (w := (MoeGemmSecond.count k 11)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 542) (ns := [(MoeGemmSecond.count k 13), (MoeGemmSecond.count k 12), 1]) (w := (MoeGemmSecond.count k 13)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 543) (ns := [(MoeGemmSecond.count k 15), (MoeGemmSecond.count k 14), 1]) (w := (MoeGemmSecond.count k 15)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 544) (ns := [(MoeGemmSecond.count k 13), (MoeGemmSecond.count k 15), 0]) (w := (MoeGemmSecond.count k 15)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 545) (ns := [(MoeGemmSecond.count k 11), (MoeGemmSecond.count k 15), 0]) (w := (MoeGemmSecond.count k 15)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 546) (ns := [31, 8]) (w := 8) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 547) (ns := [8, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 548) (ns := [(MoeGemmSecond.count k 7), (MoeGemmSecond.count k 15), 0]) (w := (MoeGemmSecond.count k 15)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 549) (ns := [(MoeGemmSecond.count k 17), (MoeGemmSecond.count k 16), 1]) (w := (MoeGemmSecond.count k 17)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := ((451, (MoeGemmSecond.count k 17)) :: (450, (MoeGemmSecond.count k 15)) :: (449, 0) :: (439, 0) :: (433, 0) :: (429, 1) :: (14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (425, 0) :: (424, P) :: (423, it) :: (427, i) :: (422, 31) :: (420, (pre k 31)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 550) (ns := [(MoeGemmSecond.count k 19), (MoeGemmSecond.count k 18), 1]) (w := (MoeGemmSecond.count k 19)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 551) (ns := [(MoeGemmSecond.count k 17), (MoeGemmSecond.count k 19), 0]) (w := (MoeGemmSecond.count k 19)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 552) (ns := [(MoeGemmSecond.count k 21), (MoeGemmSecond.count k 20), 1]) (w := (MoeGemmSecond.count k 21)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 553) (ns := [(MoeGemmSecond.count k 23), (MoeGemmSecond.count k 22), 1]) (w := (MoeGemmSecond.count k 23)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 554) (ns := [(MoeGemmSecond.count k 21), (MoeGemmSecond.count k 23), 0]) (w := (MoeGemmSecond.count k 23)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 555) (ns := [(MoeGemmSecond.count k 19), (MoeGemmSecond.count k 23), 0]) (w := (MoeGemmSecond.count k 23)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 556) (ns := [(MoeGemmSecond.count k 25), (MoeGemmSecond.count k 24), 1]) (w := (MoeGemmSecond.count k 25)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 557) (ns := [(MoeGemmSecond.count k 27), (MoeGemmSecond.count k 26), 1]) (w := (MoeGemmSecond.count k 27)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 558) (ns := [(MoeGemmSecond.count k 25), (MoeGemmSecond.count k 27), 0]) (w := (MoeGemmSecond.count k 27)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 559) (ns := [(MoeGemmSecond.count k 29), (MoeGemmSecond.count k 28), 1]) (w := (MoeGemmSecond.count k 29)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 560) (ns := [(MoeGemmSecond.count k 31), (MoeGemmSecond.count k 30), 1]) (w := (MoeGemmSecond.count k 31)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 561) (ns := [(MoeGemmSecond.count k 29), (MoeGemmSecond.count k 31), 0]) (w := (MoeGemmSecond.count k 31)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 562) (ns := [(MoeGemmSecond.count k 27), (MoeGemmSecond.count k 31), 0]) (w := (MoeGemmSecond.count k 31)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 563) (ns := [(MoeGemmSecond.count k 23), (MoeGemmSecond.count k 31), 0]) (w := (MoeGemmSecond.count k 31)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 564) (ns := [31, 16]) (w := 16) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 565) (ns := [16, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 566) (ns := [(MoeGemmSecond.count k 15), (MoeGemmSecond.count k 31), 0]) (w := (MoeGemmSecond.count k 31)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 567) (ns := [(MoeGemmSecond.count k 31), 127]) (w := ((MoeGemmSecond.count k 31) + 127)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 568) (ns := [((MoeGemmSecond.count k 31) + 127), 7]) (w := (mbs k 31)) (h.text t) rfl rfl rfl rfl rfl ((a_shr_div (P := 128) (by decide)).trans (by unfold mbs; omega)) ?_
  refine Go.alu (pc := 569) (ns := [(mbs k 31), (pre k 31)]) (w := (pre k 32)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 570) (ns := [(pre k 32), 56]) (w := (56 * (pre k 32))) (h.text t) rfl rfl rfl rfl rfl ((a_mul ..).trans (by omega)) ?_
  refine Go.alu (pc := 571) (ns := [i, (56 * (pre k 32))]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_ltu ..).trans (ind_zero (by omega))) ?_
  refine Go.past (pc := 572) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 573) (ns := [31, 1]) (w := 32) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := ((422, 32) :: (471, (pre k 32)) :: (14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (425, 0) :: (424, P) :: (423, it) :: (427, i) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 574) (ns := [32, 32]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_eq ..).trans (ind_one (by omega))) ?_
  refine Go.alu (pc := 575) (ns := [(pre k 32)]) (w := (pre k 32)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 576) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(14, 1), (423, it)]) ⟨rfl, rfl, trivial⟩ ?_
  exact cont

theorem w1_open (h : Setup k d) {m q : Nat} {G it P : Nat} (hb : it < 2 ^ 24)
    (cont : Go k d t n 613 m 4 ((507, 0) :: (506, (adr t.1 (8 * (it % 2) + 213184))) :: (505, (128 * (it % 2))) :: (14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (420, (pre k G)) :: (422, G) :: (423, it) :: (425, 0) :: (424, P) :: cnts k) F) :
    Go k d t (n + 15) 598 m 4 ((14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (420, (pre k G)) :: (422, G) :: (423, it) :: (425, 0) :: (424, P) :: cnts k) (⟨1, q, m, .wait (temptyAt (it % 2)) (odd (it / 2)) .relaxed .cluster⟩ :: ⟨1, q + 2, m, .fence .tcAfter⟩ :: F) := by
  refine Go.alu (pc := 598) (ns := [it, 1]) (w := (it / 2)) (h.text t) rfl rfl rfl rfl rfl ((a_shr_div (P := 2) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 599) (ns := [(it / 2)]) (w := (4294967295 - it / 2)) (h.text t) rfl rfl rfl rfl rfl ((a_not ..).trans (by omega)) ?_
  refine Go.alu (pc := 600) (ns := [(4294967295 - it / 2), 1]) (w := (1 - it / 2 % 2)) (h.text t) rfl rfl rfl rfl rfl ((a_low (k := 1) rfl (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 601) (ns := [it, 3]) (w := (8 * it)) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 602) (ns := [(8 * it), 8]) (w := (8 * (it % 2))) (h.text t) rfl rfl rfl rfl rfl ((a_bit (k := 3) rfl (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 603) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 604) (ns := [(adr t.1 0), (8 * (it % 2))]) (w := (adr t.1 (8 * (it % 2)))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 605) (ns := [(adr t.1 (8 * (it % 2))), 213200]) (w := (adr t.1 (8 * (it % 2) + 213200))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 606) (ns := [10000000]) (w := 10000000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 607) (o := (8 * (it % 2) + 213200)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.fence (pc := 608) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 609) (ns := [it, 7]) (w := (128 * it)) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 128) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 610) (ns := [(128 * it), 128]) (w := (128 * (it % 2))) (h.text t) rfl rfl rfl rfl rfl ((a_bit (k := 7) rfl (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 611) (ns := [(adr t.1 (8 * (it % 2))), 213184]) (w := (adr t.1 (8 * (it % 2) + 213184))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 612) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := ((507, 0) :: (506, (adr t.1 (8 * (it % 2) + 213184))) :: (505, (128 * (it % 2))) :: (14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (420, (pre k G)) :: (422, G) :: (423, it) :: (425, 0) :: (424, P) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

theorem w1_again3 (h : Setup k d) {m : Nat} {G it P v : Nat} (hP : P < 2) (hv : v < 12)
    (cont : Go k d t n 613 m 4 ((424, P) :: (425, 4) :: (507, (v + 4)) :: (14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (420, (pre k G)) :: (422, G) :: (423, it) :: (505, (128 * (it % 2))) :: (506, (adr t.1 (8 * (it % 2) + 213184))) :: cnts k) F) :
    Go k d t (n + 10) 919 m 4 ((14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (420, (pre k G)) :: (422, G) :: (423, it) :: (505, (128 * (it % 2))) :: (506, (adr t.1 (8 * (it % 2) + 213184))) :: (692, 3) :: (695, P) :: (507, v) :: cnts k) (F) := by
  refine Go.alu (pc := 919) (ns := [v, 4]) (w := (v + 4)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 920) (ns := [3, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 921) (ns := [3, 1]) (w := 4) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 922) (ns := [0, 4, 0]) (w := 4) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 923) (ns := [4, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 924) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 925) (ns := [P, 0]) (w := P) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.alu (pc := 926) (ns := [(v + 4), 16]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_eq ..).trans (ind_zero (by omega))) ?_
  refine Go.past (pc := 927) (h.text t) rfl rfl rfl rfl ?_
  refine Go.jump (pc := 928) (h.text t) rfl rfl ?_
  refine Go.sel (b' := ((424, P) :: (425, 4) :: (507, (v + 4)) :: (14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (420, (pre k G)) :: (422, G) :: (423, it) :: (505, (128 * (it % 2))) :: (506, (adr t.1 (8 * (it % 2) + 213184))) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

theorem w1_again7 (h : Setup k d) {m : Nat} {G it P v : Nat} (hP : P < 2) (hv : v < 12)
    (cont : Go k d t n 613 m 4 ((424, (1 - P)) :: (425, 0) :: (507, (v + 4)) :: (14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (420, (pre k G)) :: (422, G) :: (423, it) :: (505, (128 * (it % 2))) :: (506, (adr t.1 (8 * (it % 2) + 213184))) :: cnts k) F) :
    Go k d t (n + 10) 919 m 4 ((14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (420, (pre k G)) :: (422, G) :: (423, it) :: (505, (128 * (it % 2))) :: (506, (adr t.1 (8 * (it % 2) + 213184))) :: (692, 7) :: (695, P) :: (507, v) :: cnts k) (F) := by
  refine Go.alu (pc := 919) (ns := [v, 4]) (w := (v + 4)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 920) (ns := [7, 7]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 921) (ns := [7, 1]) (w := 8) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 922) (ns := [0, 8, 1]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 923) (ns := [0, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 924) (ns := [1, 0, 1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 925) (ns := [P, 1]) (w := (1 - P)) (h.text t) rfl rfl rfl rfl rfl ((a_flip (by omega) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 926) (ns := [(v + 4), 16]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_eq ..).trans (ind_zero (by omega))) ?_
  refine Go.past (pc := 927) (h.text t) rfl rfl rfl rfl ?_
  refine Go.jump (pc := 928) (h.text t) rfl rfl ?_
  refine Go.sel (b' := ((424, (1 - P)) :: (425, 0) :: (507, (v + 4)) :: (14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (420, (pre k G)) :: (422, G) :: (423, it) :: (505, (128 * (it % 2))) :: (506, (adr t.1 (8 * (it % 2) + 213184))) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

theorem w1_leave (h : Setup k d) {m : Nat} {G it P v : Nat} (hP : P < 2) (hv : v = 12) (hb : it < 2 ^ 24) (hG : G < 32)
    (cont : Go k d t n 525 m 4 ((423, (it + 1)) :: (424, (1 - P)) :: (425, 0) :: (14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (420, (pre k G)) :: (422, G) :: cnts k) F) :
    Go k d t (n + 12) 919 m 4 ((14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (420, (pre k G)) :: (422, G) :: (423, it) :: (505, (128 * (it % 2))) :: (506, (adr t.1 (8 * (it % 2) + 213184))) :: (692, 7) :: (695, P) :: (507, v) :: cnts k) (F) := by
  refine Go.alu (pc := 919) (ns := [v, 4]) (w := (v + 4)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 920) (ns := [7, 7]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 921) (ns := [7, 1]) (w := 8) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 922) (ns := [0, 8, 1]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 923) (ns := [0, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 924) (ns := [1, 0, 1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 925) (ns := [P, 1]) (w := (1 - P)) (h.text t) rfl rfl rfl rfl rfl ((a_flip (by omega) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 926) (ns := [(v + 4), 16]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_eq ..).trans (ind_one (by omega))) ?_
  refine Go.taken (pc := 927) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 522) (ns := [it, 1]) (w := (it + 1)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 523) (ns := [G, 32]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_eq ..).trans (ind_zero (by omega))) ?_
  refine Go.past (pc := 524) (h.text t) rfl rfl rfl rfl ?_
  refine Go.sel (b' := ((423, (it + 1)) :: (424, (1 - P)) :: (425, 0) :: (14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (420, (pre k G)) :: (422, G) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

theorem w1_enter (h : Setup k d) (hr : t.1.val % 2 = 0) {m : Nat}
    (cont : Go k d t n 525 m 4 ((425, 0) :: (424, 0) :: (423, 0) :: (422, 0) :: (421, t.1) :: (420, 0) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (14, 1) :: cnts k) F) :
    Go k d t (n + 23) 499 m 4 ((5, (k.arg 1)) :: (11, 0) :: (14, 1) :: (16, (ln t)) :: (17, 4294967293) :: (3, t.1) :: (10, 2621440) :: cnts k) (F) := by
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.alu (pc := 499) (ns := [0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 500) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 501) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 502) (ns := [(adr t.1 0), 8192]) (w := (adr t.1 8192)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 503) (ns := [(adr t.1 8192), 4]) (w := 576) (h.text t) rfl rfl rfl rfl rfl (sShr hr (by omega) (by omega)) ?_
  refine Go.alu (pc := 504) (ns := [576, 16320]) (w := 576) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 505) (ns := [(adr t.1 0), 73728]) (w := (adr t.1 73728)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 506) (ns := [(adr t.1 73728), 4]) (w := 4672) (h.text t) rfl rfl rfl rfl rfl (sShr hr (by omega) (by omega)) ?_
  refine Go.alu (pc := 507) (ns := [4672, 16320]) (w := 4672) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 508) (ns := [(ln t), 8]) (w := (if ln t < 8 then 1 else 0)) (h.text t) rfl rfl rfl rfl rfl (ltIf (by omega) (by decide)) ?_
  refine Go.alu (pc := 509) (ns := [(ln t), 9]) (w := (512 * (ln t))) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 512) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 510) (ns := [(512 * (ln t)), 576]) (w := (512 * (ln t) + 576)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 511) (ns := [(512 * (ln t) + 576), 0, (if ln t < 8 then 1 else 0)]) (w := ((if ln t < 8 then 576 + 512 * ln t else 0))) (h.text t) rfl rfl rfl rfl rfl (selIf (Nat.add_comm _ _)) ?_
  refine Go.alu (pc := 512) (ns := [(ln t), 10]) (w := (1024 * (ln t))) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 1024) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 513) (ns := [(1024 * (ln t)), 4672]) (w := (1024 * (ln t) + 4672)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 514) (ns := [(1024 * (ln t) + 4672), 0, (if ln t < 8 then 1 else 0)]) (w := ((if ln t < 8 then 4672 + 1024 * ln t else 0))) (h.text t) rfl rfl rfl rfl rfl (selIf (Nat.add_comm _ _)) ?_
  refine Go.alu (pc := 515) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 516) (ns := [t.1]) (w := t.1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 517) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 518) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 519) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 520) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.jump (pc := 521) (h.text t) rfl rfl ?_
  refine Go.sel (b' := ((425, 0) :: (424, 0) :: (423, 0) :: (422, 0) :: (421, t.1) :: (420, 0) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (14, 1) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

theorem w1_drain (h : Setup k d) {it : Nat} (hb : it < 2 ^ 24)
    (cont : Go k d t n 1730 (6 + 129 * it) 4 [(14, 1)] F) :
    Go k d t (n + 20) 578 (6 + 129 * it) 4 [(14, 1), (423, it)] (tail1 it ++ F) := by
  simp only [tail1, List.cons_append, List.nil_append]
  refine Go.alu (pc := 578) (ns := [it, 1]) (w := (it / 2)) (h.text t) rfl rfl rfl rfl rfl ((a_shr_div (P := 2) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 579) (ns := [(it / 2)]) (w := (4294967295 - it / 2)) (h.text t) rfl rfl rfl rfl rfl ((a_not ..).trans (by omega)) ?_
  refine Go.alu (pc := 580) (ns := [(4294967295 - it / 2), 1]) (w := (1 - it / 2 % 2)) (h.text t) rfl rfl rfl rfl rfl ((a_low (k := 1) rfl (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 581) (ns := [it, 3]) (w := (8 * it)) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 582) (ns := [(8 * it), 8]) (w := (8 * (it % 2))) (h.text t) rfl rfl rfl rfl rfl ((a_bit (k := 3) rfl (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 583) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 584) (ns := [(adr t.1 0), (8 * (it % 2))]) (w := (adr t.1 (8 * (it % 2)))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 585) (ns := [(adr t.1 (8 * (it % 2))), 213200]) (w := (adr t.1 (8 * (it % 2) + 213200))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 586) (ns := [10000000]) (w := 10000000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 587) (o := (8 * (it % 2) + 213200)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.alu (pc := 588) (ns := [it, 1]) (w := (it + 1)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 589) (ns := [(it + 1), 1]) (w := ((it + 1) / 2)) (h.text t) rfl rfl rfl rfl rfl ((a_shr_div (P := 2) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 590) (ns := [((it + 1) / 2)]) (w := (4294967295 - (it + 1) / 2)) (h.text t) rfl rfl rfl rfl rfl ((a_not ..).trans (by omega)) ?_
  refine Go.alu (pc := 591) (ns := [(4294967295 - (it + 1) / 2), 1]) (w := (1 - (it + 1) / 2 % 2)) (h.text t) rfl rfl rfl rfl rfl ((a_low (k := 1) rfl (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 592) (ns := [(it + 1), 3]) (w := (8 * it + 8)) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 593) (ns := [(8 * it + 8), 8]) (w := (8 * ((it + 1) % 2))) (h.text t) rfl rfl rfl rfl rfl ((a_bit (k := 3) rfl (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 594) (ns := [(adr t.1 0), (8 * ((it + 1) % 2))]) (w := (adr t.1 (8 * ((it + 1) % 2)))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 595) (ns := [(adr t.1 (8 * ((it + 1) % 2))), 213200]) (w := (adr t.1 (8 * ((it + 1) % 2) + 213200))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.wait (pc := 596) (o := (8 * ((it + 1) % 2) + 213200)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.jump (pc := 597) (h.text t) rfl rfl ?_
  refine Go.sel (b' := [(14, 1)]) ⟨rfl, trivial⟩ ?_
  exact cont

end
end Lachesis.MoeGemmSecond
