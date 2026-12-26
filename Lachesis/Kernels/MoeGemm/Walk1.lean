import Kernels.MoeGemm.Walk

/-! # The warp that multiplies: its tiles

Written by `scripts/walk1.py`. -/

namespace Lachesis.MoeGemm
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {n : Nat} {F : List Entry}

theorem w1_head (h : Setup k d) {m : Nat} {i G it I : Nat} (hi : i = t.1.val + 148 * it) (hI : (I + 1) % 4294967296 = it) (hb : i < 2 ^ 30) {P : Nat} (hG : G < 32)
    (cont : Go k d t n 490 m 4 [(389, i), (387, it), (11, (k.arg 0)), (15, 1), (377, ((if ln t < 8 then 576 + 512 * ln t else 0))), (380, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (383, t.1), (384, 0), (385, P), (381, I), (386, G), (382, (pre k G))] F) :
    Go k d t (n + 3) 487 m 4 [(11, (k.arg 0)), (15, 1), (377, ((if ln t < 8 then 576 + 512 * ln t else 0))), (380, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (383, t.1), (384, 0), (385, P), (381, I), (386, G), (382, (pre k G))] (F) := by
  have hA := arg_lt h; have hc := t.1.isLt
  refine Go.alu (pc := 487) (ns := [I, 1]) (w := it) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 488) (ns := [I, 148, t.1]) (w := (((I * 148 + t.1) % 4294967296))) (h.text t) rfl rfl rfl rfl rfl ((a_mad ..).trans rfl) ?_
  refine Go.alu (pc := 489) (ns := [(((I * 148 + t.1) % 4294967296)), 148]) (w := i) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.sel (b' := [(389, i), (387, it), (11, (k.arg 0)), (15, 1), (377, ((if ln t < 8 then 576 + 512 * ln t else 0))), (380, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (383, t.1), (384, 0), (385, P), (381, I), (386, G), (382, (pre k G))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem w1_found (h : Setup k d) {m : Nat} {i G it I : Nat} (hi : i = t.1.val + 148 * it) (hI : (I + 1) % 4294967296 = it) (hb : i < 2 ^ 30) {P : Nat} (hG : G < 32) (hh : i < 32 * pre k (G + 1))
    (cont : Go k d t n 516 m 4 [(11, (k.arg 0)), (15, 1), (377, ((if ln t < 8 then 576 + 512 * ln t else 0))), (380, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (383, t.1), (384, 0), (385, P), (387, it), (386, G), (382, (pre k G))] F) :
    Go k d t (n + 9) 490 m 4 [(11, (k.arg 0)), (15, 1), (377, ((if ln t < 8 then 576 + 512 * ln t else 0))), (380, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (383, t.1), (384, 0), (385, P), (381, I), (387, it), (389, i), (386, G), (382, (pre k G))] (F) := by
  have hA := arg_lt h; have hc := t.1.isLt
  have hp : pre k (G + 1) = pre k G + mbs k G := rfl; have hs := pre_small h (g := G + 1) (by omega); have hn := count_lt h (g := G) (by omega); have hm := roomM h
  refine Go.alu (pc := 490) (ns := [G, 4]) (w := (4 * G)) (h.text t) rfl rfl rfl rfl rfl ((a_wide (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 491) (ns := [(k.arg 0), (4 * G)]) (w := ((k.arg 0) + 4 * G)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.count (pc := 492) (g := G) h rfl rfl (dV rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.alu (pc := 493) (ns := [(MoeGemm.count k G), 127]) (w := ((MoeGemm.count k G) + 127)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 494) (ns := [((MoeGemm.count k G) + 127), 7]) (w := (mbs k G)) (h.text t) rfl rfl rfl rfl rfl ((a_shr_div (P := 128) (by decide)).trans (by unfold mbs; omega)) ?_
  refine Go.alu (pc := 495) (ns := [(mbs k G), (pre k G)]) (w := (pre k (G + 1))) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 496) (ns := [(pre k (G + 1)), 5]) (w := (32 * (pre k (G + 1)))) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 32) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 497) (ns := [i, (32 * (pre k (G + 1)))]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_ltu ..).trans (ind_one (by omega))) ?_
  refine Go.taken (pc := 498) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(11, (k.arg 0)), (15, 1), (377, ((if ln t < 8 then 576 + 512 * ln t else 0))), (380, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (383, t.1), (384, 0), (385, P), (387, it), (386, G), (382, (pre k G))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem w1_next (h : Setup k d) {m : Nat} {i G it I : Nat} (hi : i = t.1.val + 148 * it) (hI : (I + 1) % 4294967296 = it) (hb : i < 2 ^ 30) {P : Nat} (hG : G + 1 < 32) (hh : 32 * pre k (G + 1) ≤ i)
    (cont : Go k d t n 490 m 4 [(382, (pre k (G + 1))), (386, (G + 1)), (11, (k.arg 0)), (15, 1), (377, ((if ln t < 8 then 576 + 512 * ln t else 0))), (380, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (383, t.1), (384, 0), (385, P), (381, I), (387, it), (389, i)] F) :
    Go k d t (n + 14) 490 m 4 [(11, (k.arg 0)), (15, 1), (377, ((if ln t < 8 then 576 + 512 * ln t else 0))), (380, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (383, t.1), (384, 0), (385, P), (381, I), (387, it), (389, i), (386, G), (382, (pre k G))] (F) := by
  have hA := arg_lt h; have hc := t.1.isLt
  have hp : pre k (G + 1) = pre k G + mbs k G := rfl; have hs := pre_small h (g := G + 1) (by omega); have hn := count_lt h (g := G) (by omega); have hm := roomM h
  refine Go.alu (pc := 490) (ns := [G, 4]) (w := (4 * G)) (h.text t) rfl rfl rfl rfl rfl ((a_wide (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 491) (ns := [(k.arg 0), (4 * G)]) (w := ((k.arg 0) + 4 * G)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.count (pc := 492) (g := G) h rfl rfl (dV rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.alu (pc := 493) (ns := [(MoeGemm.count k G), 127]) (w := ((MoeGemm.count k G) + 127)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 494) (ns := [((MoeGemm.count k G) + 127), 7]) (w := (mbs k G)) (h.text t) rfl rfl rfl rfl rfl ((a_shr_div (P := 128) (by decide)).trans (by unfold mbs; omega)) ?_
  refine Go.alu (pc := 495) (ns := [(mbs k G), (pre k G)]) (w := (pre k (G + 1))) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 496) (ns := [(pre k (G + 1)), 5]) (w := (32 * (pre k (G + 1)))) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 32) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 497) (ns := [i, (32 * (pre k (G + 1)))]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_ltu ..).trans (ind_zero (by omega))) ?_
  refine Go.past (pc := 498) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 499) (ns := [G, 1]) (w := (G + 1)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 500) (ns := [(G + 1), 32]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_eq ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 501) (ns := [(pre k (G + 1))]) (w := (pre k (G + 1))) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 502) (h.text t) rfl rfl rfl rfl ?_
  refine Go.jump (pc := 503) (h.text t) rfl rfl ?_
  refine Go.sel (b' := [(382, (pre k (G + 1))), (386, (G + 1)), (11, (k.arg 0)), (15, 1), (377, ((if ln t < 8 then 576 + 512 * ln t else 0))), (380, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (383, t.1), (384, 0), (385, P), (381, I), (387, it), (389, i)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem w1_end (h : Setup k d) {m : Nat} {i it I : Nat} (hi : i = t.1.val + 148 * it) (hI : (I + 1) % 4294967296 = it) (hb : i < 2 ^ 30) {P : Nat} (hh : 32 * pre k 32 ≤ i)
    (cont : Go k d t n 504 m 4 [(15, 1), (381, I)] F) :
    Go k d t (n + 13) 490 m 4 [(11, (k.arg 0)), (15, 1), (377, ((if ln t < 8 then 576 + 512 * ln t else 0))), (380, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (383, t.1), (384, 0), (385, P), (381, I), (387, it), (389, i), (386, 31), (382, (pre k 31))] (F) := by
  have hA := arg_lt h; have hc := t.1.isLt
  have hp : pre k (31 + 1) = pre k 31 + mbs k 31 := rfl; have hs := pre_small h (g := 31 + 1) (by omega); have hn := count_lt h (g := 31) (by omega); have hm := roomM h
  have h32 : pre k (31 + 1) = pre k 32 := rfl
  refine Go.alu (pc := 490) (ns := [31, 4]) (w := 124) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 491) (ns := [(k.arg 0), 124]) (w := ((k.arg 0) + 124)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.count (pc := 492) (g := 31) h rfl rfl (dV rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.alu (pc := 493) (ns := [(MoeGemm.count k 31), 127]) (w := ((MoeGemm.count k 31) + 127)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 494) (ns := [((MoeGemm.count k 31) + 127), 7]) (w := (mbs k 31)) (h.text t) rfl rfl rfl rfl rfl ((a_shr_div (P := 128) (by decide)).trans (by unfold mbs; omega)) ?_
  refine Go.alu (pc := 495) (ns := [(mbs k 31), (pre k 31)]) (w := (pre k 32)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 496) (ns := [(pre k 32), 5]) (w := (32 * (pre k 32))) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 32) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 497) (ns := [i, (32 * (pre k 32))]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_ltu ..).trans (ind_zero (by omega))) ?_
  refine Go.past (pc := 498) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 499) (ns := [31, 1]) (w := 32) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 500) (ns := [32, 32]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_eq ..).trans (ind_one (by omega))) ?_
  refine Go.alu (pc := 501) (ns := [(pre k 32)]) (w := (pre k 32)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 502) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(15, 1), (381, I)]) ⟨rfl, rfl, trivial⟩ ?_
  exact cont

theorem w1_open (h : Setup k d) {m q : Nat} {G it P : Nat} (hb : it < 2 ^ 24)
    (cont : Go k d t n 531 m 4 [(422, 0), (421, (adr t.1 (8 * (it % 2) + 213184))), (420, (128 * (it % 2))), (11, (k.arg 0)), (15, 1), (377, ((if ln t < 8 then 576 + 512 * ln t else 0))), (380, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (383, t.1), (382, (pre k G)), (386, G), (387, it), (384, 0), (385, P)] F) :
    Go k d t (n + 15) 516 m 4 [(11, (k.arg 0)), (15, 1), (377, ((if ln t < 8 then 576 + 512 * ln t else 0))), (380, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (383, t.1), (382, (pre k G)), (386, G), (387, it), (384, 0), (385, P)] (⟨1, q, m, .wait (temptyAt (it % 2)) (odd (it / 2)) .cluster⟩ :: ⟨1, q + 1, m, .fence .tcAfter⟩ :: F) := by
  refine Go.alu (pc := 516) (ns := [it, 1]) (w := (it / 2)) (h.text t) rfl rfl rfl rfl rfl ((a_shr_div (P := 2) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 517) (ns := [(it / 2)]) (w := (4294967295 - it / 2)) (h.text t) rfl rfl rfl rfl rfl ((a_not ..).trans (by omega)) ?_
  refine Go.alu (pc := 518) (ns := [(4294967295 - it / 2), 1]) (w := (1 - it / 2 % 2)) (h.text t) rfl rfl rfl rfl rfl ((a_low (k := 1) rfl (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 519) (ns := [it, 3]) (w := (8 * it)) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 520) (ns := [(8 * it), 8]) (w := (8 * (it % 2))) (h.text t) rfl rfl rfl rfl rfl ((a_bit (k := 3) rfl (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 521) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 522) (ns := [(adr t.1 0), (8 * (it % 2))]) (w := (adr t.1 (8 * (it % 2)))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 523) (ns := [(adr t.1 (8 * (it % 2))), 213200]) (w := (adr t.1 (8 * (it % 2) + 213200))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 524) (ns := [10000000]) (w := 10000000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 525) (o := (8 * (it % 2) + 213200)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.fence (pc := 526) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 527) (ns := [it, 7]) (w := (128 * it)) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 128) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 528) (ns := [(128 * it), 128]) (w := (128 * (it % 2))) (h.text t) rfl rfl rfl rfl rfl ((a_bit (k := 7) rfl (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 529) (ns := [(adr t.1 (8 * (it % 2))), 213184]) (w := (adr t.1 (8 * (it % 2) + 213184))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 530) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(422, 0), (421, (adr t.1 (8 * (it % 2) + 213184))), (420, (128 * (it % 2))), (11, (k.arg 0)), (15, 1), (377, ((if ln t < 8 then 576 + 512 * ln t else 0))), (380, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (383, t.1), (382, (pre k G)), (386, G), (387, it), (384, 0), (385, P)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem w1_again3 (h : Setup k d) {m : Nat} {G it P v : Nat} (hP : P < 2) (hv : v < 52)
    (cont : Go k d t n 531 m 4 [(385, P), (384, 4), (422, (v + 4)), (11, (k.arg 0)), (15, 1), (377, ((if ln t < 8 then 576 + 512 * ln t else 0))), (380, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (383, t.1), (382, (pre k G)), (386, G), (387, it), (420, (128 * (it % 2))), (421, (adr t.1 (8 * (it % 2) + 213184)))] F) :
    Go k d t (n + 10) 837 m 4 [(11, (k.arg 0)), (15, 1), (377, ((if ln t < 8 then 576 + 512 * ln t else 0))), (380, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (383, t.1), (382, (pre k G)), (386, G), (387, it), (420, (128 * (it % 2))), (421, (adr t.1 (8 * (it % 2) + 213184))), (607, 3), (610, P), (422, v)] (F) := by
  refine Go.alu (pc := 837) (ns := [v, 4]) (w := (v + 4)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 838) (ns := [3, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 839) (ns := [3, 1]) (w := 4) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 840) (ns := [0, 4, 0]) (w := 4) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 841) (ns := [4, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 842) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 843) (ns := [P, 0]) (w := P) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.alu (pc := 844) (ns := [(v + 4), 56]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_eq ..).trans (ind_zero (by omega))) ?_
  refine Go.past (pc := 845) (h.text t) rfl rfl rfl rfl ?_
  refine Go.jump (pc := 846) (h.text t) rfl rfl ?_
  refine Go.sel (b' := [(385, P), (384, 4), (422, (v + 4)), (11, (k.arg 0)), (15, 1), (377, ((if ln t < 8 then 576 + 512 * ln t else 0))), (380, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (383, t.1), (382, (pre k G)), (386, G), (387, it), (420, (128 * (it % 2))), (421, (adr t.1 (8 * (it % 2) + 213184)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem w1_again7 (h : Setup k d) {m : Nat} {G it P v : Nat} (hP : P < 2) (hv : v < 52)
    (cont : Go k d t n 531 m 4 [(385, (1 - P)), (384, 0), (422, (v + 4)), (11, (k.arg 0)), (15, 1), (377, ((if ln t < 8 then 576 + 512 * ln t else 0))), (380, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (383, t.1), (382, (pre k G)), (386, G), (387, it), (420, (128 * (it % 2))), (421, (adr t.1 (8 * (it % 2) + 213184)))] F) :
    Go k d t (n + 10) 837 m 4 [(11, (k.arg 0)), (15, 1), (377, ((if ln t < 8 then 576 + 512 * ln t else 0))), (380, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (383, t.1), (382, (pre k G)), (386, G), (387, it), (420, (128 * (it % 2))), (421, (adr t.1 (8 * (it % 2) + 213184))), (607, 7), (610, P), (422, v)] (F) := by
  refine Go.alu (pc := 837) (ns := [v, 4]) (w := (v + 4)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 838) (ns := [7, 7]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 839) (ns := [7, 1]) (w := 8) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 840) (ns := [0, 8, 1]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 841) (ns := [0, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 842) (ns := [1, 0, 1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 843) (ns := [P, 1]) (w := (1 - P)) (h.text t) rfl rfl rfl rfl rfl ((a_flip (by omega) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 844) (ns := [(v + 4), 56]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_eq ..).trans (ind_zero (by omega))) ?_
  refine Go.past (pc := 845) (h.text t) rfl rfl rfl rfl ?_
  refine Go.jump (pc := 846) (h.text t) rfl rfl ?_
  refine Go.sel (b' := [(385, (1 - P)), (384, 0), (422, (v + 4)), (11, (k.arg 0)), (15, 1), (377, ((if ln t < 8 then 576 + 512 * ln t else 0))), (380, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (383, t.1), (382, (pre k G)), (386, G), (387, it), (420, (128 * (it % 2))), (421, (adr t.1 (8 * (it % 2) + 213184)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem w1_leave (h : Setup k d) {m : Nat} {G it P v : Nat} (hP : P < 2) (hv : v = 52)
    (cont : Go k d t n 487 m 4 [(381, it), (385, (1 - P)), (384, 0), (11, (k.arg 0)), (15, 1), (377, ((if ln t < 8 then 576 + 512 * ln t else 0))), (380, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (383, t.1), (382, (pre k G)), (386, G)] F) :
    Go k d t (n + 11) 837 m 4 [(11, (k.arg 0)), (15, 1), (377, ((if ln t < 8 then 576 + 512 * ln t else 0))), (380, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (383, t.1), (382, (pre k G)), (386, G), (387, it), (420, (128 * (it % 2))), (421, (adr t.1 (8 * (it % 2) + 213184))), (607, 7), (610, P), (422, v)] (F) := by
  refine Go.alu (pc := 837) (ns := [v, 4]) (w := (v + 4)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 838) (ns := [7, 7]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 839) (ns := [7, 1]) (w := 8) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 840) (ns := [0, 8, 1]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 841) (ns := [0, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 842) (ns := [1, 0, 1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 843) (ns := [P, 1]) (w := (1 - P)) (h.text t) rfl rfl rfl rfl rfl ((a_flip (by omega) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 844) (ns := [(v + 4), 56]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_eq ..).trans (ind_one (by omega))) ?_
  refine Go.taken (pc := 845) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 847) (ns := [it]) (w := it) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.jump (pc := 848) (h.text t) rfl rfl ?_
  refine Go.sel (b' := [(381, it), (385, (1 - P)), (384, 0), (11, (k.arg 0)), (15, 1), (377, ((if ln t < 8 then 576 + 512 * ln t else 0))), (380, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (383, t.1), (382, (pre k G)), (386, G)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem w1_drain0 (h : Setup k d) {m : Nat}
    (cont : Go k d t n 1451 m 4 [(15, 1)] F) :
    Go k d t (n + 2) 504 m 4 [(15, 1), (381, 4294967295)] (F) := by
  refine Go.alu (pc := 504) (ns := [4294967295, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 505) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(15, 1)]) ⟨rfl, trivial⟩ ?_
  exact cont

theorem w1_drain1 (h : Setup k d) {m q : Nat} {I : Nat} (hb : I < 2 ^ 24)
    (cont : Go k d t n 1451 m 4 [(15, 1)] F) :
    Go k d t (n + 12) 504 m 4 [(15, 1), (381, I)] (⟨1, q, m, .wait (temptyAt (I % 2)) (odd (I / 2 + 1)) .cluster⟩ :: F) := by
  refine Go.alu (pc := 504) (ns := [I, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl (ltS (by omega)) ?_
  refine Go.past (pc := 505) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 506) (ns := [I, 1]) (w := (I / 2)) (h.text t) rfl rfl rfl rfl rfl ((a_shr_div (P := 2) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 507) (ns := [(I / 2), 1]) (w := (I / 2 % 2)) (h.text t) rfl rfl rfl rfl rfl ((a_low (k := 1) rfl (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 508) (ns := [I, 3]) (w := (8 * I)) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 509) (ns := [(8 * I), 8]) (w := (8 * (I % 2))) (h.text t) rfl rfl rfl rfl rfl ((a_bit (k := 3) rfl (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 510) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 511) (ns := [(adr t.1 0), (8 * (I % 2))]) (w := (adr t.1 (8 * (I % 2)))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 512) (ns := [(adr t.1 (8 * (I % 2))), 213200]) (w := (adr t.1 (8 * (I % 2) + 213200))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 513) (ns := [10000000]) (w := 10000000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 514) (o := (8 * (I % 2) + 213200)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.jump (pc := 515) (h.text t) rfl rfl ?_
  refine Go.sel (b' := [(15, 1)]) ⟨rfl, trivial⟩ ?_
  exact cont

theorem w1_enter (h : Setup k d) (hr : t.1.val % 2 = 0) {m : Nat}
    (cont : Go k d t n 487 m 4 [(386, 0), (385, 0), (384, 0), (383, t.1), (382, 0), (381, 4294967295), (380, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (377, ((if ln t < 8 then 576 + 512 * ln t else 0))), (11, (k.arg 0)), (15, 1)] F) :
    Go k d t (n + 22) 465 m 4 [(5, (k.arg 1)), (11, (k.arg 0)), (12, 0), (15, 1), (17, (ln t)), (18, 4294967293), (3, t.1), (10, 2621440)] (F) := by
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.alu (pc := 465) (ns := [0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 466) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 467) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 468) (ns := [(adr t.1 0), 8192]) (w := (adr t.1 8192)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 469) (ns := [(adr t.1 8192), 4]) (w := 576) (h.text t) rfl rfl rfl rfl rfl (sShr hr (by omega) (by omega)) ?_
  refine Go.alu (pc := 470) (ns := [576, 16320]) (w := 576) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 471) (ns := [(adr t.1 0), 73728]) (w := (adr t.1 73728)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 472) (ns := [(adr t.1 73728), 4]) (w := 4672) (h.text t) rfl rfl rfl rfl rfl (sShr hr (by omega) (by omega)) ?_
  refine Go.alu (pc := 473) (ns := [4672, 16320]) (w := 4672) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 474) (ns := [(ln t), 8]) (w := (if ln t < 8 then 1 else 0)) (h.text t) rfl rfl rfl rfl rfl (ltIf (by omega) (by decide)) ?_
  refine Go.alu (pc := 475) (ns := [(ln t), 9]) (w := (512 * (ln t))) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 512) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 476) (ns := [(512 * (ln t)), 576]) (w := (512 * (ln t) + 576)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 477) (ns := [(512 * (ln t) + 576), 0, (if ln t < 8 then 1 else 0)]) (w := ((if ln t < 8 then 576 + 512 * ln t else 0))) (h.text t) rfl rfl rfl rfl rfl (selIf (Nat.add_comm _ _)) ?_
  refine Go.alu (pc := 478) (ns := [(ln t), 10]) (w := (1024 * (ln t))) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 1024) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 479) (ns := [(1024 * (ln t)), 4672]) (w := (1024 * (ln t) + 4672)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 480) (ns := [(1024 * (ln t) + 4672), 0, (if ln t < 8 then 1 else 0)]) (w := ((if ln t < 8 then 4672 + 1024 * ln t else 0))) (h.text t) rfl rfl rfl rfl rfl (selIf (Nat.add_comm _ _)) ?_
  refine Go.alu (pc := 481) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 482) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 483) (ns := [t.1]) (w := t.1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 484) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 485) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 486) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(386, 0), (385, 0), (384, 0), (383, t.1), (382, 0), (381, 4294967295), (380, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (377, ((if ln t < 8 then 576 + 512 * ln t else 0))), (11, (k.arg 0)), (15, 1)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem w1_skip (h : Setup k d) {m : Nat}
    (cont : Go k d t n 1451 m 4 [(15, 1)] F) :
    Go k d t (n + 4) 465 m 4 [(5, (k.arg 1)), (11, (k.arg 0)), (12, 1), (15, 1), (17, (ln t)), (18, 4294967293), (3, t.1), (10, 2621440)] (F) := by
  refine Go.alu (pc := 465) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 466) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1449) (ns := [4294967293, 4]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1450) (h.text t) rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(15, 1)]) ⟨rfl, trivial⟩ ?_
  exact cont

end
end Lachesis.MoeGemm
