import Kernels.MoeGemmSecond.Walk

/-! # The warp that turns the scales

Written by `scripts/walk2.py`. -/

namespace Lachesis.MoeGemmSecond
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {n : Nat} {F : List Entry}

theorem w2_head (h : Setup k d) {m : Nat} {i G it I : Nat} (hi : i = t.1.val + 148 * it) (hI : (I + 1) % 4294967296 = it) (hb : i < 2 ^ 30) (hG : G < 32)
    (cont : Go k d t n 861 m 4 [(686, i), (684, it), (11, (k.arg 0)), (15, 2), (17, (ln t)), (673, t.1), (676, (adr t.1 (16 * (ln t)))), (681, (adr t.1 (16 * (ln t) + 204800))), (682, (adr t.1 (16 * (ln t) + 208896))), (683, G), (679, (pre k G))] F) :
    Go k d t (n + 3) 858 m 4 [(11, (k.arg 0)), (15, 2), (17, (ln t)), (673, t.1), (676, (adr t.1 (16 * (ln t)))), (681, (adr t.1 (16 * (ln t) + 204800))), (682, (adr t.1 (16 * (ln t) + 208896))), (680, I), (683, G), (679, (pre k G))] (F) := by
  have hA := arg_lt h; have hc := t.1.isLt
  refine Go.alu (pc := 858) (ns := [I, 1]) (w := it) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 859) (ns := [I, 148, t.1]) (w := (((I * 148 + t.1) % 4294967296))) (h.text t) rfl rfl rfl rfl rfl ((a_mad ..).trans rfl) ?_
  refine Go.alu (pc := 860) (ns := [(((I * 148 + t.1) % 4294967296)), 148]) (w := i) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.sel (b' := [(686, i), (684, it), (11, (k.arg 0)), (15, 2), (17, (ln t)), (673, t.1), (676, (adr t.1 (16 * (ln t)))), (681, (adr t.1 (16 * (ln t) + 204800))), (682, (adr t.1 (16 * (ln t) + 208896))), (683, G), (679, (pre k G))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem w2_found (h : Setup k d) {m : Nat} {i G it I : Nat} (hi : i = t.1.val + 148 * it) (hI : (I + 1) % 4294967296 = it) (hb : i < 2 ^ 30) (hG : G < 32) (hh : i < 56 * pre k (G + 1))
    (cont : Go k d t n 875 m 4 [(11, (k.arg 0)), (15, 2), (17, (ln t)), (673, t.1), (676, (adr t.1 (16 * (ln t)))), (681, (adr t.1 (16 * (ln t) + 204800))), (682, (adr t.1 (16 * (ln t) + 208896))), (684, it), (683, G), (679, (pre k G))] F) :
    Go k d t (n + 9) 861 m 4 [(11, (k.arg 0)), (15, 2), (17, (ln t)), (673, t.1), (676, (adr t.1 (16 * (ln t)))), (681, (adr t.1 (16 * (ln t) + 204800))), (682, (adr t.1 (16 * (ln t) + 208896))), (684, it), (686, i), (683, G), (679, (pre k G))] (F) := by
  have hA := arg_lt h; have hc := t.1.isLt
  have hp : pre k (G + 1) = pre k G + mbs k G := rfl; have hs := pre_small h (g := G + 1) (by omega); have hn := count_lt h (g := G) (by omega); have hm := roomM h
  refine Go.alu (pc := 861) (ns := [G, 4]) (w := (4 * G)) (h.text t) rfl rfl rfl rfl rfl ((a_wide (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 862) (ns := [(k.arg 0), (4 * G)]) (w := ((k.arg 0) + 4 * G)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.count (pc := 863) (g := G) h rfl rfl (dV rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.alu (pc := 864) (ns := [(MoeGemmSecond.count k G), 127]) (w := ((MoeGemmSecond.count k G) + 127)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 865) (ns := [((MoeGemmSecond.count k G) + 127), 7]) (w := (mbs k G)) (h.text t) rfl rfl rfl rfl rfl ((a_shr_div (P := 128) (by decide)).trans (by unfold mbs; omega)) ?_
  refine Go.alu (pc := 866) (ns := [(mbs k G), (pre k G)]) (w := (pre k (G + 1))) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 867) (ns := [(pre k (G + 1)), 56]) (w := (56 * (pre k (G + 1)))) (h.text t) rfl rfl rfl rfl rfl ((a_mul ..).trans (by omega)) ?_
  refine Go.alu (pc := 868) (ns := [i, (56 * (pre k (G + 1)))]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_ltu ..).trans (ind_one (by omega))) ?_
  refine Go.taken (pc := 869) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(11, (k.arg 0)), (15, 2), (17, (ln t)), (673, t.1), (676, (adr t.1 (16 * (ln t)))), (681, (adr t.1 (16 * (ln t) + 204800))), (682, (adr t.1 (16 * (ln t) + 208896))), (684, it), (683, G), (679, (pre k G))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem w2_next (h : Setup k d) {m : Nat} {i G it I : Nat} (hi : i = t.1.val + 148 * it) (hI : (I + 1) % 4294967296 = it) (hb : i < 2 ^ 30) (hG : G + 1 < 32) (hh : 56 * pre k (G + 1) ≤ i)
    (cont : Go k d t n 861 m 4 [(679, (pre k (G + 1))), (683, (G + 1)), (11, (k.arg 0)), (15, 2), (17, (ln t)), (673, t.1), (676, (adr t.1 (16 * (ln t)))), (681, (adr t.1 (16 * (ln t) + 204800))), (682, (adr t.1 (16 * (ln t) + 208896))), (684, it), (686, i)] F) :
    Go k d t (n + 14) 861 m 4 [(11, (k.arg 0)), (15, 2), (17, (ln t)), (673, t.1), (676, (adr t.1 (16 * (ln t)))), (681, (adr t.1 (16 * (ln t) + 204800))), (682, (adr t.1 (16 * (ln t) + 208896))), (684, it), (686, i), (683, G), (679, (pre k G))] (F) := by
  have hA := arg_lt h; have hc := t.1.isLt
  have hp : pre k (G + 1) = pre k G + mbs k G := rfl; have hs := pre_small h (g := G + 1) (by omega); have hn := count_lt h (g := G) (by omega); have hm := roomM h
  refine Go.alu (pc := 861) (ns := [G, 4]) (w := (4 * G)) (h.text t) rfl rfl rfl rfl rfl ((a_wide (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 862) (ns := [(k.arg 0), (4 * G)]) (w := ((k.arg 0) + 4 * G)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.count (pc := 863) (g := G) h rfl rfl (dV rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.alu (pc := 864) (ns := [(MoeGemmSecond.count k G), 127]) (w := ((MoeGemmSecond.count k G) + 127)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 865) (ns := [((MoeGemmSecond.count k G) + 127), 7]) (w := (mbs k G)) (h.text t) rfl rfl rfl rfl rfl ((a_shr_div (P := 128) (by decide)).trans (by unfold mbs; omega)) ?_
  refine Go.alu (pc := 866) (ns := [(mbs k G), (pre k G)]) (w := (pre k (G + 1))) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 867) (ns := [(pre k (G + 1)), 56]) (w := (56 * (pre k (G + 1)))) (h.text t) rfl rfl rfl rfl rfl ((a_mul ..).trans (by omega)) ?_
  refine Go.alu (pc := 868) (ns := [i, (56 * (pre k (G + 1)))]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_ltu ..).trans (ind_zero (by omega))) ?_
  refine Go.past (pc := 869) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 870) (ns := [G, 1]) (w := (G + 1)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 871) (ns := [(G + 1), 32]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_eq ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 872) (ns := [(pre k (G + 1))]) (w := (pre k (G + 1))) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 873) (h.text t) rfl rfl rfl rfl ?_
  refine Go.jump (pc := 874) (h.text t) rfl rfl ?_
  refine Go.sel (b' := [(679, (pre k (G + 1))), (683, (G + 1)), (11, (k.arg 0)), (15, 2), (17, (ln t)), (673, t.1), (676, (adr t.1 (16 * (ln t)))), (681, (adr t.1 (16 * (ln t) + 204800))), (682, (adr t.1 (16 * (ln t) + 208896))), (684, it), (686, i)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem w2_end (h : Setup k d) {m : Nat} {i it I : Nat} (hi : i = t.1.val + 148 * it) (hI : (I + 1) % 4294967296 = it) (hb : i < 2 ^ 30) (hh : 56 * pre k 32 ≤ i)
    (cont : Go k d t n 1527 m 4 [(15, 2)] F) :
    Go k d t (n + 13) 861 m 4 [(11, (k.arg 0)), (15, 2), (17, (ln t)), (673, t.1), (676, (adr t.1 (16 * (ln t)))), (681, (adr t.1 (16 * (ln t) + 204800))), (682, (adr t.1 (16 * (ln t) + 208896))), (684, it), (686, i), (683, 31), (679, (pre k 31))] (F) := by
  have hA := arg_lt h; have hc := t.1.isLt
  have hp : pre k (31 + 1) = pre k 31 + mbs k 31 := rfl; have hs := pre_small h (g := 31 + 1) (by omega); have hn := count_lt h (g := 31) (by omega); have hm := roomM h
  have h32 : pre k (31 + 1) = pre k 32 := rfl
  refine Go.alu (pc := 861) (ns := [31, 4]) (w := 124) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 862) (ns := [(k.arg 0), 124]) (w := ((k.arg 0) + 124)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.count (pc := 863) (g := 31) h rfl rfl (dV rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.alu (pc := 864) (ns := [(MoeGemmSecond.count k 31), 127]) (w := ((MoeGemmSecond.count k 31) + 127)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 865) (ns := [((MoeGemmSecond.count k 31) + 127), 7]) (w := (mbs k 31)) (h.text t) rfl rfl rfl rfl rfl ((a_shr_div (P := 128) (by decide)).trans (by unfold mbs; omega)) ?_
  refine Go.alu (pc := 866) (ns := [(mbs k 31), (pre k 31)]) (w := (pre k 32)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 867) (ns := [(pre k 32), 56]) (w := (56 * (pre k 32))) (h.text t) rfl rfl rfl rfl rfl ((a_mul ..).trans (by omega)) ?_
  refine Go.alu (pc := 868) (ns := [i, (56 * (pre k 32))]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_ltu ..).trans (ind_zero (by omega))) ?_
  refine Go.past (pc := 869) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 870) (ns := [31, 1]) (w := 32) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 871) (ns := [32, 32]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_eq ..).trans (ind_one (by omega))) ?_
  refine Go.alu (pc := 872) (ns := [(pre k 32)]) (w := (pre k 32)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 873) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(15, 2)]) ⟨rfl, trivial⟩ ?_
  exact cont

theorem w2_leave (h : Setup k d) {m : Nat} {G it : Nat}
    (cont : Go k d t n 858 m 4 [(680, it), (11, (k.arg 0)), (15, 2), (17, (ln t)), (673, t.1), (676, (adr t.1 (16 * (ln t)))), (681, (adr t.1 (16 * (ln t) + 204800))), (682, (adr t.1 (16 * (ln t) + 208896))), (679, (pre k G)), (683, G)] F) :
    Go k d t (n + 2) 1045 m 4 [(11, (k.arg 0)), (15, 2), (17, (ln t)), (673, t.1), (676, (adr t.1 (16 * (ln t)))), (681, (adr t.1 (16 * (ln t) + 204800))), (682, (adr t.1 (16 * (ln t) + 208896))), (679, (pre k G)), (683, G), (684, it)] (F) := by
  refine Go.alu (pc := 1045) (ns := [it]) (w := it) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.jump (pc := 1046) (h.text t) rfl rfl ?_
  refine Go.sel (b' := [(680, it), (11, (k.arg 0)), (15, 2), (17, (ln t)), (673, t.1), (676, (adr t.1 (16 * (ln t)))), (681, (adr t.1 (16 * (ln t) + 204800))), (682, (adr t.1 (16 * (ln t) + 208896))), (679, (pre k G)), (683, G)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem w2_quarter0 (h : Setup k d) {m : Nat} {G it : Nat} (hm : m = 6 + 2 * (4 * it + 0))
    (cont : Go k d t n 932 (m + 2) 4 [(742, (adr t.1 213016)), (740, (adr t.1 213080)), (737, (adr t.1 213008)), (735, (adr t.1 213072)), (732, (adr t.1 213000)), (730, (adr t.1 213064)), (727, (adr t.1 212992)), (725, (adr t.1 (4 * (ln t) + 209280))), (722, (adr t.1 (4 * (ln t) + 209152))), (719, (adr t.1 (4 * (ln t) + 209024))), (716, (adr t.1 (4 * (ln t) + 208896))), (713, (adr t.1 (4 * (ln t) + 205184))), (710, (adr t.1 (4 * (ln t) + 205056))), (707, (adr t.1 (4 * (ln t) + 204928))), (704, (adr t.1 (4 * (ln t) + 204800))), (702, (adr t.1 (4 * (ln t)))), (699, 10000000), (698, 0), (697, (adr t.1 213056)), (696, (adr t.1 0)), (11, (k.arg 0)), (15, 2), (17, (ln t)), (673, t.1), (676, (adr t.1 (16 * (ln t)))), (681, (adr t.1 (16 * (ln t) + 204800))), (682, (adr t.1 (16 * (ln t) + 208896))), (679, (pre k G)), (683, G), (684, it)] F) :
    Go k d t (n + 57) 875 m 4 [(11, (k.arg 0)), (15, 2), (17, (ln t)), (673, t.1), (676, (adr t.1 (16 * (ln t)))), (681, (adr t.1 (16 * (ln t) + 204800))), (682, (adr t.1 (16 * (ln t) + 208896))), (679, (pre k G)), (683, G), (684, it)] (step2 t.1 (16 * it + 0) ++ (step2 t.1 (16 * it + 1) ++ (step2 t.1 (16 * it + 2) ++ (step2 t.1 (16 * it + 3) ++ F)))) := by
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  have e0 : (16 * it + 0) % 8 = 0 := by omega
  have e1 : (16 * it + 0) / 8 = 2 * it + 0 := by omega
  have e2 : (16 * it + 0) / 4 = 4 * it + 0 := by omega
  have e3 : (16 * it + 0 + 3) / 4 = 4 * it + 0 := by omega
  have e4 : (((16 * it + 0) % 4 = 0) = True) := eq_true (by omega)
  have e5 : (4 * it + 0) % 4 = 0 := by omega
  have e6 : (16 * it + 1) % 8 = 1 := by omega
  have e7 : (16 * it + 1) / 8 = 2 * it + 0 := by omega
  have e8 : (16 * it + 1) / 4 = 4 * it + 0 := by omega
  have e9 : (16 * it + 1 + 3) / 4 = 4 * it + 1 := by omega
  have e10 : (((16 * it + 1) % 4 = 0) = False) := eq_false (by omega)
  have e11 : (16 * it + 2) % 8 = 2 := by omega
  have e12 : (16 * it + 2) / 8 = 2 * it + 0 := by omega
  have e13 : (16 * it + 2) / 4 = 4 * it + 0 := by omega
  have e14 : (16 * it + 2 + 3) / 4 = 4 * it + 1 := by omega
  have e15 : (((16 * it + 2) % 4 = 0) = False) := eq_false (by omega)
  have e16 : (16 * it + 3) % 8 = 3 := by omega
  have e17 : (16 * it + 3) / 8 = 2 * it + 0 := by omega
  have e18 : (16 * it + 3) / 4 = 4 * it + 0 := by omega
  have e19 : (16 * it + 3 + 3) / 4 = 4 * it + 1 := by omega
  have e20 : (((16 * it + 3) % 4 = 0) = False) := eq_false (by omega)
  simp only [step2, pick, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, List.getD_cons_zero, List.getD_cons_succ, List.cons_append, List.nil_append, List.append_assoc, ↓reduceIte]
  refine Go.alu (pc := 875) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 876) (ns := [(adr t.1 0), 213056]) (w := (adr t.1 213056)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 877) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 878) (ns := [10000000]) (w := 10000000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 879) (o := 213056) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.alu (pc := 880) (ns := [(ln t), 2]) (w := (4 * (ln t))) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 4) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 881) (ns := [(adr t.1 0), (4 * (ln t))]) (w := (adr t.1 (4 * (ln t)))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 882) (ns := [(adr t.1 (4 * (ln t))), 204800]) (w := (adr t.1 (4 * (ln t) + 204800))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 883) (ns := [(adr t.1 (4 * (ln t) + 204800))]) (w := (adr t.1 (4 * (ln t) + 204800))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.lds (pc := 884) (o := (4 * (ln t) + 204800)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) (by unfold smBytes; omega) (by simp only [sfaAt, sfbAt] <;> omega) fun v705 => ?_
  refine Go.alu (pc := 885) (ns := [(adr t.1 (4 * (ln t))), 204928]) (w := (adr t.1 (4 * (ln t) + 204928))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 886) (ns := [(adr t.1 (4 * (ln t) + 204928))]) (w := (adr t.1 (4 * (ln t) + 204928))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.lds (pc := 887) (o := (4 * (ln t) + 204928)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) (by unfold smBytes; omega) (by simp only [sfaAt, sfbAt] <;> omega) fun v708 => ?_
  refine Go.alu (pc := 888) (ns := [(adr t.1 (4 * (ln t))), 205056]) (w := (adr t.1 (4 * (ln t) + 205056))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 889) (ns := [(adr t.1 (4 * (ln t) + 205056))]) (w := (adr t.1 (4 * (ln t) + 205056))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.lds (pc := 890) (o := (4 * (ln t) + 205056)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) (by unfold smBytes; omega) (by simp only [sfaAt, sfbAt] <;> omega) fun v711 => ?_
  refine Go.alu (pc := 891) (ns := [(adr t.1 (4 * (ln t))), 205184]) (w := (adr t.1 (4 * (ln t) + 205184))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 892) (ns := [(adr t.1 (4 * (ln t) + 205184))]) (w := (adr t.1 (4 * (ln t) + 205184))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.lds (pc := 893) (o := (4 * (ln t) + 205184)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) (by unfold smBytes; omega) (by simp only [sfaAt, sfbAt] <;> omega) fun v714 => ?_
  refine Go.wbar (pc := 894) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.stv (pc := 895) (o := (16 * (ln t) + 204800)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl rfl rfl (by unfold smBytes; omega) (by simp only [sfaAt, sfbAt] <;> omega) ?_
  refine Go.alu (pc := 896) (ns := [(adr t.1 (4 * (ln t))), 208896]) (w := (adr t.1 (4 * (ln t) + 208896))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 897) (ns := [(adr t.1 (4 * (ln t) + 208896))]) (w := (adr t.1 (4 * (ln t) + 208896))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.lds (pc := 898) (o := (4 * (ln t) + 208896)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) (by unfold smBytes; omega) (by simp only [sfaAt, sfbAt] <;> omega) fun v717 => ?_
  refine Go.sel (b' := [(717, v717), (716, (adr t.1 (4 * (ln t) + 208896))), (713, (adr t.1 (4 * (ln t) + 205184))), (710, (adr t.1 (4 * (ln t) + 205056))), (707, (adr t.1 (4 * (ln t) + 204928))), (704, (adr t.1 (4 * (ln t) + 204800))), (702, (adr t.1 (4 * (ln t)))), (699, 10000000), (698, 0), (697, (adr t.1 213056)), (696, (adr t.1 0)), (11, (k.arg 0)), (15, 2), (17, (ln t)), (673, t.1), (676, (adr t.1 (16 * (ln t)))), (681, (adr t.1 (16 * (ln t) + 204800))), (682, (adr t.1 (16 * (ln t) + 208896))), (679, (pre k G)), (683, G), (684, it)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 899) (ns := [(adr t.1 (4 * (ln t))), 209024]) (w := (adr t.1 (4 * (ln t) + 209024))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 900) (ns := [(adr t.1 (4 * (ln t) + 209024))]) (w := (adr t.1 (4 * (ln t) + 209024))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.lds (pc := 901) (o := (4 * (ln t) + 209024)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) (by unfold smBytes; omega) (by simp only [sfaAt, sfbAt] <;> omega) fun v720 => ?_
  refine Go.alu (pc := 902) (ns := [(adr t.1 (4 * (ln t))), 209152]) (w := (adr t.1 (4 * (ln t) + 209152))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 903) (ns := [(adr t.1 (4 * (ln t) + 209152))]) (w := (adr t.1 (4 * (ln t) + 209152))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.lds (pc := 904) (o := (4 * (ln t) + 209152)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) (by unfold smBytes; omega) (by simp only [sfaAt, sfbAt] <;> omega) fun v723 => ?_
  refine Go.alu (pc := 905) (ns := [(adr t.1 (4 * (ln t))), 209280]) (w := (adr t.1 (4 * (ln t) + 209280))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 906) (ns := [(adr t.1 (4 * (ln t) + 209280))]) (w := (adr t.1 (4 * (ln t) + 209280))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.lds (pc := 907) (o := (4 * (ln t) + 209280)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) (by unfold smBytes; omega) (by simp only [sfaAt, sfbAt] <;> omega) fun v726 => ?_
  refine Go.wbar (pc := 908) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.stv (pc := 909) (o := (16 * (ln t) + 208896)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl rfl rfl (by unfold smBytes; omega) (by simp only [sfaAt, sfbAt] <;> omega) ?_
  refine Go.fence (pc := 910) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 911) (ns := [(adr t.1 0), 212992]) (w := (adr t.1 212992)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.mapa (pc := 912) (v := (adr t.1 212992)) (v' := (adr (ld t.1) 212992)) h rfl rfl rfl rfl (mapaLead h (by omega)) ?_
  refine Go.arrive (pc := 913) (c := (ld t.1)) (o := 212992) (tx := 0) h rfl rfl (by first | rfl | omega) (.inr ⟨rfl, ld_ld _⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v729 => ?_
  refine Go.alu (pc := 914) (ns := [(adr t.1 0), 213064]) (w := (adr t.1 213064)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.wait (pc := 915) (o := 213064) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.fence (pc := 916) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 917) (ns := [(adr t.1 0), 213000]) (w := (adr t.1 213000)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.mapa (pc := 918) (v := (adr t.1 213000)) (v' := (adr (ld t.1) 213000)) h rfl rfl rfl rfl (mapaLead h (by omega)) ?_
  refine Go.arrive (pc := 919) (c := (ld t.1)) (o := 213000) (tx := 0) h rfl rfl (by first | rfl | omega) (.inr ⟨rfl, ld_ld _⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v734 => ?_
  refine Go.alu (pc := 920) (ns := [(adr t.1 0), 213072]) (w := (adr t.1 213072)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.wait (pc := 921) (o := 213072) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.fence (pc := 922) h rfl rfl (by first | rfl | omega) ?_
  refine Go.sel (b' := [(735, (adr t.1 213072)), (732, (adr t.1 213000)), (730, (adr t.1 213064)), (727, (adr t.1 212992)), (725, (adr t.1 (4 * (ln t) + 209280))), (722, (adr t.1 (4 * (ln t) + 209152))), (719, (adr t.1 (4 * (ln t) + 209024))), (716, (adr t.1 (4 * (ln t) + 208896))), (713, (adr t.1 (4 * (ln t) + 205184))), (710, (adr t.1 (4 * (ln t) + 205056))), (707, (adr t.1 (4 * (ln t) + 204928))), (704, (adr t.1 (4 * (ln t) + 204800))), (702, (adr t.1 (4 * (ln t)))), (699, 10000000), (698, 0), (697, (adr t.1 213056)), (696, (adr t.1 0)), (11, (k.arg 0)), (15, 2), (17, (ln t)), (673, t.1), (676, (adr t.1 (16 * (ln t)))), (681, (adr t.1 (16 * (ln t) + 204800))), (682, (adr t.1 (16 * (ln t) + 208896))), (679, (pre k G)), (683, G), (684, it)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 923) (ns := [(adr t.1 0), 213008]) (w := (adr t.1 213008)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.mapa (pc := 924) (v := (adr t.1 213008)) (v' := (adr (ld t.1) 213008)) h rfl rfl rfl rfl (mapaLead h (by omega)) ?_
  refine Go.arrive (pc := 925) (c := (ld t.1)) (o := 213008) (tx := 0) h rfl rfl (by first | rfl | omega) (.inr ⟨rfl, ld_ld _⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v739 => ?_
  refine Go.alu (pc := 926) (ns := [(adr t.1 0), 213080]) (w := (adr t.1 213080)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.wait (pc := 927) (o := 213080) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.fence (pc := 928) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 929) (ns := [(adr t.1 0), 213016]) (w := (adr t.1 213016)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.mapa (pc := 930) (v := (adr t.1 213016)) (v' := (adr (ld t.1) 213016)) h rfl rfl rfl rfl (mapaLead h (by omega)) ?_
  refine Go.arrive (pc := 931) (c := (ld t.1)) (o := 213016) (tx := 0) h rfl rfl (by first | rfl | omega) (.inr ⟨rfl, ld_ld _⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v744 => ?_
  refine Go.sel (b' := [(742, (adr t.1 213016)), (740, (adr t.1 213080)), (737, (adr t.1 213008)), (735, (adr t.1 213072)), (732, (adr t.1 213000)), (730, (adr t.1 213064)), (727, (adr t.1 212992)), (725, (adr t.1 (4 * (ln t) + 209280))), (722, (adr t.1 (4 * (ln t) + 209152))), (719, (adr t.1 (4 * (ln t) + 209024))), (716, (adr t.1 (4 * (ln t) + 208896))), (713, (adr t.1 (4 * (ln t) + 205184))), (710, (adr t.1 (4 * (ln t) + 205056))), (707, (adr t.1 (4 * (ln t) + 204928))), (704, (adr t.1 (4 * (ln t) + 204800))), (702, (adr t.1 (4 * (ln t)))), (699, 10000000), (698, 0), (697, (adr t.1 213056)), (696, (adr t.1 0)), (11, (k.arg 0)), (15, 2), (17, (ln t)), (673, t.1), (676, (adr t.1 (16 * (ln t)))), (681, (adr t.1 (16 * (ln t) + 204800))), (682, (adr t.1 (16 * (ln t) + 208896))), (679, (pre k G)), (683, G), (684, it)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem w2_quarter1 (h : Setup k d) {m : Nat} {G it : Nat} (hm : m = 6 + 2 * (4 * it + 1))
    (cont : Go k d t n 988 (m + 2) 4 [(790, (adr t.1 213048)), (788, (adr t.1 213112)), (785, (adr t.1 213040)), (783, (adr t.1 213104)), (780, (adr t.1 213032)), (778, (adr t.1 213096)), (775, (adr t.1 213024)), (774, (adr t.1 (16 * (ln t) + 210944))), (771, (adr t.1 (4 * (ln t) + 211328))), (768, (adr t.1 (4 * (ln t) + 211200))), (765, (adr t.1 (4 * (ln t) + 211072))), (762, (adr t.1 (4 * (ln t) + 210944))), (760, (adr t.1 (16 * (ln t) + 206848))), (757, (adr t.1 (4 * (ln t) + 207232))), (754, (adr t.1 (4 * (ln t) + 207104))), (751, (adr t.1 (4 * (ln t) + 206976))), (748, (adr t.1 (4 * (ln t) + 206848))), (745, (adr t.1 213088)), (742, (adr t.1 213016)), (740, (adr t.1 213080)), (737, (adr t.1 213008)), (735, (adr t.1 213072)), (732, (adr t.1 213000)), (730, (adr t.1 213064)), (727, (adr t.1 212992)), (725, (adr t.1 (4 * (ln t) + 209280))), (722, (adr t.1 (4 * (ln t) + 209152))), (719, (adr t.1 (4 * (ln t) + 209024))), (716, (adr t.1 (4 * (ln t) + 208896))), (713, (adr t.1 (4 * (ln t) + 205184))), (710, (adr t.1 (4 * (ln t) + 205056))), (707, (adr t.1 (4 * (ln t) + 204928))), (704, (adr t.1 (4 * (ln t) + 204800))), (699, 10000000), (698, 0), (697, (adr t.1 213056)), (11, (k.arg 0)), (15, 2), (17, (ln t)), (673, t.1), (676, (adr t.1 (16 * (ln t)))), (681, (adr t.1 (16 * (ln t) + 204800))), (682, (adr t.1 (16 * (ln t) + 208896))), (679, (pre k G)), (683, G), (684, it)] F) :
    Go k d t (n + 56) 932 m 4 [(742, (adr t.1 213016)), (740, (adr t.1 213080)), (737, (adr t.1 213008)), (735, (adr t.1 213072)), (732, (adr t.1 213000)), (730, (adr t.1 213064)), (727, (adr t.1 212992)), (725, (adr t.1 (4 * (ln t) + 209280))), (722, (adr t.1 (4 * (ln t) + 209152))), (719, (adr t.1 (4 * (ln t) + 209024))), (716, (adr t.1 (4 * (ln t) + 208896))), (713, (adr t.1 (4 * (ln t) + 205184))), (710, (adr t.1 (4 * (ln t) + 205056))), (707, (adr t.1 (4 * (ln t) + 204928))), (704, (adr t.1 (4 * (ln t) + 204800))), (702, (adr t.1 (4 * (ln t)))), (699, 10000000), (698, 0), (697, (adr t.1 213056)), (696, (adr t.1 0)), (11, (k.arg 0)), (15, 2), (17, (ln t)), (673, t.1), (676, (adr t.1 (16 * (ln t)))), (681, (adr t.1 (16 * (ln t) + 204800))), (682, (adr t.1 (16 * (ln t) + 208896))), (679, (pre k G)), (683, G), (684, it)] (step2 t.1 (16 * it + 4) ++ (step2 t.1 (16 * it + 5) ++ (step2 t.1 (16 * it + 6) ++ (step2 t.1 (16 * it + 7) ++ F)))) := by
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  have e0 : (16 * it + 4) % 8 = 4 := by omega
  have e1 : (16 * it + 4) / 8 = 2 * it + 0 := by omega
  have e2 : (16 * it + 4) / 4 = 4 * it + 1 := by omega
  have e3 : (16 * it + 4 + 3) / 4 = 4 * it + 1 := by omega
  have e4 : (((16 * it + 4) % 4 = 0) = True) := eq_true (by omega)
  have e5 : (4 * it + 1) % 4 = 1 := by omega
  have e6 : (16 * it + 5) % 8 = 5 := by omega
  have e7 : (16 * it + 5) / 8 = 2 * it + 0 := by omega
  have e8 : (16 * it + 5) / 4 = 4 * it + 1 := by omega
  have e9 : (16 * it + 5 + 3) / 4 = 4 * it + 2 := by omega
  have e10 : (((16 * it + 5) % 4 = 0) = False) := eq_false (by omega)
  have e11 : (16 * it + 6) % 8 = 6 := by omega
  have e12 : (16 * it + 6) / 8 = 2 * it + 0 := by omega
  have e13 : (16 * it + 6) / 4 = 4 * it + 1 := by omega
  have e14 : (16 * it + 6 + 3) / 4 = 4 * it + 2 := by omega
  have e15 : (((16 * it + 6) % 4 = 0) = False) := eq_false (by omega)
  have e16 : (16 * it + 7) % 8 = 7 := by omega
  have e17 : (16 * it + 7) / 8 = 2 * it + 0 := by omega
  have e18 : (16 * it + 7) / 4 = 4 * it + 1 := by omega
  have e19 : (16 * it + 7 + 3) / 4 = 4 * it + 2 := by omega
  have e20 : (((16 * it + 7) % 4 = 0) = False) := eq_false (by omega)
  simp only [step2, pick, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, List.getD_cons_zero, List.getD_cons_succ, List.cons_append, List.nil_append, List.append_assoc, ↓reduceIte]
  refine Go.alu (pc := 932) (ns := [(adr t.1 0), 213088]) (w := (adr t.1 213088)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.wait (pc := 933) (o := 213088) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.alu (pc := 934) (ns := [(adr t.1 (4 * (ln t))), 206848]) (w := (adr t.1 (4 * (ln t) + 206848))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 935) (ns := [(adr t.1 (4 * (ln t) + 206848))]) (w := (adr t.1 (4 * (ln t) + 206848))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.lds (pc := 936) (o := (4 * (ln t) + 206848)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) (by unfold smBytes; omega) (by simp only [sfaAt, sfbAt] <;> omega) fun v749 => ?_
  refine Go.alu (pc := 937) (ns := [(adr t.1 (4 * (ln t))), 206976]) (w := (adr t.1 (4 * (ln t) + 206976))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 938) (ns := [(adr t.1 (4 * (ln t) + 206976))]) (w := (adr t.1 (4 * (ln t) + 206976))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.lds (pc := 939) (o := (4 * (ln t) + 206976)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) (by unfold smBytes; omega) (by simp only [sfaAt, sfbAt] <;> omega) fun v752 => ?_
  refine Go.alu (pc := 940) (ns := [(adr t.1 (4 * (ln t))), 207104]) (w := (adr t.1 (4 * (ln t) + 207104))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 941) (ns := [(adr t.1 (4 * (ln t) + 207104))]) (w := (adr t.1 (4 * (ln t) + 207104))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.lds (pc := 942) (o := (4 * (ln t) + 207104)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) (by unfold smBytes; omega) (by simp only [sfaAt, sfbAt] <;> omega) fun v755 => ?_
  refine Go.alu (pc := 943) (ns := [(adr t.1 (4 * (ln t))), 207232]) (w := (adr t.1 (4 * (ln t) + 207232))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 944) (ns := [(adr t.1 (4 * (ln t) + 207232))]) (w := (adr t.1 (4 * (ln t) + 207232))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.lds (pc := 945) (o := (4 * (ln t) + 207232)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) (by unfold smBytes; omega) (by simp only [sfaAt, sfbAt] <;> omega) fun v758 => ?_
  refine Go.wbar (pc := 946) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.alu (pc := 947) (ns := [(adr t.1 (16 * (ln t))), 206848]) (w := (adr t.1 (16 * (ln t) + 206848))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 948) (ns := [(adr t.1 (16 * (ln t) + 206848))]) (w := (adr t.1 (16 * (ln t) + 206848))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.stv (pc := 949) (o := (16 * (ln t) + 206848)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl rfl rfl (by unfold smBytes; omega) (by simp only [sfaAt, sfbAt] <;> omega) ?_
  refine Go.alu (pc := 950) (ns := [(adr t.1 (4 * (ln t))), 210944]) (w := (adr t.1 (4 * (ln t) + 210944))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 951) (ns := [(adr t.1 (4 * (ln t) + 210944))]) (w := (adr t.1 (4 * (ln t) + 210944))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.lds (pc := 952) (o := (4 * (ln t) + 210944)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) (by unfold smBytes; omega) (by simp only [sfaAt, sfbAt] <;> omega) fun v763 => ?_
  refine Go.alu (pc := 953) (ns := [(adr t.1 (4 * (ln t))), 211072]) (w := (adr t.1 (4 * (ln t) + 211072))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 954) (ns := [(adr t.1 (4 * (ln t) + 211072))]) (w := (adr t.1 (4 * (ln t) + 211072))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.lds (pc := 955) (o := (4 * (ln t) + 211072)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) (by unfold smBytes; omega) (by simp only [sfaAt, sfbAt] <;> omega) fun v766 => ?_
  refine Go.sel (b' := [(766, v766), (765, (adr t.1 (4 * (ln t) + 211072))), (763, v763), (762, (adr t.1 (4 * (ln t) + 210944))), (760, (adr t.1 (16 * (ln t) + 206848))), (757, (adr t.1 (4 * (ln t) + 207232))), (754, (adr t.1 (4 * (ln t) + 207104))), (751, (adr t.1 (4 * (ln t) + 206976))), (748, (adr t.1 (4 * (ln t) + 206848))), (745, (adr t.1 213088)), (742, (adr t.1 213016)), (740, (adr t.1 213080)), (737, (adr t.1 213008)), (735, (adr t.1 213072)), (732, (adr t.1 213000)), (730, (adr t.1 213064)), (727, (adr t.1 212992)), (725, (adr t.1 (4 * (ln t) + 209280))), (722, (adr t.1 (4 * (ln t) + 209152))), (719, (adr t.1 (4 * (ln t) + 209024))), (716, (adr t.1 (4 * (ln t) + 208896))), (713, (adr t.1 (4 * (ln t) + 205184))), (710, (adr t.1 (4 * (ln t) + 205056))), (707, (adr t.1 (4 * (ln t) + 204928))), (704, (adr t.1 (4 * (ln t) + 204800))), (702, (adr t.1 (4 * (ln t)))), (699, 10000000), (698, 0), (697, (adr t.1 213056)), (696, (adr t.1 0)), (11, (k.arg 0)), (15, 2), (17, (ln t)), (673, t.1), (676, (adr t.1 (16 * (ln t)))), (681, (adr t.1 (16 * (ln t) + 204800))), (682, (adr t.1 (16 * (ln t) + 208896))), (679, (pre k G)), (683, G), (684, it)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 956) (ns := [(adr t.1 (4 * (ln t))), 211200]) (w := (adr t.1 (4 * (ln t) + 211200))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 957) (ns := [(adr t.1 (4 * (ln t) + 211200))]) (w := (adr t.1 (4 * (ln t) + 211200))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.lds (pc := 958) (o := (4 * (ln t) + 211200)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) (by unfold smBytes; omega) (by simp only [sfaAt, sfbAt] <;> omega) fun v769 => ?_
  refine Go.alu (pc := 959) (ns := [(adr t.1 (4 * (ln t))), 211328]) (w := (adr t.1 (4 * (ln t) + 211328))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 960) (ns := [(adr t.1 (4 * (ln t) + 211328))]) (w := (adr t.1 (4 * (ln t) + 211328))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.lds (pc := 961) (o := (4 * (ln t) + 211328)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) (by unfold smBytes; omega) (by simp only [sfaAt, sfbAt] <;> omega) fun v772 => ?_
  refine Go.wbar (pc := 962) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.alu (pc := 963) (ns := [(adr t.1 (16 * (ln t))), 210944]) (w := (adr t.1 (16 * (ln t) + 210944))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 964) (ns := [(adr t.1 (16 * (ln t) + 210944))]) (w := (adr t.1 (16 * (ln t) + 210944))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.stv (pc := 965) (o := (16 * (ln t) + 210944)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl rfl rfl (by unfold smBytes; omega) (by simp only [sfaAt, sfbAt] <;> omega) ?_
  refine Go.fence (pc := 966) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 967) (ns := [(adr t.1 0), 213024]) (w := (adr t.1 213024)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.mapa (pc := 968) (v := (adr t.1 213024)) (v' := (adr (ld t.1) 213024)) h rfl rfl rfl rfl (mapaLead h (by omega)) ?_
  refine Go.arrive (pc := 969) (c := (ld t.1)) (o := 213024) (tx := 0) h rfl rfl (by first | rfl | omega) (.inr ⟨rfl, ld_ld _⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v777 => ?_
  refine Go.alu (pc := 970) (ns := [(adr t.1 0), 213096]) (w := (adr t.1 213096)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.wait (pc := 971) (o := 213096) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.fence (pc := 972) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 973) (ns := [(adr t.1 0), 213032]) (w := (adr t.1 213032)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.mapa (pc := 974) (v := (adr t.1 213032)) (v' := (adr (ld t.1) 213032)) h rfl rfl rfl rfl (mapaLead h (by omega)) ?_
  refine Go.arrive (pc := 975) (c := (ld t.1)) (o := 213032) (tx := 0) h rfl rfl (by first | rfl | omega) (.inr ⟨rfl, ld_ld _⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v782 => ?_
  refine Go.alu (pc := 976) (ns := [(adr t.1 0), 213104]) (w := (adr t.1 213104)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.wait (pc := 977) (o := 213104) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.fence (pc := 978) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 979) (ns := [(adr t.1 0), 213040]) (w := (adr t.1 213040)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.sel (b' := [(785, (adr t.1 213040)), (783, (adr t.1 213104)), (780, (adr t.1 213032)), (778, (adr t.1 213096)), (775, (adr t.1 213024)), (774, (adr t.1 (16 * (ln t) + 210944))), (771, (adr t.1 (4 * (ln t) + 211328))), (768, (adr t.1 (4 * (ln t) + 211200))), (765, (adr t.1 (4 * (ln t) + 211072))), (762, (adr t.1 (4 * (ln t) + 210944))), (760, (adr t.1 (16 * (ln t) + 206848))), (757, (adr t.1 (4 * (ln t) + 207232))), (754, (adr t.1 (4 * (ln t) + 207104))), (751, (adr t.1 (4 * (ln t) + 206976))), (748, (adr t.1 (4 * (ln t) + 206848))), (745, (adr t.1 213088)), (742, (adr t.1 213016)), (740, (adr t.1 213080)), (737, (adr t.1 213008)), (735, (adr t.1 213072)), (732, (adr t.1 213000)), (730, (adr t.1 213064)), (727, (adr t.1 212992)), (725, (adr t.1 (4 * (ln t) + 209280))), (722, (adr t.1 (4 * (ln t) + 209152))), (719, (adr t.1 (4 * (ln t) + 209024))), (716, (adr t.1 (4 * (ln t) + 208896))), (713, (adr t.1 (4 * (ln t) + 205184))), (710, (adr t.1 (4 * (ln t) + 205056))), (707, (adr t.1 (4 * (ln t) + 204928))), (704, (adr t.1 (4 * (ln t) + 204800))), (699, 10000000), (698, 0), (697, (adr t.1 213056)), (696, (adr t.1 0)), (11, (k.arg 0)), (15, 2), (17, (ln t)), (673, t.1), (676, (adr t.1 (16 * (ln t)))), (681, (adr t.1 (16 * (ln t) + 204800))), (682, (adr t.1 (16 * (ln t) + 208896))), (679, (pre k G)), (683, G), (684, it)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.mapa (pc := 980) (v := (adr t.1 213040)) (v' := (adr (ld t.1) 213040)) h rfl rfl rfl rfl (mapaLead h (by omega)) ?_
  refine Go.arrive (pc := 981) (c := (ld t.1)) (o := 213040) (tx := 0) h rfl rfl (by first | rfl | omega) (.inr ⟨rfl, ld_ld _⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v787 => ?_
  refine Go.alu (pc := 982) (ns := [(adr t.1 0), 213112]) (w := (adr t.1 213112)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.wait (pc := 983) (o := 213112) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.fence (pc := 984) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 985) (ns := [(adr t.1 0), 213048]) (w := (adr t.1 213048)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.mapa (pc := 986) (v := (adr t.1 213048)) (v' := (adr (ld t.1) 213048)) h rfl rfl rfl rfl (mapaLead h (by omega)) ?_
  refine Go.arrive (pc := 987) (c := (ld t.1)) (o := 213048) (tx := 0) h rfl rfl (by first | rfl | omega) (.inr ⟨rfl, ld_ld _⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v792 => ?_
  refine Go.sel (b' := [(790, (adr t.1 213048)), (788, (adr t.1 213112)), (785, (adr t.1 213040)), (783, (adr t.1 213104)), (780, (adr t.1 213032)), (778, (adr t.1 213096)), (775, (adr t.1 213024)), (774, (adr t.1 (16 * (ln t) + 210944))), (771, (adr t.1 (4 * (ln t) + 211328))), (768, (adr t.1 (4 * (ln t) + 211200))), (765, (adr t.1 (4 * (ln t) + 211072))), (762, (adr t.1 (4 * (ln t) + 210944))), (760, (adr t.1 (16 * (ln t) + 206848))), (757, (adr t.1 (4 * (ln t) + 207232))), (754, (adr t.1 (4 * (ln t) + 207104))), (751, (adr t.1 (4 * (ln t) + 206976))), (748, (adr t.1 (4 * (ln t) + 206848))), (745, (adr t.1 213088)), (742, (adr t.1 213016)), (740, (adr t.1 213080)), (737, (adr t.1 213008)), (735, (adr t.1 213072)), (732, (adr t.1 213000)), (730, (adr t.1 213064)), (727, (adr t.1 212992)), (725, (adr t.1 (4 * (ln t) + 209280))), (722, (adr t.1 (4 * (ln t) + 209152))), (719, (adr t.1 (4 * (ln t) + 209024))), (716, (adr t.1 (4 * (ln t) + 208896))), (713, (adr t.1 (4 * (ln t) + 205184))), (710, (adr t.1 (4 * (ln t) + 205056))), (707, (adr t.1 (4 * (ln t) + 204928))), (704, (adr t.1 (4 * (ln t) + 204800))), (699, 10000000), (698, 0), (697, (adr t.1 213056)), (11, (k.arg 0)), (15, 2), (17, (ln t)), (673, t.1), (676, (adr t.1 (16 * (ln t)))), (681, (adr t.1 (16 * (ln t) + 204800))), (682, (adr t.1 (16 * (ln t) + 208896))), (679, (pre k G)), (683, G), (684, it)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem w2_quarter2 (h : Setup k d) {m : Nat} {G it : Nat} (hm : m = 6 + 2 * (4 * it + 2))
    (cont : Go k d t n 1017 (m + 2) 4 [(793, 1), (790, (adr t.1 213048)), (788, (adr t.1 213112)), (785, (adr t.1 213040)), (783, (adr t.1 213104)), (780, (adr t.1 213032)), (778, (adr t.1 213096)), (775, (adr t.1 213024)), (774, (adr t.1 (16 * (ln t) + 210944))), (771, (adr t.1 (4 * (ln t) + 211328))), (768, (adr t.1 (4 * (ln t) + 211200))), (765, (adr t.1 (4 * (ln t) + 211072))), (762, (adr t.1 (4 * (ln t) + 210944))), (760, (adr t.1 (16 * (ln t) + 206848))), (757, (adr t.1 (4 * (ln t) + 207232))), (754, (adr t.1 (4 * (ln t) + 207104))), (751, (adr t.1 (4 * (ln t) + 206976))), (748, (adr t.1 (4 * (ln t) + 206848))), (745, (adr t.1 213088)), (699, 10000000), (698, 0), (11, (k.arg 0)), (15, 2), (17, (ln t)), (673, t.1), (676, (adr t.1 (16 * (ln t)))), (681, (adr t.1 (16 * (ln t) + 204800))), (682, (adr t.1 (16 * (ln t) + 208896))), (679, (pre k G)), (683, G), (684, it)] F) :
    Go k d t (n + 29) 988 m 4 [(790, (adr t.1 213048)), (788, (adr t.1 213112)), (785, (adr t.1 213040)), (783, (adr t.1 213104)), (780, (adr t.1 213032)), (778, (adr t.1 213096)), (775, (adr t.1 213024)), (774, (adr t.1 (16 * (ln t) + 210944))), (771, (adr t.1 (4 * (ln t) + 211328))), (768, (adr t.1 (4 * (ln t) + 211200))), (765, (adr t.1 (4 * (ln t) + 211072))), (762, (adr t.1 (4 * (ln t) + 210944))), (760, (adr t.1 (16 * (ln t) + 206848))), (757, (adr t.1 (4 * (ln t) + 207232))), (754, (adr t.1 (4 * (ln t) + 207104))), (751, (adr t.1 (4 * (ln t) + 206976))), (748, (adr t.1 (4 * (ln t) + 206848))), (745, (adr t.1 213088)), (742, (adr t.1 213016)), (740, (adr t.1 213080)), (737, (adr t.1 213008)), (735, (adr t.1 213072)), (732, (adr t.1 213000)), (730, (adr t.1 213064)), (727, (adr t.1 212992)), (725, (adr t.1 (4 * (ln t) + 209280))), (722, (adr t.1 (4 * (ln t) + 209152))), (719, (adr t.1 (4 * (ln t) + 209024))), (716, (adr t.1 (4 * (ln t) + 208896))), (713, (adr t.1 (4 * (ln t) + 205184))), (710, (adr t.1 (4 * (ln t) + 205056))), (707, (adr t.1 (4 * (ln t) + 204928))), (704, (adr t.1 (4 * (ln t) + 204800))), (699, 10000000), (698, 0), (697, (adr t.1 213056)), (11, (k.arg 0)), (15, 2), (17, (ln t)), (673, t.1), (676, (adr t.1 (16 * (ln t)))), (681, (adr t.1 (16 * (ln t) + 204800))), (682, (adr t.1 (16 * (ln t) + 208896))), (679, (pre k G)), (683, G), (684, it)] (step2 t.1 (16 * it + 8) ++ (step2 t.1 (16 * it + 9) ++ (step2 t.1 (16 * it + 10) ++ (step2 t.1 (16 * it + 11) ++ F)))) := by
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  have e0 : (16 * it + 8) % 8 = 0 := by omega
  have e1 : (16 * it + 8) / 8 = 2 * it + 1 := by omega
  have e2 : (16 * it + 8) / 4 = 4 * it + 2 := by omega
  have e3 : (16 * it + 8 + 3) / 4 = 4 * it + 2 := by omega
  have e4 : (((16 * it + 8) % 4 = 0) = True) := eq_true (by omega)
  have e5 : (4 * it + 2) % 4 = 2 := by omega
  have e6 : (16 * it + 9) % 8 = 1 := by omega
  have e7 : (16 * it + 9) / 8 = 2 * it + 1 := by omega
  have e8 : (16 * it + 9) / 4 = 4 * it + 2 := by omega
  have e9 : (16 * it + 9 + 3) / 4 = 4 * it + 3 := by omega
  have e10 : (((16 * it + 9) % 4 = 0) = False) := eq_false (by omega)
  have e11 : (16 * it + 10) % 8 = 2 := by omega
  have e12 : (16 * it + 10) / 8 = 2 * it + 1 := by omega
  have e13 : (16 * it + 10) / 4 = 4 * it + 2 := by omega
  have e14 : (16 * it + 10 + 3) / 4 = 4 * it + 3 := by omega
  have e15 : (((16 * it + 10) % 4 = 0) = False) := eq_false (by omega)
  have e16 : (16 * it + 11) % 8 = 3 := by omega
  have e17 : (16 * it + 11) / 8 = 2 * it + 1 := by omega
  have e18 : (16 * it + 11) / 4 = 4 * it + 2 := by omega
  have e19 : (16 * it + 11 + 3) / 4 = 4 * it + 3 := by omega
  have e20 : (((16 * it + 11) % 4 = 0) = False) := eq_false (by omega)
  simp only [step2, pick, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, List.getD_cons_zero, List.getD_cons_succ, List.cons_append, List.nil_append, List.append_assoc, ↓reduceIte]
  refine Go.alu (pc := 988) (ns := [1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 989) (o := 213056) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.lds (pc := 990) (o := (4 * (ln t) + 204800)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) (by unfold smBytes; omega) (by simp only [sfaAt, sfbAt] <;> omega) fun v795 => ?_
  refine Go.lds (pc := 991) (o := (4 * (ln t) + 204928)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) (by unfold smBytes; omega) (by simp only [sfaAt, sfbAt] <;> omega) fun v796 => ?_
  refine Go.lds (pc := 992) (o := (4 * (ln t) + 205056)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) (by unfold smBytes; omega) (by simp only [sfaAt, sfbAt] <;> omega) fun v797 => ?_
  refine Go.lds (pc := 993) (o := (4 * (ln t) + 205184)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) (by unfold smBytes; omega) (by simp only [sfaAt, sfbAt] <;> omega) fun v798 => ?_
  refine Go.wbar (pc := 994) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.stv (pc := 995) (o := (16 * (ln t) + 204800)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl rfl rfl (by unfold smBytes; omega) (by simp only [sfaAt, sfbAt] <;> omega) ?_
  refine Go.lds (pc := 996) (o := (4 * (ln t) + 208896)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) (by unfold smBytes; omega) (by simp only [sfaAt, sfbAt] <;> omega) fun v799 => ?_
  refine Go.lds (pc := 997) (o := (4 * (ln t) + 209024)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) (by unfold smBytes; omega) (by simp only [sfaAt, sfbAt] <;> omega) fun v800 => ?_
  refine Go.lds (pc := 998) (o := (4 * (ln t) + 209152)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) (by unfold smBytes; omega) (by simp only [sfaAt, sfbAt] <;> omega) fun v801 => ?_
  refine Go.lds (pc := 999) (o := (4 * (ln t) + 209280)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) (by unfold smBytes; omega) (by simp only [sfaAt, sfbAt] <;> omega) fun v802 => ?_
  refine Go.wbar (pc := 1000) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.stv (pc := 1001) (o := (16 * (ln t) + 208896)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl rfl rfl (by unfold smBytes; omega) (by simp only [sfaAt, sfbAt] <;> omega) ?_
  refine Go.fence (pc := 1002) h rfl rfl (by first | rfl | omega) ?_
  refine Go.mapa (pc := 1003) (v := (adr t.1 212992)) (v' := (adr (ld t.1) 212992)) h rfl rfl rfl rfl (mapaLead h (by omega)) ?_
  refine Go.arrive (pc := 1004) (c := (ld t.1)) (o := 212992) (tx := 0) h rfl rfl (by first | rfl | omega) (.inr ⟨rfl, ld_ld _⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v804 => ?_
  refine Go.wait (pc := 1005) (o := 213064) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.fence (pc := 1006) h rfl rfl (by first | rfl | omega) ?_
  refine Go.mapa (pc := 1007) (v := (adr t.1 213000)) (v' := (adr (ld t.1) 213000)) h rfl rfl rfl rfl (mapaLead h (by omega)) ?_
  refine Go.arrive (pc := 1008) (c := (ld t.1)) (o := 213000) (tx := 0) h rfl rfl (by first | rfl | omega) (.inr ⟨rfl, ld_ld _⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v807 => ?_
  refine Go.wait (pc := 1009) (o := 213072) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.fence (pc := 1010) h rfl rfl (by first | rfl | omega) ?_
  refine Go.mapa (pc := 1011) (v := (adr t.1 213008)) (v' := (adr (ld t.1) 213008)) h rfl rfl rfl rfl (mapaLead h (by omega)) ?_
  refine Go.sel (b' := [(809, (adr (ld t.1) 213008)), (793, 1), (790, (adr t.1 213048)), (788, (adr t.1 213112)), (785, (adr t.1 213040)), (783, (adr t.1 213104)), (780, (adr t.1 213032)), (778, (adr t.1 213096)), (775, (adr t.1 213024)), (774, (adr t.1 (16 * (ln t) + 210944))), (771, (adr t.1 (4 * (ln t) + 211328))), (768, (adr t.1 (4 * (ln t) + 211200))), (765, (adr t.1 (4 * (ln t) + 211072))), (762, (adr t.1 (4 * (ln t) + 210944))), (760, (adr t.1 (16 * (ln t) + 206848))), (757, (adr t.1 (4 * (ln t) + 207232))), (754, (adr t.1 (4 * (ln t) + 207104))), (751, (adr t.1 (4 * (ln t) + 206976))), (748, (adr t.1 (4 * (ln t) + 206848))), (745, (adr t.1 213088)), (742, (adr t.1 213016)), (740, (adr t.1 213080)), (699, 10000000), (698, 0), (11, (k.arg 0)), (15, 2), (17, (ln t)), (673, t.1), (676, (adr t.1 (16 * (ln t)))), (681, (adr t.1 (16 * (ln t) + 204800))), (682, (adr t.1 (16 * (ln t) + 208896))), (679, (pre k G)), (683, G), (684, it)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.arrive (pc := 1012) (c := (ld t.1)) (o := 213008) (tx := 0) h rfl rfl (by first | rfl | omega) (.inr ⟨rfl, ld_ld _⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v810 => ?_
  refine Go.wait (pc := 1013) (o := 213080) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.fence (pc := 1014) h rfl rfl (by first | rfl | omega) ?_
  refine Go.mapa (pc := 1015) (v := (adr t.1 213016)) (v' := (adr (ld t.1) 213016)) h rfl rfl rfl rfl (mapaLead h (by omega)) ?_
  refine Go.arrive (pc := 1016) (c := (ld t.1)) (o := 213016) (tx := 0) h rfl rfl (by first | rfl | omega) (.inr ⟨rfl, ld_ld _⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v813 => ?_
  refine Go.sel (b' := [(793, 1), (790, (adr t.1 213048)), (788, (adr t.1 213112)), (785, (adr t.1 213040)), (783, (adr t.1 213104)), (780, (adr t.1 213032)), (778, (adr t.1 213096)), (775, (adr t.1 213024)), (774, (adr t.1 (16 * (ln t) + 210944))), (771, (adr t.1 (4 * (ln t) + 211328))), (768, (adr t.1 (4 * (ln t) + 211200))), (765, (adr t.1 (4 * (ln t) + 211072))), (762, (adr t.1 (4 * (ln t) + 210944))), (760, (adr t.1 (16 * (ln t) + 206848))), (757, (adr t.1 (4 * (ln t) + 207232))), (754, (adr t.1 (4 * (ln t) + 207104))), (751, (adr t.1 (4 * (ln t) + 206976))), (748, (adr t.1 (4 * (ln t) + 206848))), (745, (adr t.1 213088)), (699, 10000000), (698, 0), (11, (k.arg 0)), (15, 2), (17, (ln t)), (673, t.1), (676, (adr t.1 (16 * (ln t)))), (681, (adr t.1 (16 * (ln t) + 204800))), (682, (adr t.1 (16 * (ln t) + 208896))), (679, (pre k G)), (683, G), (684, it)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem w2_quarter3 (h : Setup k d) {m : Nat} {G it : Nat} (hm : m = 6 + 2 * (4 * it + 3))
    (cont : Go k d t n 1045 (m + 2) 4 [(11, (k.arg 0)), (15, 2), (17, (ln t)), (673, t.1), (676, (adr t.1 (16 * (ln t)))), (681, (adr t.1 (16 * (ln t) + 204800))), (682, (adr t.1 (16 * (ln t) + 208896))), (679, (pre k G)), (683, G), (684, it)] F) :
    Go k d t (n + 28) 1017 m 4 [(793, 1), (790, (adr t.1 213048)), (788, (adr t.1 213112)), (785, (adr t.1 213040)), (783, (adr t.1 213104)), (780, (adr t.1 213032)), (778, (adr t.1 213096)), (775, (adr t.1 213024)), (774, (adr t.1 (16 * (ln t) + 210944))), (771, (adr t.1 (4 * (ln t) + 211328))), (768, (adr t.1 (4 * (ln t) + 211200))), (765, (adr t.1 (4 * (ln t) + 211072))), (762, (adr t.1 (4 * (ln t) + 210944))), (760, (adr t.1 (16 * (ln t) + 206848))), (757, (adr t.1 (4 * (ln t) + 207232))), (754, (adr t.1 (4 * (ln t) + 207104))), (751, (adr t.1 (4 * (ln t) + 206976))), (748, (adr t.1 (4 * (ln t) + 206848))), (745, (adr t.1 213088)), (699, 10000000), (698, 0), (11, (k.arg 0)), (15, 2), (17, (ln t)), (673, t.1), (676, (adr t.1 (16 * (ln t)))), (681, (adr t.1 (16 * (ln t) + 204800))), (682, (adr t.1 (16 * (ln t) + 208896))), (679, (pre k G)), (683, G), (684, it)] (step2 t.1 (16 * it + 12) ++ (step2 t.1 (16 * it + 13) ++ (step2 t.1 (16 * it + 14) ++ (step2 t.1 (16 * it + 15) ++ F)))) := by
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  have e0 : (16 * it + 12) % 8 = 4 := by omega
  have e1 : (16 * it + 12) / 8 = 2 * it + 1 := by omega
  have e2 : (16 * it + 12) / 4 = 4 * it + 3 := by omega
  have e3 : (16 * it + 12 + 3) / 4 = 4 * it + 3 := by omega
  have e4 : (((16 * it + 12) % 4 = 0) = True) := eq_true (by omega)
  have e5 : (4 * it + 3) % 4 = 3 := by omega
  have e6 : (16 * it + 13) % 8 = 5 := by omega
  have e7 : (16 * it + 13) / 8 = 2 * it + 1 := by omega
  have e8 : (16 * it + 13) / 4 = 4 * it + 3 := by omega
  have e9 : (16 * it + 13 + 3) / 4 = 4 * it + 4 := by omega
  have e10 : (((16 * it + 13) % 4 = 0) = False) := eq_false (by omega)
  have e11 : (16 * it + 14) % 8 = 6 := by omega
  have e12 : (16 * it + 14) / 8 = 2 * it + 1 := by omega
  have e13 : (16 * it + 14) / 4 = 4 * it + 3 := by omega
  have e14 : (16 * it + 14 + 3) / 4 = 4 * it + 4 := by omega
  have e15 : (((16 * it + 14) % 4 = 0) = False) := eq_false (by omega)
  have e16 : (16 * it + 15) % 8 = 7 := by omega
  have e17 : (16 * it + 15) / 8 = 2 * it + 1 := by omega
  have e18 : (16 * it + 15) / 4 = 4 * it + 3 := by omega
  have e19 : (16 * it + 15 + 3) / 4 = 4 * it + 4 := by omega
  have e20 : (((16 * it + 15) % 4 = 0) = False) := eq_false (by omega)
  simp only [step2, pick, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, List.getD_cons_zero, List.getD_cons_succ, List.cons_append, List.nil_append, List.append_assoc, ↓reduceIte]
  refine Go.wait (pc := 1017) (o := 213088) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.lds (pc := 1018) (o := (4 * (ln t) + 206848)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) (by unfold smBytes; omega) (by simp only [sfaAt, sfbAt] <;> omega) fun v815 => ?_
  refine Go.lds (pc := 1019) (o := (4 * (ln t) + 206976)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) (by unfold smBytes; omega) (by simp only [sfaAt, sfbAt] <;> omega) fun v816 => ?_
  refine Go.lds (pc := 1020) (o := (4 * (ln t) + 207104)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) (by unfold smBytes; omega) (by simp only [sfaAt, sfbAt] <;> omega) fun v817 => ?_
  refine Go.lds (pc := 1021) (o := (4 * (ln t) + 207232)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) (by unfold smBytes; omega) (by simp only [sfaAt, sfbAt] <;> omega) fun v818 => ?_
  refine Go.wbar (pc := 1022) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.stv (pc := 1023) (o := (16 * (ln t) + 206848)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl rfl rfl (by unfold smBytes; omega) (by simp only [sfaAt, sfbAt] <;> omega) ?_
  refine Go.lds (pc := 1024) (o := (4 * (ln t) + 210944)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) (by unfold smBytes; omega) (by simp only [sfaAt, sfbAt] <;> omega) fun v819 => ?_
  refine Go.lds (pc := 1025) (o := (4 * (ln t) + 211072)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) (by unfold smBytes; omega) (by simp only [sfaAt, sfbAt] <;> omega) fun v820 => ?_
  refine Go.lds (pc := 1026) (o := (4 * (ln t) + 211200)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) (by unfold smBytes; omega) (by simp only [sfaAt, sfbAt] <;> omega) fun v821 => ?_
  refine Go.lds (pc := 1027) (o := (4 * (ln t) + 211328)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) (by unfold smBytes; omega) (by simp only [sfaAt, sfbAt] <;> omega) fun v822 => ?_
  refine Go.wbar (pc := 1028) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.stv (pc := 1029) (o := (16 * (ln t) + 210944)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl rfl rfl (by unfold smBytes; omega) (by simp only [sfaAt, sfbAt] <;> omega) ?_
  refine Go.fence (pc := 1030) h rfl rfl (by first | rfl | omega) ?_
  refine Go.mapa (pc := 1031) (v := (adr t.1 213024)) (v' := (adr (ld t.1) 213024)) h rfl rfl rfl rfl (mapaLead h (by omega)) ?_
  refine Go.arrive (pc := 1032) (c := (ld t.1)) (o := 213024) (tx := 0) h rfl rfl (by first | rfl | omega) (.inr ⟨rfl, ld_ld _⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v824 => ?_
  refine Go.wait (pc := 1033) (o := 213096) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.fence (pc := 1034) h rfl rfl (by first | rfl | omega) ?_
  refine Go.mapa (pc := 1035) (v := (adr t.1 213032)) (v' := (adr (ld t.1) 213032)) h rfl rfl rfl rfl (mapaLead h (by omega)) ?_
  refine Go.arrive (pc := 1036) (c := (ld t.1)) (o := 213032) (tx := 0) h rfl rfl (by first | rfl | omega) (.inr ⟨rfl, ld_ld _⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v827 => ?_
  refine Go.wait (pc := 1037) (o := 213104) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.fence (pc := 1038) h rfl rfl (by first | rfl | omega) ?_
  refine Go.mapa (pc := 1039) (v := (adr t.1 213040)) (v' := (adr (ld t.1) 213040)) h rfl rfl rfl rfl (mapaLead h (by omega)) ?_
  refine Go.arrive (pc := 1040) (c := (ld t.1)) (o := 213040) (tx := 0) h rfl rfl (by first | rfl | omega) (.inr ⟨rfl, ld_ld _⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v830 => ?_
  refine Go.sel (b' := [(793, 1), (790, (adr t.1 213048)), (788, (adr t.1 213112)), (699, 10000000), (698, 0), (11, (k.arg 0)), (15, 2), (17, (ln t)), (673, t.1), (676, (adr t.1 (16 * (ln t)))), (681, (adr t.1 (16 * (ln t) + 204800))), (682, (adr t.1 (16 * (ln t) + 208896))), (679, (pre k G)), (683, G), (684, it)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.wait (pc := 1041) (o := 213112) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.fence (pc := 1042) h rfl rfl (by first | rfl | omega) ?_
  refine Go.mapa (pc := 1043) (v := (adr t.1 213048)) (v' := (adr (ld t.1) 213048)) h rfl rfl rfl rfl (mapaLead h (by omega)) ?_
  refine Go.arrive (pc := 1044) (c := (ld t.1)) (o := 213048) (tx := 0) h rfl rfl (by first | rfl | omega) (.inr ⟨rfl, ld_ld _⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v833 => ?_
  refine Go.sel (b' := [(11, (k.arg 0)), (15, 2), (17, (ln t)), (673, t.1), (676, (adr t.1 (16 * (ln t)))), (681, (adr t.1 (16 * (ln t) + 204800))), (682, (adr t.1 (16 * (ln t) + 208896))), (679, (pre k G)), (683, G), (684, it)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

end
end Lachesis.MoeGemmSecond
