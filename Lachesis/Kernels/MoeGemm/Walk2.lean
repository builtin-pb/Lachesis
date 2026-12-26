import Kernels.MoeGemm.Walk

/-! # The warp that turns the scales

Written by `scripts/walk2.py`. -/

namespace Lachesis.MoeGemm
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {n : Nat} {F : List Entry}

theorem w2_head (h : Setup k d) {m : Nat} {i G it I : Nat} (hi : i = t.1.val + 148 * it) (hI : (I + 1) % 4294967296 = it) (hb : i < 2 ^ 30) {P : Nat} (hG : G < 32)
    (cont : Go k d t n 859 m 4 [(684, i), (682, it), (11, (k.arg 0)), (15, 2), (17, (ln t)), (675, t.1), (676, (16 * (ln t))), (679, 0), (680, P), (681, G), (678, (pre k G))] F) :
    Go k d t (n + 3) 856 m 4 [(11, (k.arg 0)), (15, 2), (17, (ln t)), (675, t.1), (676, (16 * (ln t))), (679, 0), (680, P), (677, I), (681, G), (678, (pre k G))] (F) := by
  have hA := arg_lt h; have hc := t.1.isLt
  refine Go.alu (pc := 856) (ns := [I, 1]) (w := it) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 857) (ns := [I, 148, t.1]) (w := (((I * 148 + t.1) % 4294967296))) (h.text t) rfl rfl rfl rfl rfl ((a_mad ..).trans rfl) ?_
  refine Go.alu (pc := 858) (ns := [(((I * 148 + t.1) % 4294967296)), 148]) (w := i) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.sel (b' := [(684, i), (682, it), (11, (k.arg 0)), (15, 2), (17, (ln t)), (675, t.1), (676, (16 * (ln t))), (679, 0), (680, P), (681, G), (678, (pre k G))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem w2_found (h : Setup k d) {m : Nat} {i G it I : Nat} (hi : i = t.1.val + 148 * it) (hI : (I + 1) % 4294967296 = it) (hb : i < 2 ^ 30) {P : Nat} (hG : G < 32) (hh : i < 32 * pre k (G + 1))
    (cont : Go k d t n 868 m 4 [(11, (k.arg 0)), (15, 2), (17, (ln t)), (675, t.1), (676, (16 * (ln t))), (679, 0), (680, P), (682, it), (681, G), (678, (pre k G))] F) :
    Go k d t (n + 9) 859 m 4 [(11, (k.arg 0)), (15, 2), (17, (ln t)), (675, t.1), (676, (16 * (ln t))), (679, 0), (680, P), (682, it), (684, i), (681, G), (678, (pre k G))] (F) := by
  have hA := arg_lt h; have hc := t.1.isLt
  have hp : pre k (G + 1) = pre k G + mbs k G := rfl; have hs := pre_small h (g := G + 1) (by omega); have hn := count_lt h (g := G) (by omega); have hm := roomM h
  refine Go.alu (pc := 859) (ns := [G, 4]) (w := (4 * G)) (h.text t) rfl rfl rfl rfl rfl ((a_wide (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 860) (ns := [(k.arg 0), (4 * G)]) (w := ((k.arg 0) + 4 * G)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.count (pc := 861) (g := G) h rfl rfl (dV rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.alu (pc := 862) (ns := [(MoeGemm.count k G), 127]) (w := ((MoeGemm.count k G) + 127)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 863) (ns := [((MoeGemm.count k G) + 127), 7]) (w := (mbs k G)) (h.text t) rfl rfl rfl rfl rfl ((a_shr_div (P := 128) (by decide)).trans (by unfold mbs; omega)) ?_
  refine Go.alu (pc := 864) (ns := [(mbs k G), (pre k G)]) (w := (pre k (G + 1))) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 865) (ns := [(pre k (G + 1)), 5]) (w := (32 * (pre k (G + 1)))) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 32) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 866) (ns := [i, (32 * (pre k (G + 1)))]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_geu ..).trans (ind_zero (by omega))) ?_
  refine Go.past (pc := 867) (h.text t) rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(11, (k.arg 0)), (15, 2), (17, (ln t)), (675, t.1), (676, (16 * (ln t))), (679, 0), (680, P), (682, it), (681, G), (678, (pre k G))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem w2_next (h : Setup k d) {m : Nat} {i G it I : Nat} (hi : i = t.1.val + 148 * it) (hI : (I + 1) % 4294967296 = it) (hb : i < 2 ^ 30) {P : Nat} (hG : G + 1 < 32) (hh : 32 * pre k (G + 1) ≤ i)
    (cont : Go k d t n 859 m 4 [(678, (pre k (G + 1))), (681, (G + 1)), (11, (k.arg 0)), (15, 2), (17, (ln t)), (675, t.1), (676, (16 * (ln t))), (679, 0), (680, P), (682, it), (684, i)] F) :
    Go k d t (n + 14) 859 m 4 [(11, (k.arg 0)), (15, 2), (17, (ln t)), (675, t.1), (676, (16 * (ln t))), (679, 0), (680, P), (682, it), (684, i), (681, G), (678, (pre k G))] (F) := by
  have hA := arg_lt h; have hc := t.1.isLt
  have hp : pre k (G + 1) = pre k G + mbs k G := rfl; have hs := pre_small h (g := G + 1) (by omega); have hn := count_lt h (g := G) (by omega); have hm := roomM h
  refine Go.alu (pc := 859) (ns := [G, 4]) (w := (4 * G)) (h.text t) rfl rfl rfl rfl rfl ((a_wide (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 860) (ns := [(k.arg 0), (4 * G)]) (w := ((k.arg 0) + 4 * G)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.count (pc := 861) (g := G) h rfl rfl (dV rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.alu (pc := 862) (ns := [(MoeGemm.count k G), 127]) (w := ((MoeGemm.count k G) + 127)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 863) (ns := [((MoeGemm.count k G) + 127), 7]) (w := (mbs k G)) (h.text t) rfl rfl rfl rfl rfl ((a_shr_div (P := 128) (by decide)).trans (by unfold mbs; omega)) ?_
  refine Go.alu (pc := 864) (ns := [(mbs k G), (pre k G)]) (w := (pre k (G + 1))) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 865) (ns := [(pre k (G + 1)), 5]) (w := (32 * (pre k (G + 1)))) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 32) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 866) (ns := [i, (32 * (pre k (G + 1)))]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_geu ..).trans (ind_one (by omega))) ?_
  refine Go.taken (pc := 867) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1459) (ns := [G, 1]) (w := (G + 1)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1460) (ns := [(G + 1), 32]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_eq ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 1461) (ns := [(pre k (G + 1))]) (w := (pre k (G + 1))) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1462) (h.text t) rfl rfl rfl rfl ?_
  refine Go.jump (pc := 1463) (h.text t) rfl rfl ?_
  refine Go.sel (b' := [(678, (pre k (G + 1))), (681, (G + 1)), (11, (k.arg 0)), (15, 2), (17, (ln t)), (675, t.1), (676, (16 * (ln t))), (679, 0), (680, P), (682, it), (684, i)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem w2_end (h : Setup k d) {m : Nat} {i it I : Nat} (hi : i = t.1.val + 148 * it) (hI : (I + 1) % 4294967296 = it) (hb : i < 2 ^ 30) {P : Nat} (hh : 32 * pre k 32 ≤ i)
    (cont : Go k d t n 1451 m 4 [(15, 2)] F) :
    Go k d t (n + 13) 859 m 4 [(11, (k.arg 0)), (15, 2), (17, (ln t)), (675, t.1), (676, (16 * (ln t))), (679, 0), (680, P), (682, it), (684, i), (681, 31), (678, (pre k 31))] (F) := by
  have hA := arg_lt h; have hc := t.1.isLt
  have hp : pre k (31 + 1) = pre k 31 + mbs k 31 := rfl; have hs := pre_small h (g := 31 + 1) (by omega); have hn := count_lt h (g := 31) (by omega); have hm := roomM h
  have h32 : pre k (31 + 1) = pre k 32 := rfl
  refine Go.alu (pc := 859) (ns := [31, 4]) (w := 124) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 860) (ns := [(k.arg 0), 124]) (w := ((k.arg 0) + 124)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.count (pc := 861) (g := 31) h rfl rfl (dV rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.alu (pc := 862) (ns := [(MoeGemm.count k 31), 127]) (w := ((MoeGemm.count k 31) + 127)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 863) (ns := [((MoeGemm.count k 31) + 127), 7]) (w := (mbs k 31)) (h.text t) rfl rfl rfl rfl rfl ((a_shr_div (P := 128) (by decide)).trans (by unfold mbs; omega)) ?_
  refine Go.alu (pc := 864) (ns := [(mbs k 31), (pre k 31)]) (w := (pre k 32)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 865) (ns := [(pre k 32), 5]) (w := (32 * (pre k 32))) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 32) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 866) (ns := [i, (32 * (pre k 32))]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_geu ..).trans (ind_one (by omega))) ?_
  refine Go.taken (pc := 867) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1459) (ns := [31, 1]) (w := 32) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1460) (ns := [32, 32]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_eq ..).trans (ind_one (by omega))) ?_
  refine Go.alu (pc := 1461) (ns := [(pre k 32)]) (w := (pre k 32)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1462) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(15, 2)]) ⟨rfl, trivial⟩ ?_
  exact cont

theorem w2_loop0 (h : Setup k d) {m : Nat} {G it a P : Nat} (ha : a < 7) (hP : P = (7 * it + a) % 2) (hm : m = 6 + 2 * (14 * it + 2 * a + 0))
    (cont : Go k d t n 965 (m + 2) 4 [(680, P), (679, 4), (693, (8 * a + 4)), (11, (k.arg 0)), (15, 2), (17, (ln t)), (675, t.1), (676, (16 * (ln t))), (678, (pre k G)), (681, G), (682, it)] F) :
    Go k d t (n + 96) 869 m 4 [(11, (k.arg 0)), (15, 2), (17, (ln t)), (675, t.1), (676, (16 * (ln t))), (678, (pre k G)), (681, G), (682, it), (679, 0), (680, P), (693, (8 * a))] (step2 t.1 (56 * it + 8 * a + 0) ++ (step2 t.1 (56 * it + 8 * a + 1) ++ (step2 t.1 (56 * it + 8 * a + 2) ++ (step2 t.1 (56 * it + 8 * a + 3) ++ F)))) := by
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
  refine Go.alu (pc := 869) (ns := [0, 3]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 870) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 871) (ns := [(adr t.1 0), 0]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 872) (ns := [(adr t.1 0), 213056]) (w := (adr t.1 213056)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 873) (ns := [10000000]) (w := 10000000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 874) (o := 213056) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.alu (pc := 875) (ns := [0, 504, (adr t.1 0)]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl (sMad (by omega) (by omega)) ?_
  refine Go.alu (pc := 876) (ns := [(ln t), 2]) (w := (4 * (ln t))) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 4) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 877) (ns := [(adr t.1 0), (4 * (ln t))]) (w := (adr t.1 (4 * (ln t)))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 878) (ns := [(adr t.1 (4 * (ln t))), 204800]) (w := (adr t.1 (4 * (ln t) + 204800))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 879) (ns := [(adr t.1 (4 * (ln t) + 204800))]) (w := (adr t.1 (4 * (ln t) + 204800))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.lds (pc := 880) (o := (4 * (ln t) + 204800)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) (by unfold smBytes; omega) (by simp only [sfaAt, sfbAt] <;> omega) fun v705 => ?_
  refine Go.alu (pc := 881) (ns := [(adr t.1 (4 * (ln t))), 204928]) (w := (adr t.1 (4 * (ln t) + 204928))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 882) (ns := [(adr t.1 (4 * (ln t) + 204928))]) (w := (adr t.1 (4 * (ln t) + 204928))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.lds (pc := 883) (o := (4 * (ln t) + 204928)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) (by unfold smBytes; omega) (by simp only [sfaAt, sfbAt] <;> omega) fun v708 => ?_
  refine Go.alu (pc := 884) (ns := [(adr t.1 (4 * (ln t))), 205056]) (w := (adr t.1 (4 * (ln t) + 205056))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 885) (ns := [(adr t.1 (4 * (ln t) + 205056))]) (w := (adr t.1 (4 * (ln t) + 205056))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.lds (pc := 886) (o := (4 * (ln t) + 205056)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) (by unfold smBytes; omega) (by simp only [sfaAt, sfbAt] <;> omega) fun v711 => ?_
  refine Go.alu (pc := 887) (ns := [(adr t.1 (4 * (ln t))), 205184]) (w := (adr t.1 (4 * (ln t) + 205184))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 888) (ns := [(adr t.1 (4 * (ln t) + 205184))]) (w := (adr t.1 (4 * (ln t) + 205184))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.lds (pc := 889) (o := (4 * (ln t) + 205184)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) (by unfold smBytes; omega) (by simp only [sfaAt, sfbAt] <;> omega) fun v714 => ?_
  refine Go.wbar (pc := 890) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.alu (pc := 891) (ns := [(adr t.1 0), (16 * (ln t))]) (w := (adr t.1 (16 * (ln t)))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 892) (ns := [(adr t.1 (16 * (ln t))), 204800]) (w := (adr t.1 (16 * (ln t) + 204800))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.sel (b' := [(716, (adr t.1 (16 * (ln t) + 204800))), (715, (adr t.1 (16 * (ln t)))), (714, v714), (711, v711), (708, v708), (705, v705), (702, (adr t.1 (4 * (ln t)))), (698, 10000000), (696, (adr t.1 0)), (695, (adr t.1 0)), (11, (k.arg 0)), (15, 2), (17, (ln t)), (675, t.1), (676, (16 * (ln t))), (678, (pre k G)), (681, G), (682, it), (679, 0), (680, P), (693, (8 * a))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 893) (ns := [(adr t.1 (16 * (ln t) + 204800))]) (w := (adr t.1 (16 * (ln t) + 204800))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.stv (pc := 894) (o := (16 * (ln t) + 204800)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl rfl rfl (by unfold smBytes; omega) (by simp only [sfaAt, sfbAt] <;> omega) ?_
  refine Go.alu (pc := 895) (ns := [(adr t.1 (4 * (ln t))), 208896]) (w := (adr t.1 (4 * (ln t) + 208896))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 896) (ns := [(adr t.1 (4 * (ln t) + 208896))]) (w := (adr t.1 (4 * (ln t) + 208896))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.lds (pc := 897) (o := (4 * (ln t) + 208896)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) (by unfold smBytes; omega) (by simp only [sfaAt, sfbAt] <;> omega) fun v720 => ?_
  refine Go.alu (pc := 898) (ns := [(adr t.1 (4 * (ln t))), 209024]) (w := (adr t.1 (4 * (ln t) + 209024))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 899) (ns := [(adr t.1 (4 * (ln t) + 209024))]) (w := (adr t.1 (4 * (ln t) + 209024))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.lds (pc := 900) (o := (4 * (ln t) + 209024)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) (by unfold smBytes; omega) (by simp only [sfaAt, sfbAt] <;> omega) fun v723 => ?_
  refine Go.alu (pc := 901) (ns := [(adr t.1 (4 * (ln t))), 209152]) (w := (adr t.1 (4 * (ln t) + 209152))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 902) (ns := [(adr t.1 (4 * (ln t) + 209152))]) (w := (adr t.1 (4 * (ln t) + 209152))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.lds (pc := 903) (o := (4 * (ln t) + 209152)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) (by unfold smBytes; omega) (by simp only [sfaAt, sfbAt] <;> omega) fun v726 => ?_
  refine Go.alu (pc := 904) (ns := [(adr t.1 (4 * (ln t))), 209280]) (w := (adr t.1 (4 * (ln t) + 209280))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 905) (ns := [(adr t.1 (4 * (ln t) + 209280))]) (w := (adr t.1 (4 * (ln t) + 209280))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.lds (pc := 906) (o := (4 * (ln t) + 209280)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) (by unfold smBytes; omega) (by simp only [sfaAt, sfbAt] <;> omega) fun v729 => ?_
  refine Go.wbar (pc := 907) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.alu (pc := 908) (ns := [(adr t.1 (16 * (ln t))), 208896]) (w := (adr t.1 (16 * (ln t) + 208896))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 909) (ns := [(adr t.1 (16 * (ln t) + 208896))]) (w := (adr t.1 (16 * (ln t) + 208896))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.stv (pc := 910) (o := (16 * (ln t) + 208896)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl rfl rfl (by unfold smBytes; omega) (by simp only [sfaAt, sfbAt] <;> omega) ?_
  refine Go.fence (pc := 911) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 912) (ns := [(adr t.1 0), 212992]) (w := (adr t.1 212992)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 913) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 914) (v := (adr t.1 212992)) (v' := (adr (ld t.1) 212992)) h rfl rfl rfl rfl (mapaLead h (by omega)) ?_
  refine Go.arrive (pc := 915) (c := (ld t.1)) (o := 212992) (tx := 0) h rfl rfl (by first | rfl | omega) (.inr ⟨rfl, ld_ld _⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v735 => ?_
  refine Go.alu (pc := 916) (ns := [0, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(736, 0), (733, 0), (698, 10000000), (695, (adr t.1 0)), (11, (k.arg 0)), (15, 2), (17, (ln t)), (675, t.1), (676, (16 * (ln t))), (678, (pre k G)), (681, G), (682, it), (679, 0), (680, P), (693, (8 * a))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 917) (ns := [0, 1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 918) (ns := [0, 1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 919) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 920) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 921) (ns := [P, 0]) (w := P) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.alu (pc := 922) (ns := [1, 3]) (w := 8) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 923) (ns := [(adr t.1 0), 8]) (w := (adr t.1 8)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 924) (ns := [(adr t.1 8), 213056]) (w := (adr t.1 213064)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.wait (pc := 925) (o := 213064) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.fence (pc := 926) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 927) (ns := [(adr t.1 8), 212992]) (w := (adr t.1 213000)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.mapa (pc := 928) (v := (adr t.1 213000)) (v' := (adr (ld t.1) 213000)) h rfl rfl rfl rfl (mapaLead h (by omega)) ?_
  refine Go.arrive (pc := 929) (c := (ld t.1)) (o := 213000) (tx := 0) h rfl rfl (by first | rfl | omega) (.inr ⟨rfl, ld_ld _⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v748 => ?_
  refine Go.alu (pc := 930) (ns := [1, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 931) (ns := [1, 1]) (w := 2) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 932) (ns := [0, 2, 0]) (w := 2) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 933) (ns := [2, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 934) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 935) (ns := [P, 0]) (w := P) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.alu (pc := 936) (ns := [2, 3]) (w := 16) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 937) (ns := [(adr t.1 0), 16]) (w := (adr t.1 16)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 938) (ns := [(adr t.1 16), 213056]) (w := (adr t.1 213072)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.wait (pc := 939) (o := 213072) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.fence (pc := 940) h rfl rfl (by first | rfl | omega) ?_
  refine Go.sel (b' := [(756, (adr t.1 16)), (754, P), (751, 2), (733, 0), (698, 10000000), (695, (adr t.1 0)), (11, (k.arg 0)), (15, 2), (17, (ln t)), (675, t.1), (676, (16 * (ln t))), (678, (pre k G)), (681, G), (682, it), (693, (8 * a))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 941) (ns := [(adr t.1 16), 212992]) (w := (adr t.1 213008)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.mapa (pc := 942) (v := (adr t.1 213008)) (v' := (adr (ld t.1) 213008)) h rfl rfl rfl rfl (mapaLead h (by omega)) ?_
  refine Go.arrive (pc := 943) (c := (ld t.1)) (o := 213008) (tx := 0) h rfl rfl (by first | rfl | omega) (.inr ⟨rfl, ld_ld _⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v761 => ?_
  refine Go.alu (pc := 944) (ns := [2, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 945) (ns := [2, 1]) (w := 3) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 946) (ns := [0, 3, 0]) (w := 3) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 947) (ns := [3, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 948) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 949) (ns := [P, 0]) (w := P) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.alu (pc := 950) (ns := [3, 3]) (w := 24) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 951) (ns := [(adr t.1 0), 24]) (w := (adr t.1 24)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 952) (ns := [(adr t.1 24), 213056]) (w := (adr t.1 213080)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.wait (pc := 953) (o := 213080) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.fence (pc := 954) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 955) (ns := [(adr t.1 24), 212992]) (w := (adr t.1 213016)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.mapa (pc := 956) (v := (adr t.1 213016)) (v' := (adr (ld t.1) 213016)) h rfl rfl rfl rfl (mapaLead h (by omega)) ?_
  refine Go.arrive (pc := 957) (c := (ld t.1)) (o := 213016) (tx := 0) h rfl rfl (by first | rfl | omega) (.inr ⟨rfl, ld_ld _⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v774 => ?_
  refine Go.alu (pc := 958) (ns := [(8 * a), 4]) (w := (8 * a + 4)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 959) (ns := [3, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 960) (ns := [3, 1]) (w := 4) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 961) (ns := [0, 4, 0]) (w := 4) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 962) (ns := [4, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 963) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 964) (ns := [P, 0]) (w := P) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.sel (b' := [(680, P), (679, 4), (693, (8 * a + 4)), (11, (k.arg 0)), (15, 2), (17, (ln t)), (675, t.1), (676, (16 * (ln t))), (678, (pre k G)), (681, G), (682, it)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem w2_loop4 (h : Setup k d) {m : Nat} {G it a P : Nat} (ha : a < 7) (hP : P = (7 * it + a) % 2) (hm : m = 6 + 2 * (14 * it + 2 * a + 1))
    (cont : Go k d t n 965 (m + 2) 4 [(680, (1 - P)), (679, 0), (693, (8 * a + 8)), (11, (k.arg 0)), (15, 2), (17, (ln t)), (675, t.1), (676, (16 * (ln t))), (678, (pre k G)), (681, G), (682, it)] F) :
    Go k d t (n + 96) 869 m 4 [(11, (k.arg 0)), (15, 2), (17, (ln t)), (675, t.1), (676, (16 * (ln t))), (678, (pre k G)), (681, G), (682, it), (679, 4), (680, P), (693, (8 * a + 4))] (step2 t.1 (56 * it + 8 * a + 4) ++ (step2 t.1 (56 * it + 8 * a + 5) ++ (step2 t.1 (56 * it + 8 * a + 6) ++ (step2 t.1 (56 * it + 8 * a + 7) ++ F)))) := by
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
  refine Go.alu (pc := 869) (ns := [4, 3]) (w := 32) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 870) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 871) (ns := [(adr t.1 0), 32]) (w := (adr t.1 32)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 872) (ns := [(adr t.1 32), 213056]) (w := (adr t.1 213088)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 873) (ns := [10000000]) (w := 10000000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 874) (o := 213088) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.alu (pc := 875) (ns := [4, 504, (adr t.1 32)]) (w := (adr t.1 2048)) (h.text t) rfl rfl rfl rfl rfl (sMad (by omega) (by omega)) ?_
  refine Go.alu (pc := 876) (ns := [(ln t), 2]) (w := (4 * (ln t))) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 4) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 877) (ns := [(adr t.1 2048), (4 * (ln t))]) (w := (adr t.1 (4 * (ln t) + 2048))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 878) (ns := [(adr t.1 (4 * (ln t) + 2048)), 204800]) (w := (adr t.1 (4 * (ln t) + 206848))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 879) (ns := [(adr t.1 (4 * (ln t) + 206848))]) (w := (adr t.1 (4 * (ln t) + 206848))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.lds (pc := 880) (o := (4 * (ln t) + 206848)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) (by unfold smBytes; omega) (by simp only [sfaAt, sfbAt] <;> omega) fun v705 => ?_
  refine Go.alu (pc := 881) (ns := [(adr t.1 (4 * (ln t) + 2048)), 204928]) (w := (adr t.1 (4 * (ln t) + 206976))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 882) (ns := [(adr t.1 (4 * (ln t) + 206976))]) (w := (adr t.1 (4 * (ln t) + 206976))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.lds (pc := 883) (o := (4 * (ln t) + 206976)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) (by unfold smBytes; omega) (by simp only [sfaAt, sfbAt] <;> omega) fun v708 => ?_
  refine Go.alu (pc := 884) (ns := [(adr t.1 (4 * (ln t) + 2048)), 205056]) (w := (adr t.1 (4 * (ln t) + 207104))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 885) (ns := [(adr t.1 (4 * (ln t) + 207104))]) (w := (adr t.1 (4 * (ln t) + 207104))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.lds (pc := 886) (o := (4 * (ln t) + 207104)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) (by unfold smBytes; omega) (by simp only [sfaAt, sfbAt] <;> omega) fun v711 => ?_
  refine Go.alu (pc := 887) (ns := [(adr t.1 (4 * (ln t) + 2048)), 205184]) (w := (adr t.1 (4 * (ln t) + 207232))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 888) (ns := [(adr t.1 (4 * (ln t) + 207232))]) (w := (adr t.1 (4 * (ln t) + 207232))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.lds (pc := 889) (o := (4 * (ln t) + 207232)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) (by unfold smBytes; omega) (by simp only [sfaAt, sfbAt] <;> omega) fun v714 => ?_
  refine Go.wbar (pc := 890) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.alu (pc := 891) (ns := [(adr t.1 2048), (16 * (ln t))]) (w := (adr t.1 (16 * (ln t) + 2048))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 892) (ns := [(adr t.1 (16 * (ln t) + 2048)), 204800]) (w := (adr t.1 (16 * (ln t) + 206848))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.sel (b' := [(716, (adr t.1 (16 * (ln t) + 206848))), (715, (adr t.1 (16 * (ln t) + 2048))), (714, v714), (711, v711), (708, v708), (705, v705), (702, (adr t.1 (4 * (ln t) + 2048))), (698, 10000000), (696, (adr t.1 32)), (695, (adr t.1 0)), (11, (k.arg 0)), (15, 2), (17, (ln t)), (675, t.1), (676, (16 * (ln t))), (678, (pre k G)), (681, G), (682, it), (679, 4), (680, P), (693, (8 * a + 4))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 893) (ns := [(adr t.1 (16 * (ln t) + 206848))]) (w := (adr t.1 (16 * (ln t) + 206848))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.stv (pc := 894) (o := (16 * (ln t) + 206848)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl rfl rfl (by unfold smBytes; omega) (by simp only [sfaAt, sfbAt] <;> omega) ?_
  refine Go.alu (pc := 895) (ns := [(adr t.1 (4 * (ln t) + 2048)), 208896]) (w := (adr t.1 (4 * (ln t) + 210944))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 896) (ns := [(adr t.1 (4 * (ln t) + 210944))]) (w := (adr t.1 (4 * (ln t) + 210944))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.lds (pc := 897) (o := (4 * (ln t) + 210944)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) (by unfold smBytes; omega) (by simp only [sfaAt, sfbAt] <;> omega) fun v720 => ?_
  refine Go.alu (pc := 898) (ns := [(adr t.1 (4 * (ln t) + 2048)), 209024]) (w := (adr t.1 (4 * (ln t) + 211072))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 899) (ns := [(adr t.1 (4 * (ln t) + 211072))]) (w := (adr t.1 (4 * (ln t) + 211072))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.lds (pc := 900) (o := (4 * (ln t) + 211072)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) (by unfold smBytes; omega) (by simp only [sfaAt, sfbAt] <;> omega) fun v723 => ?_
  refine Go.alu (pc := 901) (ns := [(adr t.1 (4 * (ln t) + 2048)), 209152]) (w := (adr t.1 (4 * (ln t) + 211200))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 902) (ns := [(adr t.1 (4 * (ln t) + 211200))]) (w := (adr t.1 (4 * (ln t) + 211200))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.lds (pc := 903) (o := (4 * (ln t) + 211200)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) (by unfold smBytes; omega) (by simp only [sfaAt, sfbAt] <;> omega) fun v726 => ?_
  refine Go.alu (pc := 904) (ns := [(adr t.1 (4 * (ln t) + 2048)), 209280]) (w := (adr t.1 (4 * (ln t) + 211328))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 905) (ns := [(adr t.1 (4 * (ln t) + 211328))]) (w := (adr t.1 (4 * (ln t) + 211328))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.lds (pc := 906) (o := (4 * (ln t) + 211328)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) (by unfold smBytes; omega) (by simp only [sfaAt, sfbAt] <;> omega) fun v729 => ?_
  refine Go.wbar (pc := 907) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.alu (pc := 908) (ns := [(adr t.1 (16 * (ln t) + 2048)), 208896]) (w := (adr t.1 (16 * (ln t) + 210944))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 909) (ns := [(adr t.1 (16 * (ln t) + 210944))]) (w := (adr t.1 (16 * (ln t) + 210944))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.stv (pc := 910) (o := (16 * (ln t) + 210944)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl rfl rfl (by unfold smBytes; omega) (by simp only [sfaAt, sfbAt] <;> omega) ?_
  refine Go.fence (pc := 911) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 912) (ns := [(adr t.1 32), 212992]) (w := (adr t.1 213024)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 913) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 914) (v := (adr t.1 213024)) (v' := (adr (ld t.1) 213024)) h rfl rfl rfl rfl (mapaLead h (by omega)) ?_
  refine Go.arrive (pc := 915) (c := (ld t.1)) (o := 213024) (tx := 0) h rfl rfl (by first | rfl | omega) (.inr ⟨rfl, ld_ld _⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v735 => ?_
  refine Go.alu (pc := 916) (ns := [4, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(736, 0), (733, 0), (698, 10000000), (695, (adr t.1 0)), (11, (k.arg 0)), (15, 2), (17, (ln t)), (675, t.1), (676, (16 * (ln t))), (678, (pre k G)), (681, G), (682, it), (679, 4), (680, P), (693, (8 * a + 4))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 917) (ns := [4, 1]) (w := 5) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 918) (ns := [0, 5, 0]) (w := 5) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 919) (ns := [5, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 920) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 921) (ns := [P, 0]) (w := P) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.alu (pc := 922) (ns := [5, 3]) (w := 40) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 923) (ns := [(adr t.1 0), 40]) (w := (adr t.1 40)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 924) (ns := [(adr t.1 40), 213056]) (w := (adr t.1 213096)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.wait (pc := 925) (o := 213096) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.fence (pc := 926) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 927) (ns := [(adr t.1 40), 212992]) (w := (adr t.1 213032)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.mapa (pc := 928) (v := (adr t.1 213032)) (v' := (adr (ld t.1) 213032)) h rfl rfl rfl rfl (mapaLead h (by omega)) ?_
  refine Go.arrive (pc := 929) (c := (ld t.1)) (o := 213032) (tx := 0) h rfl rfl (by first | rfl | omega) (.inr ⟨rfl, ld_ld _⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v748 => ?_
  refine Go.alu (pc := 930) (ns := [5, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 931) (ns := [5, 1]) (w := 6) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 932) (ns := [0, 6, 0]) (w := 6) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 933) (ns := [6, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 934) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 935) (ns := [P, 0]) (w := P) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.alu (pc := 936) (ns := [6, 3]) (w := 48) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 937) (ns := [(adr t.1 0), 48]) (w := (adr t.1 48)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 938) (ns := [(adr t.1 48), 213056]) (w := (adr t.1 213104)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.wait (pc := 939) (o := 213104) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.fence (pc := 940) h rfl rfl (by first | rfl | omega) ?_
  refine Go.sel (b' := [(756, (adr t.1 48)), (754, P), (751, 6), (733, 0), (698, 10000000), (695, (adr t.1 0)), (11, (k.arg 0)), (15, 2), (17, (ln t)), (675, t.1), (676, (16 * (ln t))), (678, (pre k G)), (681, G), (682, it), (693, (8 * a + 4))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 941) (ns := [(adr t.1 48), 212992]) (w := (adr t.1 213040)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.mapa (pc := 942) (v := (adr t.1 213040)) (v' := (adr (ld t.1) 213040)) h rfl rfl rfl rfl (mapaLead h (by omega)) ?_
  refine Go.arrive (pc := 943) (c := (ld t.1)) (o := 213040) (tx := 0) h rfl rfl (by first | rfl | omega) (.inr ⟨rfl, ld_ld _⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v761 => ?_
  refine Go.alu (pc := 944) (ns := [6, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 945) (ns := [6, 1]) (w := 7) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 946) (ns := [0, 7, 0]) (w := 7) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 947) (ns := [7, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 948) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 949) (ns := [P, 0]) (w := P) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.alu (pc := 950) (ns := [7, 3]) (w := 56) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 951) (ns := [(adr t.1 0), 56]) (w := (adr t.1 56)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 952) (ns := [(adr t.1 56), 213056]) (w := (adr t.1 213112)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.wait (pc := 953) (o := 213112) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.fence (pc := 954) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 955) (ns := [(adr t.1 56), 212992]) (w := (adr t.1 213048)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.mapa (pc := 956) (v := (adr t.1 213048)) (v' := (adr (ld t.1) 213048)) h rfl rfl rfl rfl (mapaLead h (by omega)) ?_
  refine Go.arrive (pc := 957) (c := (ld t.1)) (o := 213048) (tx := 0) h rfl rfl (by first | rfl | omega) (.inr ⟨rfl, ld_ld _⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v774 => ?_
  refine Go.alu (pc := 958) (ns := [(8 * a + 4), 4]) (w := (8 * a + 8)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 959) (ns := [7, 7]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 960) (ns := [7, 1]) (w := 8) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 961) (ns := [0, 8, 1]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 962) (ns := [0, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 963) (ns := [1, 0, 1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 964) (ns := [P, 1]) (w := (1 - P)) (h.text t) rfl rfl rfl rfl rfl ((a_flip (by omega) (by decide)).trans (by omega)) ?_
  refine Go.sel (b' := [(680, (1 - P)), (679, 0), (693, (8 * a + 8)), (11, (k.arg 0)), (15, 2), (17, (ln t)), (675, t.1), (676, (16 * (ln t))), (678, (pre k G)), (681, G), (682, it)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem w2_again (h : Setup k d) {m : Nat} {G it s P v : Nat} (hv : v < 56)
    (cont : Go k d t n 869 m 4 [(11, (k.arg 0)), (15, 2), (17, (ln t)), (675, t.1), (676, (16 * (ln t))), (678, (pre k G)), (681, G), (682, it), (679, s), (680, P), (693, v)] F) :
    Go k d t (n + 3) 965 m 4 [(11, (k.arg 0)), (15, 2), (17, (ln t)), (675, t.1), (676, (16 * (ln t))), (678, (pre k G)), (681, G), (682, it), (679, s), (680, P), (693, v)] (F) := by
  refine Go.alu (pc := 965) (ns := [v, 56]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_eq ..).trans (ind_zero (by omega))) ?_
  refine Go.past (pc := 966) (h.text t) rfl rfl rfl rfl ?_
  refine Go.jump (pc := 967) (h.text t) rfl rfl ?_
  refine Go.sel (b' := [(11, (k.arg 0)), (15, 2), (17, (ln t)), (675, t.1), (676, (16 * (ln t))), (678, (pre k G)), (681, G), (682, it), (679, s), (680, P), (693, v)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem w2_leave (h : Setup k d) {m : Nat} {G it s P v : Nat} (hv : v = 56)
    (cont : Go k d t n 856 m 4 [(677, it), (11, (k.arg 0)), (15, 2), (17, (ln t)), (675, t.1), (676, (16 * (ln t))), (678, (pre k G)), (681, G), (679, s), (680, P)] F) :
    Go k d t (n + 4) 965 m 4 [(11, (k.arg 0)), (15, 2), (17, (ln t)), (675, t.1), (676, (16 * (ln t))), (678, (pre k G)), (681, G), (682, it), (679, s), (680, P), (693, v)] (F) := by
  refine Go.alu (pc := 965) (ns := [v, 56]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_eq ..).trans (ind_one (by omega))) ?_
  refine Go.taken (pc := 966) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 968) (ns := [it]) (w := it) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.jump (pc := 969) (h.text t) rfl rfl ?_
  refine Go.sel (b' := [(677, it), (11, (k.arg 0)), (15, 2), (17, (ln t)), (675, t.1), (676, (16 * (ln t))), (678, (pre k G)), (681, G), (679, s), (680, P)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem w2_place (h : Setup k d) {m : Nat} {G it P : Nat}
    (cont : Go k d t n 869 m 4 [(693, 0), (11, (k.arg 0)), (15, 2), (17, (ln t)), (675, t.1), (676, (16 * (ln t))), (678, (pre k G)), (681, G), (682, it), (679, 0), (680, P)] F) :
    Go k d t (n + 1) 868 m 4 [(11, (k.arg 0)), (15, 2), (17, (ln t)), (675, t.1), (676, (16 * (ln t))), (678, (pre k G)), (681, G), (682, it), (679, 0), (680, P)] (F) := by
  refine Go.alu (pc := 868) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(693, 0), (11, (k.arg 0)), (15, 2), (17, (ln t)), (675, t.1), (676, (16 * (ln t))), (678, (pre k G)), (681, G), (682, it), (679, 0), (680, P)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

end
end Lachesis.MoeGemm
