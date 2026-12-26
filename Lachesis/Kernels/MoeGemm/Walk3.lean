import Kernels.MoeGemm.Walk

/-! # The warps that store: their tiles

Written by `scripts/walk3.py`. -/

namespace Lachesis.MoeGemm
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {n : Nat} {F : List Entry}

theorem w3_head (h : Setup k d) {m : Nat} {i G it I : Nat} (hi : i = t.1.val + 148 * it) (hI : (I + 1) % 4294967296 = it) (hb : i < 2 ^ 30) {w : Nat} (hG : G < 32)
    (cont : Go k d t n 1016 m 4 [(822, (pre k G)), (821, 32), (820, 1), (818, i), (816, it), (5, (k.arg 1)), (11, (k.arg 0)), (15, w), (18, (w - 4)), (785, t.1), (786, (2097152 * (w - 4))), (800, 4398049132544), (806, (adr t.1 (rowAt w (ln t)))), (808, (adr t.1 ((rowAt w (ln t)) + 1024))), (810, (adr t.1 ((rowAt w (ln t)) + 4096))), (812, (adr t.1 ((rowAt w (ln t)) + 5120))), (813, G)] F) :
    Go k d t (n + 8) 1008 m 4 [(5, (k.arg 1)), (11, (k.arg 0)), (15, w), (18, (w - 4)), (785, t.1), (786, (2097152 * (w - 4))), (800, 4398049132544), (806, (adr t.1 (rowAt w (ln t)))), (808, (adr t.1 ((rowAt w (ln t)) + 1024))), (810, (adr t.1 ((rowAt w (ln t)) + 4096))), (812, (adr t.1 ((rowAt w (ln t)) + 5120))), (814, I), (813, G), (815, (pre k G))] (F) := by
  have hA := arg_lt h; have hc := t.1.isLt
  refine Go.alu (pc := 1008) (ns := [I, 1]) (w := it) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1009) (ns := [I, 148, t.1]) (w := (((I * 148 + t.1) % 4294967296))) (h.text t) rfl rfl rfl rfl rfl ((a_mad ..).trans rfl) ?_
  refine Go.alu (pc := 1010) (ns := [(((I * 148 + t.1) % 4294967296)), 148]) (w := i) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1011) (ns := [G, 32]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_eq ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 1012) (ns := [1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1013) (ns := [32]) (w := 32) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1014) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1015) (ns := [(pre k G)]) (w := (pre k G)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(822, (pre k G)), (821, 32), (820, 1), (818, i), (816, it), (5, (k.arg 1)), (11, (k.arg 0)), (15, w), (18, (w - 4)), (785, t.1), (786, (2097152 * (w - 4))), (800, 4398049132544), (806, (adr t.1 (rowAt w (ln t)))), (808, (adr t.1 ((rowAt w (ln t)) + 1024))), (810, (adr t.1 ((rowAt w (ln t)) + 4096))), (812, (adr t.1 ((rowAt w (ln t)) + 5120))), (813, G)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem w3_out (h : Setup k d) {m : Nat} {i it I : Nat} (hi : i = t.1.val + 148 * it) (hI : (I + 1) % 4294967296 = it) (hb : i < 2 ^ 30) {w : Nat}
    (cont : Go k d t n 1451 m 4 [(15, w)] F) :
    Go k d t (n + 8) 1008 m 4 [(5, (k.arg 1)), (11, (k.arg 0)), (15, w), (18, (w - 4)), (785, t.1), (786, (2097152 * (w - 4))), (800, 4398049132544), (806, (adr t.1 (rowAt w (ln t)))), (808, (adr t.1 ((rowAt w (ln t)) + 1024))), (810, (adr t.1 ((rowAt w (ln t)) + 4096))), (812, (adr t.1 ((rowAt w (ln t)) + 5120))), (814, I), (813, 32), (815, (pre k 32))] (F) := by
  have hA := arg_lt h; have hc := t.1.isLt
  refine Go.alu (pc := 1008) (ns := [I, 1]) (w := it) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1009) (ns := [I, 148, t.1]) (w := (((I * 148 + t.1) % 4294967296))) (h.text t) rfl rfl rfl rfl rfl ((a_mad ..).trans rfl) ?_
  refine Go.alu (pc := 1010) (ns := [(((I * 148 + t.1) % 4294967296)), 148]) (w := i) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1011) (ns := [32, 32]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_eq ..).trans (ind_one (by omega))) ?_
  refine Go.alu (pc := 1012) (ns := [1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1013) (ns := [32]) (w := 32) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1014) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.taken (pc := 1046) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(15, w)]) ⟨rfl, trivial⟩ ?_
  exact cont

theorem w3_found (h : Setup k d) {m : Nat} {i G it I : Nat} (hi : i = t.1.val + 148 * it) (hI : (I + 1) % 4294967296 = it) (hb : i < 2 ^ 30) {w : Nat} (hG : G < 32) (hh : i < 32 * pre k (G + 1))
    (cont : Go k d t n 1030 m 4 [(827, (mbs k G)), (5, (k.arg 1)), (11, (k.arg 0)), (15, w), (18, (w - 4)), (785, t.1), (786, (2097152 * (w - 4))), (800, 4398049132544), (806, (adr t.1 (rowAt w (ln t)))), (808, (adr t.1 ((rowAt w (ln t)) + 1024))), (810, (adr t.1 ((rowAt w (ln t)) + 4096))), (812, (adr t.1 ((rowAt w (ln t)) + 5120))), (816, it), (818, i), (813, G), (822, (pre k G))] F) :
    Go k d t (n + 9) 1016 m 4 [(5, (k.arg 1)), (11, (k.arg 0)), (15, w), (18, (w - 4)), (785, t.1), (786, (2097152 * (w - 4))), (800, 4398049132544), (806, (adr t.1 (rowAt w (ln t)))), (808, (adr t.1 ((rowAt w (ln t)) + 1024))), (810, (adr t.1 ((rowAt w (ln t)) + 4096))), (812, (adr t.1 ((rowAt w (ln t)) + 5120))), (820, 1), (821, 32), (816, it), (818, i), (813, G), (822, (pre k G))] (F) := by
  have hA := arg_lt h; have hc := t.1.isLt
  have hp : pre k (G + 1) = pre k G + mbs k G := rfl; have hs := pre_small h (g := G + 1) (by omega); have hn := count_lt h (g := G) (by omega); have hm := roomM h
  refine Go.alu (pc := 1016) (ns := [G, 4]) (w := (4 * G)) (h.text t) rfl rfl rfl rfl rfl ((a_wide (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 1017) (ns := [(k.arg 0), (4 * G)]) (w := ((k.arg 0) + 4 * G)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.count (pc := 1018) (g := G) h rfl rfl (dV rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.alu (pc := 1019) (ns := [(MoeGemm.count k G), 127]) (w := ((MoeGemm.count k G) + 127)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1020) (ns := [((MoeGemm.count k G) + 127), 7]) (w := (mbs k G)) (h.text t) rfl rfl rfl rfl rfl ((a_shr_div (P := 128) (by decide)).trans (by unfold mbs; omega)) ?_
  refine Go.alu (pc := 1021) (ns := [(mbs k G), (pre k G)]) (w := (pre k (G + 1))) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1022) (ns := [(pre k (G + 1)), 5]) (w := (32 * (pre k (G + 1)))) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 32) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1023) (ns := [i, (32 * (pre k (G + 1)))]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_ltu ..).trans (ind_one (by omega))) ?_
  refine Go.taken (pc := 1024) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(827, (mbs k G)), (5, (k.arg 1)), (11, (k.arg 0)), (15, w), (18, (w - 4)), (785, t.1), (786, (2097152 * (w - 4))), (800, 4398049132544), (806, (adr t.1 (rowAt w (ln t)))), (808, (adr t.1 ((rowAt w (ln t)) + 1024))), (810, (adr t.1 ((rowAt w (ln t)) + 4096))), (812, (adr t.1 ((rowAt w (ln t)) + 5120))), (816, it), (818, i), (813, G), (822, (pre k G))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem w3_next (h : Setup k d) {m : Nat} {i G it I : Nat} (hi : i = t.1.val + 148 * it) (hI : (I + 1) % 4294967296 = it) (hb : i < 2 ^ 30) {w : Nat} (hG : G + 1 < 32) (hh : 32 * pre k (G + 1) ≤ i)
    (cont : Go k d t n 1016 m 4 [(822, (pre k (G + 1))), (813, (G + 1)), (5, (k.arg 1)), (11, (k.arg 0)), (15, w), (18, (w - 4)), (785, t.1), (786, (2097152 * (w - 4))), (800, 4398049132544), (806, (adr t.1 (rowAt w (ln t)))), (808, (adr t.1 ((rowAt w (ln t)) + 1024))), (810, (adr t.1 ((rowAt w (ln t)) + 4096))), (812, (adr t.1 ((rowAt w (ln t)) + 5120))), (820, 1), (821, 32), (816, it), (818, i)] F) :
    Go k d t (n + 14) 1016 m 4 [(5, (k.arg 1)), (11, (k.arg 0)), (15, w), (18, (w - 4)), (785, t.1), (786, (2097152 * (w - 4))), (800, 4398049132544), (806, (adr t.1 (rowAt w (ln t)))), (808, (adr t.1 ((rowAt w (ln t)) + 1024))), (810, (adr t.1 ((rowAt w (ln t)) + 4096))), (812, (adr t.1 ((rowAt w (ln t)) + 5120))), (820, 1), (821, 32), (816, it), (818, i), (813, G), (822, (pre k G))] (F) := by
  have hA := arg_lt h; have hc := t.1.isLt
  have hp : pre k (G + 1) = pre k G + mbs k G := rfl; have hs := pre_small h (g := G + 1) (by omega); have hn := count_lt h (g := G) (by omega); have hm := roomM h
  refine Go.alu (pc := 1016) (ns := [G, 4]) (w := (4 * G)) (h.text t) rfl rfl rfl rfl rfl ((a_wide (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 1017) (ns := [(k.arg 0), (4 * G)]) (w := ((k.arg 0) + 4 * G)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.count (pc := 1018) (g := G) h rfl rfl (dV rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.alu (pc := 1019) (ns := [(MoeGemm.count k G), 127]) (w := ((MoeGemm.count k G) + 127)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1020) (ns := [((MoeGemm.count k G) + 127), 7]) (w := (mbs k G)) (h.text t) rfl rfl rfl rfl rfl ((a_shr_div (P := 128) (by decide)).trans (by unfold mbs; omega)) ?_
  refine Go.alu (pc := 1021) (ns := [(mbs k G), (pre k G)]) (w := (pre k (G + 1))) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1022) (ns := [(pre k (G + 1)), 5]) (w := (32 * (pre k (G + 1)))) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 32) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1023) (ns := [i, (32 * (pre k (G + 1)))]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_ltu ..).trans (ind_zero (by omega))) ?_
  refine Go.past (pc := 1024) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1025) (ns := [G, 1]) (w := (G + 1)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1026) (ns := [(G + 1), 32]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_eq ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 1027) (ns := [(pre k (G + 1))]) (w := (pre k (G + 1))) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1028) (h.text t) rfl rfl rfl rfl ?_
  refine Go.jump (pc := 1029) (h.text t) rfl rfl ?_
  refine Go.sel (b' := [(822, (pre k (G + 1))), (813, (G + 1)), (5, (k.arg 1)), (11, (k.arg 0)), (15, w), (18, (w - 4)), (785, t.1), (786, (2097152 * (w - 4))), (800, 4398049132544), (806, (adr t.1 (rowAt w (ln t)))), (808, (adr t.1 ((rowAt w (ln t)) + 1024))), (810, (adr t.1 ((rowAt w (ln t)) + 4096))), (812, (adr t.1 ((rowAt w (ln t)) + 5120))), (820, 1), (821, 32), (816, it), (818, i)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem w3_end (h : Setup k d) {m : Nat} {i it I : Nat} (hi : i = t.1.val + 148 * it) (hI : (I + 1) % 4294967296 = it) (hb : i < 2 ^ 30) {w : Nat} (hh : 32 * pre k 32 ≤ i)
    (cont : Go k d t n 1451 m 4 [(15, w)] F) :
    Go k d t (n + 14) 1016 m 4 [(5, (k.arg 1)), (11, (k.arg 0)), (15, w), (18, (w - 4)), (785, t.1), (786, (2097152 * (w - 4))), (800, 4398049132544), (806, (adr t.1 (rowAt w (ln t)))), (808, (adr t.1 ((rowAt w (ln t)) + 1024))), (810, (adr t.1 ((rowAt w (ln t)) + 4096))), (812, (adr t.1 ((rowAt w (ln t)) + 5120))), (820, 1), (821, 32), (816, it), (818, i), (813, 31), (822, (pre k 31))] (F) := by
  have hA := arg_lt h; have hc := t.1.isLt
  have hp : pre k (31 + 1) = pre k 31 + mbs k 31 := rfl; have hs := pre_small h (g := 31 + 1) (by omega); have hn := count_lt h (g := 31) (by omega); have hm := roomM h
  have h32 : pre k (31 + 1) = pre k 32 := rfl
  refine Go.alu (pc := 1016) (ns := [31, 4]) (w := 124) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1017) (ns := [(k.arg 0), 124]) (w := ((k.arg 0) + 124)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.count (pc := 1018) (g := 31) h rfl rfl (dV rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.alu (pc := 1019) (ns := [(MoeGemm.count k 31), 127]) (w := ((MoeGemm.count k 31) + 127)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1020) (ns := [((MoeGemm.count k 31) + 127), 7]) (w := (mbs k 31)) (h.text t) rfl rfl rfl rfl rfl ((a_shr_div (P := 128) (by decide)).trans (by unfold mbs; omega)) ?_
  refine Go.alu (pc := 1021) (ns := [(mbs k 31), (pre k 31)]) (w := (pre k 32)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1022) (ns := [(pre k 32), 5]) (w := (32 * (pre k 32))) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 32) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1023) (ns := [i, (32 * (pre k 32))]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_ltu ..).trans (ind_zero (by omega))) ?_
  refine Go.past (pc := 1024) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1025) (ns := [31, 1]) (w := 32) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1026) (ns := [32, 32]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_eq ..).trans (ind_one (by omega))) ?_
  refine Go.alu (pc := 1027) (ns := [(pre k 32)]) (w := (pre k 32)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1028) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.taken (pc := 1046) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(15, w)]) ⟨rfl, trivial⟩ ?_
  exact cont

theorem w3_place (h : Setup k d) {m : Nat} {i G it μ ρ X Y : Nat} (hb : i < 2 ^ 30) (hG : Here k i G) (hT : TileAt k i G μ ρ X Y) {w : Nat}
    (cont : Go k d t n 1047 m 4 [(815, (pre k G)), (821, G), (843, ((ρ / (16 * μ) * 16 + ρ % (16 * μ) % 16))), (840, ((ρ % (16 * μ) / 16))), (5, (k.arg 1)), (11, (k.arg 0)), (15, w), (18, (w - 4)), (785, t.1), (786, (2097152 * (w - 4))), (800, 4398049132544), (806, (adr t.1 (rowAt w (ln t)))), (808, (adr t.1 ((rowAt w (ln t)) + 1024))), (810, (adr t.1 ((rowAt w (ln t)) + 4096))), (812, (adr t.1 ((rowAt w (ln t)) + 5120))), (816, it)] F) :
    Go k d t (n + 17) 1030 m 4 [(5, (k.arg 1)), (11, (k.arg 0)), (15, w), (18, (w - 4)), (785, t.1), (786, (2097152 * (w - 4))), (800, 4398049132544), (806, (adr t.1 (rowAt w (ln t)))), (808, (adr t.1 ((rowAt w (ln t)) + 1024))), (810, (adr t.1 ((rowAt w (ln t)) + 4096))), (812, (adr t.1 ((rowAt w (ln t)) + 5120))), (816, it), (818, i), (813, G), (822, (pre k G)), (827, (mbs k G))] (F) := by
  have hG1 := hG.lt; have hG2 := hT.low; have hG3 := hT.yb; have hG4 := roomM h; have hG5 := hT.eY; have hG6 := h.host.room; have hG7 := hT.em; have hG8 := hT.er; have hG9 := hT.eX
  have hB1 := hT.pos; have hB2 := hT.rlt; have hB3 := hT.mle; have hB4 := hT.q; have hB5 := hT.row; have hB6 := hG.lo; have hB7 : k.arg 1 = M k := rfl; have hB9 : G * k.arg 1 = G * M k := rfl; have hB8 : 0 < 16 * μ := by omega
  have hD : ρ / (16 * μ) * (16 * μ) + ρ % (16 * μ) = ρ := by rw [Nat.mul_comm]; exact Nat.div_add_mod ρ (16 * μ)
  have hE := Nat.mod_lt ρ hB8
  refine Go.alu (pc := 1030) (ns := [(pre k G), 5]) (w := (32 * (pre k G))) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 32) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1031) (ns := [i, (32 * (pre k G))]) (w := ρ) (h.text t) rfl rfl rfl rfl rfl ((a_sub_nat (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 1032) (ns := [(mbs k G), 4]) (w := ((16 * μ))) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 16) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1033) (ns := [ρ, ((16 * μ))]) (w := ((ρ / (16 * μ)))) (h.text t) rfl rfl rfl rfl (div_ok (by omega)) ((a_div_nat (by omega) (by omega)).trans rfl) ?_
  refine Go.alu (pc := 1034) (ns := [((ρ / (16 * μ))), 4]) (w := (16 * (ρ / (16 * μ)))) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 16) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1035) (ns := [((ρ / (16 * μ))), ((16 * μ))]) (w := (((ρ / (16 * μ)) * (16 * μ)))) (h.text t) rfl rfl rfl rfl rfl ((a_mul ..).trans (Nat.mod_eq_of_lt (by omega))) ?_
  refine Go.alu (pc := 1036) (ns := [ρ, (((ρ / (16 * μ)) * (16 * μ)))]) (w := ((ρ % (16 * μ)))) (h.text t) rfl rfl rfl rfl rfl ((a_sub_nat (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 1037) (ns := [32, (16 * (ρ / (16 * μ)))]) (w := ((32 - 16 * (ρ / (16 * μ))))) (h.text t) rfl rfl rfl rfl rfl ((a_sub_nat (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 1038) (ns := [((32 - 16 * (ρ / (16 * μ)))), 16]) (w := 16) (h.text t) rfl rfl rfl rfl rfl ((a_min (by omega) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1039) (ns := [((ρ % (16 * μ))), 16]) (w := ((ρ % (16 * μ) / 16))) (h.text t) rfl rfl rfl rfl rfl ((a_div_nat (by omega) (by omega)).trans rfl) ?_
  refine Go.alu (pc := 1040) (ns := [((ρ % (16 * μ) / 16)), 16]) (w := (16 * (ρ % (16 * μ) / 16))) (h.text t) rfl rfl rfl rfl rfl ((a_mul ..).trans (by omega)) ?_
  refine Go.alu (pc := 1041) (ns := [((ρ % (16 * μ))), (16 * (ρ % (16 * μ) / 16))]) (w := ((ρ % (16 * μ) % 16))) (h.text t) rfl rfl rfl rfl rfl ((a_sub_nat (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 1042) (ns := [(16 * (ρ / (16 * μ))), ((ρ % (16 * μ) % 16))]) (w := ((ρ / (16 * μ) * 16 + ρ % (16 * μ) % 16))) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1043) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1044) (ns := [G]) (w := G) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1045) (ns := [(pre k G)]) (w := (pre k G)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1046) (h.text t) rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(815, (pre k G)), (821, G), (843, ((ρ / (16 * μ) * 16 + ρ % (16 * μ) % 16))), (840, ((ρ % (16 * μ) / 16))), (5, (k.arg 1)), (11, (k.arg 0)), (15, w), (18, (w - 4)), (785, t.1), (786, (2097152 * (w - 4))), (800, 4398049132544), (806, (adr t.1 (rowAt w (ln t)))), (808, (adr t.1 ((rowAt w (ln t)) + 1024))), (810, (adr t.1 ((rowAt w (ln t)) + 4096))), (812, (adr t.1 ((rowAt w (ln t)) + 5120))), (816, it)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem w3_again (h : Setup k d) {m : Nat} {G it w : Nat}
    (cont : Go k d t n 1008 m 4 [(813, G), (814, it), (5, (k.arg 1)), (11, (k.arg 0)), (15, w), (18, (w - 4)), (785, t.1), (786, (2097152 * (w - 4))), (800, 4398049132544), (806, (adr t.1 (rowAt w (ln t)))), (808, (adr t.1 ((rowAt w (ln t)) + 1024))), (810, (adr t.1 ((rowAt w (ln t)) + 4096))), (812, (adr t.1 ((rowAt w (ln t)) + 5120))), (815, (pre k G))] F) :
    Go k d t (n + 3) 1446 m 4 [(5, (k.arg 1)), (11, (k.arg 0)), (15, w), (18, (w - 4)), (785, t.1), (786, (2097152 * (w - 4))), (800, 4398049132544), (806, (adr t.1 (rowAt w (ln t)))), (808, (adr t.1 ((rowAt w (ln t)) + 1024))), (810, (adr t.1 ((rowAt w (ln t)) + 4096))), (812, (adr t.1 ((rowAt w (ln t)) + 5120))), (815, (pre k G)), (816, it), (821, G)] (F) := by
  refine Go.alu (pc := 1446) (ns := [it]) (w := it) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1447) (ns := [G]) (w := G) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.jump (pc := 1448) (h.text t) rfl rfl ?_
  refine Go.sel (b' := [(813, G), (814, it), (5, (k.arg 1)), (11, (k.arg 0)), (15, w), (18, (w - 4)), (785, t.1), (786, (2097152 * (w - 4))), (800, 4398049132544), (806, (adr t.1 (rowAt w (ln t)))), (808, (adr t.1 ((rowAt w (ln t)) + 1024))), (810, (adr t.1 ((rowAt w (ln t)) + 4096))), (812, (adr t.1 ((rowAt w (ln t)) + 5120))), (815, (pre k G))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem w3_enter (h : Setup k d) {m q : Nat} {w : Nat} (hw : 4 ≤ w ∧ w < 8)
    (cont : Go k d t n 1008 m 4 [(815, 0), (814, 4294967295), (813, 0), (812, (adr t.1 ((rowAt w (ln t)) + 5120))), (810, (adr t.1 ((rowAt w (ln t)) + 4096))), (808, (adr t.1 ((rowAt w (ln t)) + 1024))), (806, (adr t.1 (rowAt w (ln t)))), (800, 4398049132544), (786, (2097152 * (w - 4))), (785, t.1), (5, (k.arg 1)), (11, (k.arg 0)), (15, w), (18, (w - 4))] F) :
    Go k d t (n + 37) 970 m 4 [(5, (k.arg 1)), (11, (k.arg 0)), (15, w), (17, (ln t)), (18, (w - 4)), (3, t.1), (10, 2621440)] (⟨0, q, m, .ptr⟩ :: F) := by
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  have hr0 : rowAt w (ln t) + 16 ≤ 4096 := (rowAt_lt hl).1
  have hxo : ((4 * (w % 2) + ln t / 8) ^^^ (ln t % 8)) < 2 ^ 3 := Nat.xor_lt_two_pow (by omega) (by omega)
  refine Go.alu (pc := 970) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 971) (ns := [(adr t.1 0), 213232]) (w := (adr t.1 213232)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 972) (ns := [(adr t.1 213232)]) (w := (adr t.1 213232)) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.ptr (pc := 973) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) (ptr_dead h) fun v783 hv783 => ?_
  refine Go.alu (pc := 974) (ns := [v783, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_eq ..).trans (ind_one (by omega))) ?_
  refine Go.taken (pc := 975) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 977) (ns := [t.1]) (w := t.1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 978) (ns := [(w - 4), 21]) (w := (2097152 * (w - 4))) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 2097152) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 979) (ns := [(ln t), 7]) (w := (ln t % 8)) (h.text t) rfl rfl rfl rfl rfl ((a_low (k := 3) rfl (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 980) (ns := [w, 2]) (w := (4 * w)) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 4) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 981) (ns := [(4 * w), 4]) (w := (4 * (w % 2))) (h.text t) rfl rfl rfl rfl rfl ((a_bit (k := 2) rfl (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 982) (ns := [(ln t), 3]) (w := (ln t / 8)) (h.text t) rfl rfl rfl rfl rfl ((a_shr_div (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 983) (ns := [(4 * (w % 2)), (ln t / 8)]) (w := (4 * (w % 2) + (ln t / 8))) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 984) (ns := [(ln t), 7]) (w := (128 * (ln t))) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 128) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 985) (ns := [(128 * (ln t)), 896]) (w := (128 * (ln t % 8))) (h.text t) rfl rfl rfl rfl rfl (aMid (z := ln t) (by omega) (by omega)) ?_
  refine Go.alu (pc := 986) (ns := [(4 * (w % 2) + (ln t / 8)), (ln t % 8)]) (w := (((4 * (w % 2) + ln t / 8) ^^^ (ln t % 8)))) (h.text t) rfl rfl rfl rfl rfl ((a_xor (by omega) (by omega)).trans rfl) ?_
  refine Go.alu (pc := 987) (ns := [(((4 * (w % 2) + ln t / 8) ^^^ (ln t % 8))), 4]) (w := (16 * ((4 * (w % 2) + ln t / 8) ^^^ (ln t % 8)))) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 16) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 988) (ns := [(16 * ((4 * (w % 2) + ln t / 8) ^^^ (ln t % 8))), (128 * (ln t % 8))]) (w := (16 * ((4 * (w % 2) + ln t / 8) ^^^ (ln t % 8)) + 128 * (ln t % 8))) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 989) (ns := [2621440, 0]) (w := 2621440) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 990) (ns := [2621440, 16777216]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 991) (ns := [2621440, 4398046511104]) (w := 4398049132544) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 992) (ns := [4398049132544, 18446744073709551615, 1]) (w := 4398049132544) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 993) (ns := [w, 10]) (w := (1024 * w)) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 1024) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 994) (ns := [(1024 * w), 2048]) (w := (2048 * (w / 2 % 2))) (h.text t) rfl rfl rfl rfl rfl ((a_bit (k := 11) rfl (by decide)).trans (by omega)) ?_
  refine Go.sel (b' := [(802, (2048 * (w / 2 % 2))), (800, 4398049132544), (796, (16 * ((4 * (w % 2) + ln t / 8) ^^^ (ln t % 8)) + 128 * (ln t % 8))), (786, (2097152 * (w - 4))), (785, t.1), (5, (k.arg 1)), (11, (k.arg 0)), (15, w), (18, (w - 4))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 995) (ns := [(16 * ((4 * (w % 2) + ln t / 8) ^^^ (ln t % 8)) + 128 * (ln t % 8)), (2048 * (w / 2 % 2))]) (w := (rowAt w (ln t))) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by unfold rowAt; omega)) ?_
  refine Go.alu (pc := 996) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 997) (ns := [(adr t.1 0), (rowAt w (ln t))]) (w := (adr t.1 (rowAt w (ln t)))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 998) (ns := [(adr t.1 (rowAt w (ln t)))]) (w := (adr t.1 (rowAt w (ln t)))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.alu (pc := 999) (ns := [(adr t.1 (rowAt w (ln t))), 1024]) (w := (adr t.1 ((rowAt w (ln t)) + 1024))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 1000) (ns := [(adr t.1 ((rowAt w (ln t)) + 1024))]) (w := (adr t.1 ((rowAt w (ln t)) + 1024))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.alu (pc := 1001) (ns := [(adr t.1 (rowAt w (ln t))), 4096]) (w := (adr t.1 ((rowAt w (ln t)) + 4096))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 1002) (ns := [(adr t.1 ((rowAt w (ln t)) + 4096))]) (w := (adr t.1 ((rowAt w (ln t)) + 4096))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.alu (pc := 1003) (ns := [(adr t.1 (rowAt w (ln t))), 5120]) (w := (adr t.1 ((rowAt w (ln t)) + 5120))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 1004) (ns := [(adr t.1 ((rowAt w (ln t)) + 5120))]) (w := (adr t.1 ((rowAt w (ln t)) + 5120))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.alu (pc := 1005) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1006) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1007) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(815, 0), (814, 4294967295), (813, 0), (812, (adr t.1 ((rowAt w (ln t)) + 5120))), (810, (adr t.1 ((rowAt w (ln t)) + 4096))), (808, (adr t.1 ((rowAt w (ln t)) + 1024))), (806, (adr t.1 (rowAt w (ln t)))), (800, 4398049132544), (786, (2097152 * (w - 4))), (785, t.1), (5, (k.arg 1)), (11, (k.arg 0)), (15, w), (18, (w - 4))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

end
end Lachesis.MoeGemm
