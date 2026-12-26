import Kernels.MoeGemmSecond.Walk

/-! # The warps that store: their tiles

Written by `scripts/walk3.py`. -/

namespace Lachesis.MoeGemmSecond
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {n : Nat} {F : List Entry}

theorem w3_head (h : Setup k d) {m : Nat} {i G it I : Nat} (hi : i = t.1.val + 148 * it) (hI : (I + 1) % 4294967296 = it) (hb : i < 2 ^ 30) {w : Nat} (hG : G < 32)
    (cont : Go k d t n 1093 m 4 [(876, (pre k G)), (875, 32), (874, 1), (872, i), (870, it), (5, (k.arg 1)), (11, (k.arg 0)), (15, w), (18, (w - 4)), (839, t.1), (840, (2097152 * (w - 4))), (854, 4398049132544), (860, (adr t.1 (rowAt w (ln t)))), (862, (adr t.1 ((rowAt w (ln t)) + 1024))), (864, (adr t.1 ((rowAt w (ln t)) + 4096))), (866, (adr t.1 ((rowAt w (ln t)) + 5120))), (867, G)] F) :
    Go k d t (n + 8) 1085 m 4 [(5, (k.arg 1)), (11, (k.arg 0)), (15, w), (18, (w - 4)), (839, t.1), (840, (2097152 * (w - 4))), (854, 4398049132544), (860, (adr t.1 (rowAt w (ln t)))), (862, (adr t.1 ((rowAt w (ln t)) + 1024))), (864, (adr t.1 ((rowAt w (ln t)) + 4096))), (866, (adr t.1 ((rowAt w (ln t)) + 5120))), (868, I), (867, G), (869, (pre k G))] (F) := by
  have hA := arg_lt h; have hc := t.1.isLt
  refine Go.alu (pc := 1085) (ns := [I, 1]) (w := it) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1086) (ns := [I, 148, t.1]) (w := (((I * 148 + t.1) % 4294967296))) (h.text t) rfl rfl rfl rfl rfl ((a_mad ..).trans rfl) ?_
  refine Go.alu (pc := 1087) (ns := [(((I * 148 + t.1) % 4294967296)), 148]) (w := i) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1088) (ns := [G, 32]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_eq ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 1089) (ns := [1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1090) (ns := [32]) (w := 32) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1091) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1092) (ns := [(pre k G)]) (w := (pre k G)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(876, (pre k G)), (875, 32), (874, 1), (872, i), (870, it), (5, (k.arg 1)), (11, (k.arg 0)), (15, w), (18, (w - 4)), (839, t.1), (840, (2097152 * (w - 4))), (854, 4398049132544), (860, (adr t.1 (rowAt w (ln t)))), (862, (adr t.1 ((rowAt w (ln t)) + 1024))), (864, (adr t.1 ((rowAt w (ln t)) + 4096))), (866, (adr t.1 ((rowAt w (ln t)) + 5120))), (867, G)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem w3_out (h : Setup k d) {m : Nat} {i it I : Nat} (hi : i = t.1.val + 148 * it) (hI : (I + 1) % 4294967296 = it) (hb : i < 2 ^ 30) {w : Nat}
    (cont : Go k d t n 1527 m 4 [(15, w)] F) :
    Go k d t (n + 8) 1085 m 4 [(5, (k.arg 1)), (11, (k.arg 0)), (15, w), (18, (w - 4)), (839, t.1), (840, (2097152 * (w - 4))), (854, 4398049132544), (860, (adr t.1 (rowAt w (ln t)))), (862, (adr t.1 ((rowAt w (ln t)) + 1024))), (864, (adr t.1 ((rowAt w (ln t)) + 4096))), (866, (adr t.1 ((rowAt w (ln t)) + 5120))), (868, I), (867, 32), (869, (pre k 32))] (F) := by
  have hA := arg_lt h; have hc := t.1.isLt
  refine Go.alu (pc := 1085) (ns := [I, 1]) (w := it) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1086) (ns := [I, 148, t.1]) (w := (((I * 148 + t.1) % 4294967296))) (h.text t) rfl rfl rfl rfl rfl ((a_mad ..).trans rfl) ?_
  refine Go.alu (pc := 1087) (ns := [(((I * 148 + t.1) % 4294967296)), 148]) (w := i) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1088) (ns := [32, 32]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_eq ..).trans (ind_one (by omega))) ?_
  refine Go.alu (pc := 1089) (ns := [1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1090) (ns := [32]) (w := 32) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1091) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.taken (pc := 1122) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(15, w)]) ⟨rfl, trivial⟩ ?_
  exact cont

theorem w3_found (h : Setup k d) {m : Nat} {i G it I : Nat} (hi : i = t.1.val + 148 * it) (hI : (I + 1) % 4294967296 = it) (hb : i < 2 ^ 30) {w : Nat} (hG : G < 32) (hh : i < 56 * pre k (G + 1))
    (cont : Go k d t n 1107 m 4 [(881, (mbs k G)), (5, (k.arg 1)), (11, (k.arg 0)), (15, w), (18, (w - 4)), (839, t.1), (840, (2097152 * (w - 4))), (854, 4398049132544), (860, (adr t.1 (rowAt w (ln t)))), (862, (adr t.1 ((rowAt w (ln t)) + 1024))), (864, (adr t.1 ((rowAt w (ln t)) + 4096))), (866, (adr t.1 ((rowAt w (ln t)) + 5120))), (870, it), (872, i), (867, G), (876, (pre k G))] F) :
    Go k d t (n + 9) 1093 m 4 [(5, (k.arg 1)), (11, (k.arg 0)), (15, w), (18, (w - 4)), (839, t.1), (840, (2097152 * (w - 4))), (854, 4398049132544), (860, (adr t.1 (rowAt w (ln t)))), (862, (adr t.1 ((rowAt w (ln t)) + 1024))), (864, (adr t.1 ((rowAt w (ln t)) + 4096))), (866, (adr t.1 ((rowAt w (ln t)) + 5120))), (874, 1), (875, 32), (870, it), (872, i), (867, G), (876, (pre k G))] (F) := by
  have hA := arg_lt h; have hc := t.1.isLt
  have hp : pre k (G + 1) = pre k G + mbs k G := rfl; have hs := pre_small h (g := G + 1) (by omega); have hn := count_lt h (g := G) (by omega); have hm := roomM h
  refine Go.alu (pc := 1093) (ns := [G, 4]) (w := (4 * G)) (h.text t) rfl rfl rfl rfl rfl ((a_wide (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 1094) (ns := [(k.arg 0), (4 * G)]) (w := ((k.arg 0) + 4 * G)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.count (pc := 1095) (g := G) h rfl rfl (dV rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.alu (pc := 1096) (ns := [(MoeGemmSecond.count k G), 127]) (w := ((MoeGemmSecond.count k G) + 127)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1097) (ns := [((MoeGemmSecond.count k G) + 127), 7]) (w := (mbs k G)) (h.text t) rfl rfl rfl rfl rfl ((a_shr_div (P := 128) (by decide)).trans (by unfold mbs; omega)) ?_
  refine Go.alu (pc := 1098) (ns := [(mbs k G), (pre k G)]) (w := (pre k (G + 1))) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1099) (ns := [(pre k (G + 1)), 56]) (w := (56 * (pre k (G + 1)))) (h.text t) rfl rfl rfl rfl rfl ((a_mul ..).trans (by omega)) ?_
  refine Go.alu (pc := 1100) (ns := [i, (56 * (pre k (G + 1)))]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_ltu ..).trans (ind_one (by omega))) ?_
  refine Go.taken (pc := 1101) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(881, (mbs k G)), (5, (k.arg 1)), (11, (k.arg 0)), (15, w), (18, (w - 4)), (839, t.1), (840, (2097152 * (w - 4))), (854, 4398049132544), (860, (adr t.1 (rowAt w (ln t)))), (862, (adr t.1 ((rowAt w (ln t)) + 1024))), (864, (adr t.1 ((rowAt w (ln t)) + 4096))), (866, (adr t.1 ((rowAt w (ln t)) + 5120))), (870, it), (872, i), (867, G), (876, (pre k G))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem w3_next (h : Setup k d) {m : Nat} {i G it I : Nat} (hi : i = t.1.val + 148 * it) (hI : (I + 1) % 4294967296 = it) (hb : i < 2 ^ 30) {w : Nat} (hG : G + 1 < 32) (hh : 56 * pre k (G + 1) ≤ i)
    (cont : Go k d t n 1093 m 4 [(876, (pre k (G + 1))), (867, (G + 1)), (5, (k.arg 1)), (11, (k.arg 0)), (15, w), (18, (w - 4)), (839, t.1), (840, (2097152 * (w - 4))), (854, 4398049132544), (860, (adr t.1 (rowAt w (ln t)))), (862, (adr t.1 ((rowAt w (ln t)) + 1024))), (864, (adr t.1 ((rowAt w (ln t)) + 4096))), (866, (adr t.1 ((rowAt w (ln t)) + 5120))), (874, 1), (875, 32), (870, it), (872, i)] F) :
    Go k d t (n + 14) 1093 m 4 [(5, (k.arg 1)), (11, (k.arg 0)), (15, w), (18, (w - 4)), (839, t.1), (840, (2097152 * (w - 4))), (854, 4398049132544), (860, (adr t.1 (rowAt w (ln t)))), (862, (adr t.1 ((rowAt w (ln t)) + 1024))), (864, (adr t.1 ((rowAt w (ln t)) + 4096))), (866, (adr t.1 ((rowAt w (ln t)) + 5120))), (874, 1), (875, 32), (870, it), (872, i), (867, G), (876, (pre k G))] (F) := by
  have hA := arg_lt h; have hc := t.1.isLt
  have hp : pre k (G + 1) = pre k G + mbs k G := rfl; have hs := pre_small h (g := G + 1) (by omega); have hn := count_lt h (g := G) (by omega); have hm := roomM h
  refine Go.alu (pc := 1093) (ns := [G, 4]) (w := (4 * G)) (h.text t) rfl rfl rfl rfl rfl ((a_wide (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 1094) (ns := [(k.arg 0), (4 * G)]) (w := ((k.arg 0) + 4 * G)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.count (pc := 1095) (g := G) h rfl rfl (dV rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.alu (pc := 1096) (ns := [(MoeGemmSecond.count k G), 127]) (w := ((MoeGemmSecond.count k G) + 127)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1097) (ns := [((MoeGemmSecond.count k G) + 127), 7]) (w := (mbs k G)) (h.text t) rfl rfl rfl rfl rfl ((a_shr_div (P := 128) (by decide)).trans (by unfold mbs; omega)) ?_
  refine Go.alu (pc := 1098) (ns := [(mbs k G), (pre k G)]) (w := (pre k (G + 1))) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1099) (ns := [(pre k (G + 1)), 56]) (w := (56 * (pre k (G + 1)))) (h.text t) rfl rfl rfl rfl rfl ((a_mul ..).trans (by omega)) ?_
  refine Go.alu (pc := 1100) (ns := [i, (56 * (pre k (G + 1)))]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_ltu ..).trans (ind_zero (by omega))) ?_
  refine Go.past (pc := 1101) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1102) (ns := [G, 1]) (w := (G + 1)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1103) (ns := [(G + 1), 32]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_eq ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 1104) (ns := [(pre k (G + 1))]) (w := (pre k (G + 1))) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1105) (h.text t) rfl rfl rfl rfl ?_
  refine Go.jump (pc := 1106) (h.text t) rfl rfl ?_
  refine Go.sel (b' := [(876, (pre k (G + 1))), (867, (G + 1)), (5, (k.arg 1)), (11, (k.arg 0)), (15, w), (18, (w - 4)), (839, t.1), (840, (2097152 * (w - 4))), (854, 4398049132544), (860, (adr t.1 (rowAt w (ln t)))), (862, (adr t.1 ((rowAt w (ln t)) + 1024))), (864, (adr t.1 ((rowAt w (ln t)) + 4096))), (866, (adr t.1 ((rowAt w (ln t)) + 5120))), (874, 1), (875, 32), (870, it), (872, i)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem w3_end (h : Setup k d) {m : Nat} {i it I : Nat} (hi : i = t.1.val + 148 * it) (hI : (I + 1) % 4294967296 = it) (hb : i < 2 ^ 30) {w : Nat} (hh : 56 * pre k 32 ≤ i)
    (cont : Go k d t n 1527 m 4 [(15, w)] F) :
    Go k d t (n + 14) 1093 m 4 [(5, (k.arg 1)), (11, (k.arg 0)), (15, w), (18, (w - 4)), (839, t.1), (840, (2097152 * (w - 4))), (854, 4398049132544), (860, (adr t.1 (rowAt w (ln t)))), (862, (adr t.1 ((rowAt w (ln t)) + 1024))), (864, (adr t.1 ((rowAt w (ln t)) + 4096))), (866, (adr t.1 ((rowAt w (ln t)) + 5120))), (874, 1), (875, 32), (870, it), (872, i), (867, 31), (876, (pre k 31))] (F) := by
  have hA := arg_lt h; have hc := t.1.isLt
  have hp : pre k (31 + 1) = pre k 31 + mbs k 31 := rfl; have hs := pre_small h (g := 31 + 1) (by omega); have hn := count_lt h (g := 31) (by omega); have hm := roomM h
  have h32 : pre k (31 + 1) = pre k 32 := rfl
  refine Go.alu (pc := 1093) (ns := [31, 4]) (w := 124) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1094) (ns := [(k.arg 0), 124]) (w := ((k.arg 0) + 124)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.count (pc := 1095) (g := 31) h rfl rfl (dV rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.alu (pc := 1096) (ns := [(MoeGemmSecond.count k 31), 127]) (w := ((MoeGemmSecond.count k 31) + 127)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1097) (ns := [((MoeGemmSecond.count k 31) + 127), 7]) (w := (mbs k 31)) (h.text t) rfl rfl rfl rfl rfl ((a_shr_div (P := 128) (by decide)).trans (by unfold mbs; omega)) ?_
  refine Go.alu (pc := 1098) (ns := [(mbs k 31), (pre k 31)]) (w := (pre k 32)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1099) (ns := [(pre k 32), 56]) (w := (56 * (pre k 32))) (h.text t) rfl rfl rfl rfl rfl ((a_mul ..).trans (by omega)) ?_
  refine Go.alu (pc := 1100) (ns := [i, (56 * (pre k 32))]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_ltu ..).trans (ind_zero (by omega))) ?_
  refine Go.past (pc := 1101) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1102) (ns := [31, 1]) (w := 32) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1103) (ns := [32, 32]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_eq ..).trans (ind_one (by omega))) ?_
  refine Go.alu (pc := 1104) (ns := [(pre k 32)]) (w := (pre k 32)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1105) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.taken (pc := 1122) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(15, w)]) ⟨rfl, trivial⟩ ?_
  exact cont

theorem w3_place (h : Setup k d) {m : Nat} {i G it μ ρ ω X Y : Nat} (hb : i < 2 ^ 30) (hG : Here k i G) (hT : TileAt k i G μ ρ ω X Y) {w : Nat}
    (cont : Go k d t n 1123 m 4 [(869, (pre k G)), (875, G), (896, ((ρ / (16 * μ) * 16 + ρ % (16 * μ) % ω))), (893, ((ρ % (16 * μ) / ω))), (5, (k.arg 1)), (11, (k.arg 0)), (15, w), (18, (w - 4)), (839, t.1), (840, (2097152 * (w - 4))), (854, 4398049132544), (860, (adr t.1 (rowAt w (ln t)))), (862, (adr t.1 ((rowAt w (ln t)) + 1024))), (864, (adr t.1 ((rowAt w (ln t)) + 4096))), (866, (adr t.1 ((rowAt w (ln t)) + 5120))), (870, it)] F) :
    Go k d t (n + 16) 1107 m 4 [(5, (k.arg 1)), (11, (k.arg 0)), (15, w), (18, (w - 4)), (839, t.1), (840, (2097152 * (w - 4))), (854, 4398049132544), (860, (adr t.1 (rowAt w (ln t)))), (862, (adr t.1 ((rowAt w (ln t)) + 1024))), (864, (adr t.1 ((rowAt w (ln t)) + 4096))), (866, (adr t.1 ((rowAt w (ln t)) + 5120))), (870, it), (872, i), (867, G), (876, (pre k G)), (881, (mbs k G))] (F) := by
  have hG1 := hG.lt; have hG2 := hT.low; have hG3 := hT.yb; have hG4 := roomM h; have hG5 := hT.eY; have hG6 := h.host.room; have hG7 := hT.em; have hG8 := hT.er; have hG9 := hT.eX
  have hB1 := hT.pos; have hB2 := hT.rlt; have hB3 := hT.mle; have hB4 := hT.q; have hB5 := hT.row; have hB6 := hG.lo; have hB7 : k.arg 1 = M k := rfl; have hB9 : G * k.arg 1 = G * M k := rfl; have hB8 : 0 < 16 * μ := by omega
  have hC1 := hT.width; have hC2 := hT.wide; have hC3 : ρ % (16 * μ) / ω * ω + ρ % (16 * μ) % ω = ρ % (16 * μ) := by rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
  have hC4 := Nat.mod_lt (ρ % (16 * μ)) (show 0 < ω by omega)
  have hD : ρ / (16 * μ) * (16 * μ) + ρ % (16 * μ) = ρ := by rw [Nat.mul_comm]; exact Nat.div_add_mod ρ (16 * μ)
  have hE := Nat.mod_lt ρ hB8
  refine Go.alu (pc := 1107) (ns := [(pre k G), 4294967240, i]) (w := ρ) (h.text t) rfl rfl rfl rfl rfl ((a_mad ..).trans (by omega)) ?_
  refine Go.alu (pc := 1108) (ns := [(mbs k G), 4]) (w := ((16 * μ))) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 16) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1109) (ns := [ρ, ((16 * μ))]) (w := ((ρ / (16 * μ)))) (h.text t) rfl rfl rfl rfl (div_ok (by omega)) ((a_div_nat (by omega) (by omega)).trans rfl) ?_
  refine Go.alu (pc := 1110) (ns := [((ρ / (16 * μ))), 4]) (w := (16 * (ρ / (16 * μ)))) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 16) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1111) (ns := [((ρ / (16 * μ))), ((16 * μ))]) (w := (((ρ / (16 * μ)) * (16 * μ)))) (h.text t) rfl rfl rfl rfl rfl ((a_mul ..).trans (Nat.mod_eq_of_lt (by omega))) ?_
  refine Go.alu (pc := 1112) (ns := [ρ, (((ρ / (16 * μ)) * (16 * μ)))]) (w := ((ρ % (16 * μ)))) (h.text t) rfl rfl rfl rfl rfl ((a_sub_nat (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 1113) (ns := [56, (16 * (ρ / (16 * μ)))]) (w := ((56 - 16 * (ρ / (16 * μ))))) (h.text t) rfl rfl rfl rfl rfl ((a_sub_nat (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 1114) (ns := [((56 - 16 * (ρ / (16 * μ)))), 16]) (w := ω) (h.text t) rfl rfl rfl rfl rfl ((a_min (by omega) (by omega)).trans hC1.symm) ?_
  refine Go.alu (pc := 1115) (ns := [((ρ % (16 * μ))), ω]) (w := ((ρ % (16 * μ) / ω))) (h.text t) rfl rfl rfl rfl (div_ok (by omega)) ((a_div_nat (by omega) (by omega)).trans rfl) ?_
  refine Go.alu (pc := 1116) (ns := [((ρ % (16 * μ) / ω)), ω]) (w := ((ρ % (16 * μ) / ω * ω))) (h.text t) rfl rfl rfl rfl rfl ((a_mul ..).trans (Nat.mod_eq_of_lt (by omega))) ?_
  refine Go.alu (pc := 1117) (ns := [((ρ % (16 * μ))), ((ρ % (16 * μ) / ω * ω))]) (w := ((ρ % (16 * μ) % ω))) (h.text t) rfl rfl rfl rfl rfl ((a_sub_nat (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 1118) (ns := [(16 * (ρ / (16 * μ))), ((ρ % (16 * μ) % ω))]) (w := ((ρ / (16 * μ) * 16 + ρ % (16 * μ) % ω))) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1119) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1120) (ns := [G]) (w := G) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1121) (ns := [(pre k G)]) (w := (pre k G)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1122) (h.text t) rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(869, (pre k G)), (875, G), (896, ((ρ / (16 * μ) * 16 + ρ % (16 * μ) % ω))), (893, ((ρ % (16 * μ) / ω))), (5, (k.arg 1)), (11, (k.arg 0)), (15, w), (18, (w - 4)), (839, t.1), (840, (2097152 * (w - 4))), (854, 4398049132544), (860, (adr t.1 (rowAt w (ln t)))), (862, (adr t.1 ((rowAt w (ln t)) + 1024))), (864, (adr t.1 ((rowAt w (ln t)) + 4096))), (866, (adr t.1 ((rowAt w (ln t)) + 5120))), (870, it)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem w3_again (h : Setup k d) {m : Nat} {G it w : Nat}
    (cont : Go k d t n 1085 m 4 [(867, G), (868, it), (5, (k.arg 1)), (11, (k.arg 0)), (15, w), (18, (w - 4)), (839, t.1), (840, (2097152 * (w - 4))), (854, 4398049132544), (860, (adr t.1 (rowAt w (ln t)))), (862, (adr t.1 ((rowAt w (ln t)) + 1024))), (864, (adr t.1 ((rowAt w (ln t)) + 4096))), (866, (adr t.1 ((rowAt w (ln t)) + 5120))), (869, (pre k G))] F) :
    Go k d t (n + 3) 1522 m 4 [(5, (k.arg 1)), (11, (k.arg 0)), (15, w), (18, (w - 4)), (839, t.1), (840, (2097152 * (w - 4))), (854, 4398049132544), (860, (adr t.1 (rowAt w (ln t)))), (862, (adr t.1 ((rowAt w (ln t)) + 1024))), (864, (adr t.1 ((rowAt w (ln t)) + 4096))), (866, (adr t.1 ((rowAt w (ln t)) + 5120))), (869, (pre k G)), (870, it), (875, G)] (F) := by
  refine Go.alu (pc := 1522) (ns := [it]) (w := it) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1523) (ns := [G]) (w := G) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.jump (pc := 1524) (h.text t) rfl rfl ?_
  refine Go.sel (b' := [(867, G), (868, it), (5, (k.arg 1)), (11, (k.arg 0)), (15, w), (18, (w - 4)), (839, t.1), (840, (2097152 * (w - 4))), (854, 4398049132544), (860, (adr t.1 (rowAt w (ln t)))), (862, (adr t.1 ((rowAt w (ln t)) + 1024))), (864, (adr t.1 ((rowAt w (ln t)) + 4096))), (866, (adr t.1 ((rowAt w (ln t)) + 5120))), (869, (pre k G))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem w3_enter (h : Setup k d) {m q : Nat} {w : Nat} (hw : 4 ≤ w ∧ w < 8)
    (cont : Go k d t n 1085 m 4 [(869, 0), (868, 4294967295), (867, 0), (866, (adr t.1 ((rowAt w (ln t)) + 5120))), (864, (adr t.1 ((rowAt w (ln t)) + 4096))), (862, (adr t.1 ((rowAt w (ln t)) + 1024))), (860, (adr t.1 (rowAt w (ln t)))), (854, 4398049132544), (840, (2097152 * (w - 4))), (839, t.1), (5, (k.arg 1)), (11, (k.arg 0)), (15, w), (18, (w - 4))] F) :
    Go k d t (n + 37) 1047 m 4 [(5, (k.arg 1)), (11, (k.arg 0)), (15, w), (17, (ln t)), (18, (w - 4)), (3, t.1), (10, 2621440)] (⟨0, q, m, .ptr⟩ :: F) := by
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  have hr0 : rowAt w (ln t) + 16 ≤ 4096 := (rowAt_lt hl).1
  have hxo : ((4 * (w % 2) + ln t / 8) ^^^ (ln t % 8)) < 2 ^ 3 := Nat.xor_lt_two_pow (by omega) (by omega)
  refine Go.alu (pc := 1047) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 1048) (ns := [(adr t.1 0), 213232]) (w := (adr t.1 213232)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 1049) (ns := [(adr t.1 213232)]) (w := (adr t.1 213232)) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.ptr (pc := 1050) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) (ptr_dead h) fun v837 hv837 => ?_
  refine Go.alu (pc := 1051) (ns := [v837, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_eq ..).trans (ind_one (by omega))) ?_
  refine Go.taken (pc := 1052) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1054) (ns := [t.1]) (w := t.1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1055) (ns := [(w - 4), 21]) (w := (2097152 * (w - 4))) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 2097152) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1056) (ns := [(ln t), 7]) (w := (ln t % 8)) (h.text t) rfl rfl rfl rfl rfl ((a_low (k := 3) rfl (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1057) (ns := [w, 2]) (w := (4 * w)) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 4) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1058) (ns := [(4 * w), 4]) (w := (4 * (w % 2))) (h.text t) rfl rfl rfl rfl rfl ((a_bit (k := 2) rfl (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1059) (ns := [(ln t), 3]) (w := (ln t / 8)) (h.text t) rfl rfl rfl rfl rfl ((a_shr_div (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1060) (ns := [(4 * (w % 2)), (ln t / 8)]) (w := (4 * (w % 2) + (ln t / 8))) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1061) (ns := [(ln t), 7]) (w := (128 * (ln t))) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 128) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1062) (ns := [(128 * (ln t)), 896]) (w := (128 * (ln t % 8))) (h.text t) rfl rfl rfl rfl rfl (aMid (z := ln t) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1063) (ns := [(4 * (w % 2) + (ln t / 8)), (ln t % 8)]) (w := (((4 * (w % 2) + ln t / 8) ^^^ (ln t % 8)))) (h.text t) rfl rfl rfl rfl rfl ((a_xor (by omega) (by omega)).trans rfl) ?_
  refine Go.alu (pc := 1064) (ns := [(((4 * (w % 2) + ln t / 8) ^^^ (ln t % 8))), 4]) (w := (16 * ((4 * (w % 2) + ln t / 8) ^^^ (ln t % 8)))) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 16) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1065) (ns := [(16 * ((4 * (w % 2) + ln t / 8) ^^^ (ln t % 8))), (128 * (ln t % 8))]) (w := (16 * ((4 * (w % 2) + ln t / 8) ^^^ (ln t % 8)) + 128 * (ln t % 8))) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1066) (ns := [2621440, 0]) (w := 2621440) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1067) (ns := [2621440, 16777216]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1068) (ns := [2621440, 4398046511104]) (w := 4398049132544) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1069) (ns := [4398049132544, 18446744073709551615, 1]) (w := 4398049132544) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1070) (ns := [w, 10]) (w := (1024 * w)) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 1024) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1071) (ns := [(1024 * w), 2048]) (w := (2048 * (w / 2 % 2))) (h.text t) rfl rfl rfl rfl rfl ((a_bit (k := 11) rfl (by decide)).trans (by omega)) ?_
  refine Go.sel (b' := [(856, (2048 * (w / 2 % 2))), (854, 4398049132544), (850, (16 * ((4 * (w % 2) + ln t / 8) ^^^ (ln t % 8)) + 128 * (ln t % 8))), (840, (2097152 * (w - 4))), (839, t.1), (5, (k.arg 1)), (11, (k.arg 0)), (15, w), (18, (w - 4))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 1072) (ns := [(16 * ((4 * (w % 2) + ln t / 8) ^^^ (ln t % 8)) + 128 * (ln t % 8)), (2048 * (w / 2 % 2))]) (w := (rowAt w (ln t))) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by unfold rowAt; omega)) ?_
  refine Go.alu (pc := 1073) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 1074) (ns := [(adr t.1 0), (rowAt w (ln t))]) (w := (adr t.1 (rowAt w (ln t)))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 1075) (ns := [(adr t.1 (rowAt w (ln t)))]) (w := (adr t.1 (rowAt w (ln t)))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.alu (pc := 1076) (ns := [(adr t.1 (rowAt w (ln t))), 1024]) (w := (adr t.1 ((rowAt w (ln t)) + 1024))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 1077) (ns := [(adr t.1 ((rowAt w (ln t)) + 1024))]) (w := (adr t.1 ((rowAt w (ln t)) + 1024))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.alu (pc := 1078) (ns := [(adr t.1 (rowAt w (ln t))), 4096]) (w := (adr t.1 ((rowAt w (ln t)) + 4096))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 1079) (ns := [(adr t.1 ((rowAt w (ln t)) + 4096))]) (w := (adr t.1 ((rowAt w (ln t)) + 4096))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.alu (pc := 1080) (ns := [(adr t.1 (rowAt w (ln t))), 5120]) (w := (adr t.1 ((rowAt w (ln t)) + 5120))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 1081) (ns := [(adr t.1 ((rowAt w (ln t)) + 5120))]) (w := (adr t.1 ((rowAt w (ln t)) + 5120))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.alu (pc := 1082) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1083) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1084) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(869, 0), (868, 4294967295), (867, 0), (866, (adr t.1 ((rowAt w (ln t)) + 5120))), (864, (adr t.1 ((rowAt w (ln t)) + 4096))), (862, (adr t.1 ((rowAt w (ln t)) + 1024))), (860, (adr t.1 (rowAt w (ln t)))), (854, 4398049132544), (840, (2097152 * (w - 4))), (839, t.1), (5, (k.arg 1)), (11, (k.arg 0)), (15, w), (18, (w - 4))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

end
end Lachesis.MoeGemmSecond
