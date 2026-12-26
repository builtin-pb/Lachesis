import Kernels.MoeGemm.Walk

/-! # The block that has the copies made: its tiles

Written by `scripts/walk0.py`. -/

namespace Lachesis.MoeGemm
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {n : Nat} {F : List Entry}

theorem w0_head (h : Setup k d) {m : Nat} {i G it I : Nat} (hi : i = t.1.val + 148 * it) (hI : (I + 1) % 4294967296 = it) (hb : i < 2 ^ 30) {P rk : Nat} (hG : G < 32)
    (cont : Go k d t n 172 m 4 [(122, (pre k G)), (121, 32), (120, 1), (118, i), (116, it), (0, rk), (5, (k.arg 1)), (11, (k.arg 0)), (12, rk), (15, 0), (94, t.1), (98, 4398048608256), (102, 4398048870400), (106, 4398048083968), (110, 4398048346112), (113, 0), (114, P), (112, G)] F) :
    Go k d t (n + 8) 164 m 4 [(0, rk), (5, (k.arg 1)), (11, (k.arg 0)), (12, rk), (15, 0), (94, t.1), (98, 4398048608256), (102, 4398048870400), (106, 4398048083968), (110, 4398048346112), (113, 0), (114, P), (111, I), (112, G), (115, (pre k G))] (F) := by
  have hA := arg_lt h; have hc := t.1.isLt
  refine Go.alu (pc := 164) (ns := [I, 1]) (w := it) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 165) (ns := [I, 148, t.1]) (w := (((I * 148 + t.1) % 4294967296))) (h.text t) rfl rfl rfl rfl rfl ((a_mad ..).trans rfl) ?_
  refine Go.alu (pc := 166) (ns := [(((I * 148 + t.1) % 4294967296)), 148]) (w := i) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 167) (ns := [G, 32]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_eq ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 168) (ns := [1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 169) (ns := [32]) (w := 32) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 170) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 171) (ns := [(pre k G)]) (w := (pre k G)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(122, (pre k G)), (121, 32), (120, 1), (118, i), (116, it), (0, rk), (5, (k.arg 1)), (11, (k.arg 0)), (12, rk), (15, 0), (94, t.1), (98, 4398048608256), (102, 4398048870400), (106, 4398048083968), (110, 4398048346112), (113, 0), (114, P), (112, G)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem w0_out (h : Setup k d) {m : Nat} {i it I : Nat} (hi : i = t.1.val + 148 * it) (hI : (I + 1) % 4294967296 = it) (hb : i < 2 ^ 30) {P rk : Nat}
    (cont : Go k d t n 385 m 4 [(12, rk), (15, 0), (113, 0), (114, P)] F) :
    Go k d t (n + 8) 164 m 4 [(0, rk), (5, (k.arg 1)), (11, (k.arg 0)), (12, rk), (15, 0), (94, t.1), (98, 4398048608256), (102, 4398048870400), (106, 4398048083968), (110, 4398048346112), (113, 0), (114, P), (111, I), (112, 32), (115, (pre k 32))] (F) := by
  have hA := arg_lt h; have hc := t.1.isLt
  refine Go.alu (pc := 164) (ns := [I, 1]) (w := it) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 165) (ns := [I, 148, t.1]) (w := (((I * 148 + t.1) % 4294967296))) (h.text t) rfl rfl rfl rfl rfl ((a_mad ..).trans rfl) ?_
  refine Go.alu (pc := 166) (ns := [(((I * 148 + t.1) % 4294967296)), 148]) (w := i) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 167) (ns := [32, 32]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_eq ..).trans (ind_one (by omega))) ?_
  refine Go.alu (pc := 168) (ns := [1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 169) (ns := [32]) (w := 32) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 170) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.taken (pc := 202) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(12, rk), (15, 0), (113, 0), (114, P)]) ⟨rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem w0_found (h : Setup k d) {m : Nat} {i G it I : Nat} (hi : i = t.1.val + 148 * it) (hI : (I + 1) % 4294967296 = it) (hb : i < 2 ^ 30) {P rk : Nat} (hG : G < 32) (hh : i < 32 * pre k (G + 1))
    (cont : Go k d t n 186 m 4 [(127, (mbs k G)), (0, rk), (5, (k.arg 1)), (11, (k.arg 0)), (12, rk), (15, 0), (94, t.1), (98, 4398048608256), (102, 4398048870400), (106, 4398048083968), (110, 4398048346112), (113, 0), (114, P), (116, it), (118, i), (112, G), (122, (pre k G))] F) :
    Go k d t (n + 9) 172 m 4 [(0, rk), (5, (k.arg 1)), (11, (k.arg 0)), (12, rk), (15, 0), (94, t.1), (98, 4398048608256), (102, 4398048870400), (106, 4398048083968), (110, 4398048346112), (113, 0), (114, P), (120, 1), (121, 32), (116, it), (118, i), (112, G), (122, (pre k G))] (F) := by
  have hA := arg_lt h; have hc := t.1.isLt
  have hp : pre k (G + 1) = pre k G + mbs k G := rfl; have hs := pre_small h (g := G + 1) (by omega); have hn := count_lt h (g := G) (by omega); have hm := roomM h
  refine Go.alu (pc := 172) (ns := [G, 4]) (w := (4 * G)) (h.text t) rfl rfl rfl rfl rfl ((a_wide (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 173) (ns := [(k.arg 0), (4 * G)]) (w := ((k.arg 0) + 4 * G)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.count (pc := 174) (g := G) h rfl rfl (dV rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.alu (pc := 175) (ns := [(MoeGemm.count k G), 127]) (w := ((MoeGemm.count k G) + 127)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 176) (ns := [((MoeGemm.count k G) + 127), 7]) (w := (mbs k G)) (h.text t) rfl rfl rfl rfl rfl ((a_shr_div (P := 128) (by decide)).trans (by unfold mbs; omega)) ?_
  refine Go.alu (pc := 177) (ns := [(mbs k G), (pre k G)]) (w := (pre k (G + 1))) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 178) (ns := [(pre k (G + 1)), 5]) (w := (32 * (pre k (G + 1)))) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 32) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 179) (ns := [i, (32 * (pre k (G + 1)))]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_ltu ..).trans (ind_one (by omega))) ?_
  refine Go.taken (pc := 180) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(127, (mbs k G)), (0, rk), (5, (k.arg 1)), (11, (k.arg 0)), (12, rk), (15, 0), (94, t.1), (98, 4398048608256), (102, 4398048870400), (106, 4398048083968), (110, 4398048346112), (113, 0), (114, P), (116, it), (118, i), (112, G), (122, (pre k G))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem w0_next (h : Setup k d) {m : Nat} {i G it I : Nat} (hi : i = t.1.val + 148 * it) (hI : (I + 1) % 4294967296 = it) (hb : i < 2 ^ 30) {P rk : Nat} (hG : G + 1 < 32) (hh : 32 * pre k (G + 1) ≤ i)
    (cont : Go k d t n 172 m 4 [(122, (pre k (G + 1))), (112, (G + 1)), (0, rk), (5, (k.arg 1)), (11, (k.arg 0)), (12, rk), (15, 0), (94, t.1), (98, 4398048608256), (102, 4398048870400), (106, 4398048083968), (110, 4398048346112), (113, 0), (114, P), (120, 1), (121, 32), (116, it), (118, i)] F) :
    Go k d t (n + 14) 172 m 4 [(0, rk), (5, (k.arg 1)), (11, (k.arg 0)), (12, rk), (15, 0), (94, t.1), (98, 4398048608256), (102, 4398048870400), (106, 4398048083968), (110, 4398048346112), (113, 0), (114, P), (120, 1), (121, 32), (116, it), (118, i), (112, G), (122, (pre k G))] (F) := by
  have hA := arg_lt h; have hc := t.1.isLt
  have hp : pre k (G + 1) = pre k G + mbs k G := rfl; have hs := pre_small h (g := G + 1) (by omega); have hn := count_lt h (g := G) (by omega); have hm := roomM h
  refine Go.alu (pc := 172) (ns := [G, 4]) (w := (4 * G)) (h.text t) rfl rfl rfl rfl rfl ((a_wide (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 173) (ns := [(k.arg 0), (4 * G)]) (w := ((k.arg 0) + 4 * G)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.count (pc := 174) (g := G) h rfl rfl (dV rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.alu (pc := 175) (ns := [(MoeGemm.count k G), 127]) (w := ((MoeGemm.count k G) + 127)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 176) (ns := [((MoeGemm.count k G) + 127), 7]) (w := (mbs k G)) (h.text t) rfl rfl rfl rfl rfl ((a_shr_div (P := 128) (by decide)).trans (by unfold mbs; omega)) ?_
  refine Go.alu (pc := 177) (ns := [(mbs k G), (pre k G)]) (w := (pre k (G + 1))) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 178) (ns := [(pre k (G + 1)), 5]) (w := (32 * (pre k (G + 1)))) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 32) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 179) (ns := [i, (32 * (pre k (G + 1)))]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_ltu ..).trans (ind_zero (by omega))) ?_
  refine Go.past (pc := 180) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 181) (ns := [G, 1]) (w := (G + 1)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 182) (ns := [(G + 1), 32]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_eq ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 183) (ns := [(pre k (G + 1))]) (w := (pre k (G + 1))) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 184) (h.text t) rfl rfl rfl rfl ?_
  refine Go.jump (pc := 185) (h.text t) rfl rfl ?_
  refine Go.sel (b' := [(122, (pre k (G + 1))), (112, (G + 1)), (0, rk), (5, (k.arg 1)), (11, (k.arg 0)), (12, rk), (15, 0), (94, t.1), (98, 4398048608256), (102, 4398048870400), (106, 4398048083968), (110, 4398048346112), (113, 0), (114, P), (120, 1), (121, 32), (116, it), (118, i)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem w0_end (h : Setup k d) {m : Nat} {i it I : Nat} (hi : i = t.1.val + 148 * it) (hI : (I + 1) % 4294967296 = it) (hb : i < 2 ^ 30) {P rk : Nat} (hh : 32 * pre k 32 ≤ i)
    (cont : Go k d t n 385 m 4 [(12, rk), (15, 0), (113, 0), (114, P)] F) :
    Go k d t (n + 14) 172 m 4 [(0, rk), (5, (k.arg 1)), (11, (k.arg 0)), (12, rk), (15, 0), (94, t.1), (98, 4398048608256), (102, 4398048870400), (106, 4398048083968), (110, 4398048346112), (113, 0), (114, P), (120, 1), (121, 32), (116, it), (118, i), (112, 31), (122, (pre k 31))] (F) := by
  have hA := arg_lt h; have hc := t.1.isLt
  have hp : pre k (31 + 1) = pre k 31 + mbs k 31 := rfl; have hs := pre_small h (g := 31 + 1) (by omega); have hn := count_lt h (g := 31) (by omega); have hm := roomM h
  have h32 : pre k (31 + 1) = pre k 32 := rfl
  refine Go.alu (pc := 172) (ns := [31, 4]) (w := 124) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 173) (ns := [(k.arg 0), 124]) (w := ((k.arg 0) + 124)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.count (pc := 174) (g := 31) h rfl rfl (dV rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.alu (pc := 175) (ns := [(MoeGemm.count k 31), 127]) (w := ((MoeGemm.count k 31) + 127)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 176) (ns := [((MoeGemm.count k 31) + 127), 7]) (w := (mbs k 31)) (h.text t) rfl rfl rfl rfl rfl ((a_shr_div (P := 128) (by decide)).trans (by unfold mbs; omega)) ?_
  refine Go.alu (pc := 177) (ns := [(mbs k 31), (pre k 31)]) (w := (pre k 32)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 178) (ns := [(pre k 32), 5]) (w := (32 * (pre k 32))) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 32) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 179) (ns := [i, (32 * (pre k 32))]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_ltu ..).trans (ind_zero (by omega))) ?_
  refine Go.past (pc := 180) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 181) (ns := [31, 1]) (w := 32) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 182) (ns := [32, 32]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_eq ..).trans (ind_one (by omega))) ?_
  refine Go.alu (pc := 183) (ns := [(pre k 32)]) (w := (pre k 32)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 184) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.taken (pc := 202) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(12, rk), (15, 0), (113, 0), (114, P)]) ⟨rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem w0_place (h : Setup k d) {m : Nat} {i G it μ ρ X Y : Nat} (hb : i < 2 ^ 30) (hG : Here k i G) (hT : TileAt k i G μ ρ X Y) {P rk : Nat}
    (cont : Go k d t n 210 m 4 [(150, 384), (149, (14 * G)), (148, (4096 * G + X)), (147, X), (145, Y), (144, (128 * (ρ % (16 * μ) / 16))), (115, (pre k G)), (121, G), (0, rk), (5, (k.arg 1)), (11, (k.arg 0)), (12, rk), (15, 0), (94, t.1), (98, 4398048608256), (102, 4398048870400), (106, 4398048083968), (110, 4398048346112), (113, 0), (114, P), (116, it)] F) :
    Go k d t (n + 24) 186 m 4 [(0, rk), (5, (k.arg 1)), (11, (k.arg 0)), (12, rk), (15, 0), (94, t.1), (98, 4398048608256), (102, 4398048870400), (106, 4398048083968), (110, 4398048346112), (113, 0), (114, P), (116, it), (118, i), (112, G), (122, (pre k G)), (127, (mbs k G))] (F) := by
  have hG1 := hG.lt; have hG2 := hT.low; have hG3 := hT.yb; have hG4 := roomM h; have hG5 := hT.eY; have hG6 := h.host.room; have hG7 := hT.em; have hG8 := hT.er; have hG9 := hT.eX
  have hB1 := hT.pos; have hB2 := hT.rlt; have hB3 := hT.mle; have hB4 := hT.q; have hB5 := hT.row; have hB6 := hG.lo; have hB7 : k.arg 1 = M k := rfl; have hB9 : G * k.arg 1 = G * M k := rfl; have hB8 : 0 < 16 * μ := by omega
  have hD : ρ / (16 * μ) * (16 * μ) + ρ % (16 * μ) = ρ := by rw [Nat.mul_comm]; exact Nat.div_add_mod ρ (16 * μ)
  have hE := Nat.mod_lt ρ hB8
  refine Go.alu (pc := 186) (ns := [(pre k G), 5]) (w := (32 * (pre k G))) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 32) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 187) (ns := [i, (32 * (pre k G))]) (w := ρ) (h.text t) rfl rfl rfl rfl rfl ((a_sub_nat (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 188) (ns := [(mbs k G), 4]) (w := ((16 * μ))) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 16) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 189) (ns := [ρ, ((16 * μ))]) (w := ((ρ / (16 * μ)))) (h.text t) rfl rfl rfl rfl (div_ok (by omega)) ((a_div_nat (by omega) (by omega)).trans rfl) ?_
  refine Go.alu (pc := 190) (ns := [((ρ / (16 * μ))), 4]) (w := (16 * (ρ / (16 * μ)))) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 16) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 191) (ns := [((ρ / (16 * μ))), ((16 * μ))]) (w := (((ρ / (16 * μ)) * (16 * μ)))) (h.text t) rfl rfl rfl rfl rfl ((a_mul ..).trans (Nat.mod_eq_of_lt (by omega))) ?_
  refine Go.alu (pc := 192) (ns := [ρ, (((ρ / (16 * μ)) * (16 * μ)))]) (w := ((ρ % (16 * μ)))) (h.text t) rfl rfl rfl rfl rfl ((a_sub_nat (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 193) (ns := [32, (16 * (ρ / (16 * μ)))]) (w := ((32 - 16 * (ρ / (16 * μ))))) (h.text t) rfl rfl rfl rfl rfl ((a_sub_nat (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 194) (ns := [((32 - 16 * (ρ / (16 * μ)))), 16]) (w := 16) (h.text t) rfl rfl rfl rfl rfl ((a_min (by omega) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 195) (ns := [((ρ % (16 * μ))), 16]) (w := ((ρ % (16 * μ) / 16))) (h.text t) rfl rfl rfl rfl rfl ((a_div_nat (by omega) (by omega)).trans rfl) ?_
  refine Go.alu (pc := 196) (ns := [((ρ % (16 * μ) / 16)), 16]) (w := (16 * (ρ % (16 * μ) / 16))) (h.text t) rfl rfl rfl rfl rfl ((a_mul ..).trans (by omega)) ?_
  refine Go.alu (pc := 197) (ns := [((ρ % (16 * μ))), (16 * (ρ % (16 * μ) / 16))]) (w := ((ρ % (16 * μ) % 16))) (h.text t) rfl rfl rfl rfl rfl ((a_sub_nat (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 198) (ns := [(16 * (ρ / (16 * μ))), ((ρ % (16 * μ) % 16))]) (w := ((ρ / (16 * μ) * 16 + ρ % (16 * μ) % 16))) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 199) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 200) (ns := [G]) (w := G) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 201) (ns := [(pre k G)]) (w := (pre k G)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 202) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 203) (ns := [((ρ % (16 * μ) / 16)), 7]) (w := (128 * (ρ % (16 * μ) / 16))) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 128) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 204) (ns := [G, (k.arg 1), (128 * (ρ % (16 * μ) / 16))]) (w := Y) (h.text t) rfl rfl rfl rfl rfl ((a_mad ..).trans (by omega)) ?_
  refine Go.alu (pc := 205) (ns := [G, 12]) (w := (4096 * G)) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 4096) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 206) (ns := [((ρ / (16 * μ) * 16 + ρ % (16 * μ) % 16)), 7]) (w := X) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 128) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 207) (ns := [(4096 * G), X]) (w := (4096 * G + X)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 208) (ns := [G, 14]) (w := (14 * G)) (h.text t) rfl rfl rfl rfl rfl ((a_mul ..).trans (by omega)) ?_
  refine Go.alu (pc := 209) (ns := [384]) (w := 384) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(150, 384), (149, (14 * G)), (148, (4096 * G + X)), (147, X), (145, Y), (144, (128 * (ρ % (16 * μ) / 16))), (115, (pre k G)), (121, G), (0, rk), (5, (k.arg 1)), (11, (k.arg 0)), (12, rk), (15, 0), (94, t.1), (98, 4398048608256), (102, 4398048870400), (106, 4398048083968), (110, 4398048346112), (113, 0), (114, P), (116, it)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem w0_again (h : Setup k d) {m : Nat} {G it X Y s P rk a144 a148 a149 v : Nat} (hv : v ≠ 7552 ∧ v < 8192)
    (cont : Go k d t n 210 m 4 [(0, rk), (5, (k.arg 1)), (11, (k.arg 0)), (12, rk), (15, 0), (94, t.1), (98, 4398048608256), (102, 4398048870400), (106, 4398048083968), (110, 4398048346112), (113, s), (114, P), (115, (pre k G)), (116, it), (121, G), (144, a144), (145, Y), (147, X), (148, a148), (149, a149), (150, v)] F) :
    Go k d t (n + 3) 379 m 4 [(0, rk), (5, (k.arg 1)), (11, (k.arg 0)), (12, rk), (15, 0), (94, t.1), (98, 4398048608256), (102, 4398048870400), (106, 4398048083968), (110, 4398048346112), (113, s), (114, P), (115, (pre k G)), (116, it), (121, G), (144, a144), (145, Y), (147, X), (148, a148), (149, a149), (150, v)] (F) := by
  refine Go.alu (pc := 379) (ns := [v, 7552]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_eq ..).trans (ind_zero (by omega))) ?_
  refine Go.past (pc := 380) (h.text t) rfl rfl rfl rfl ?_
  refine Go.jump (pc := 381) (h.text t) rfl rfl ?_
  refine Go.sel (b' := [(0, rk), (5, (k.arg 1)), (11, (k.arg 0)), (12, rk), (15, 0), (94, t.1), (98, 4398048608256), (102, 4398048870400), (106, 4398048083968), (110, 4398048346112), (113, s), (114, P), (115, (pre k G)), (116, it), (121, G), (144, a144), (145, Y), (147, X), (148, a148), (149, a149), (150, v)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem w0_leave (h : Setup k d) {m : Nat} {G it X Y s P rk a144 a148 a149 v : Nat} (hv : v = 7552)
    (cont : Go k d t n 164 m 4 [(112, G), (111, it), (0, rk), (5, (k.arg 1)), (11, (k.arg 0)), (12, rk), (15, 0), (94, t.1), (98, 4398048608256), (102, 4398048870400), (106, 4398048083968), (110, 4398048346112), (113, s), (114, P), (115, (pre k G))] F) :
    Go k d t (n + 5) 379 m 4 [(0, rk), (5, (k.arg 1)), (11, (k.arg 0)), (12, rk), (15, 0), (94, t.1), (98, 4398048608256), (102, 4398048870400), (106, 4398048083968), (110, 4398048346112), (113, s), (114, P), (115, (pre k G)), (116, it), (121, G), (144, a144), (145, Y), (147, X), (148, a148), (149, a149), (150, v)] (F) := by
  refine Go.alu (pc := 379) (ns := [v, 7552]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_eq ..).trans (ind_one (by omega))) ?_
  refine Go.taken (pc := 380) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 382) (ns := [it]) (w := it) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 383) (ns := [G]) (w := G) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.jump (pc := 384) (h.text t) rfl rfl ?_
  refine Go.sel (b' := [(112, G), (111, it), (0, rk), (5, (k.arg 1)), (11, (k.arg 0)), (12, rk), (15, 0), (94, t.1), (98, 4398048608256), (102, 4398048870400), (106, 4398048083968), (110, 4398048346112), (113, s), (114, P), (115, (pre k G))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem w0_drain0 (h : Setup k d) {m : Nat} {N I P : Nat} (hP : P = 7 * I % 2)
    (cont : Go k d t n 1451 m 4 [(15, 0)] F) :
    Go k d t (n + 2) 385 m 4 [(12, 0), (15, 0), (113, 0), (114, P)] (F) := by
  refine Go.alu (pc := 385) (ns := [0, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 386) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(15, 0)]) ⟨rfl, trivial⟩ ?_
  exact cont

theorem w0_drain1 (h : Setup k d) {m : Nat} {N I P : Nat} (hP : P = 7 * I % 2)
    (cont : Go k d t n 1451 m 4 [(15, 0)] F) :
    Go k d t (n + 80) 385 m 4 [(12, 1), (15, 0), (113, 0), (114, P)] ((List.range 8).map (fun i => (⟨1, 64 * (N + i), m, .wait (emptyAt i) (odd (7 * I)) .cta⟩ : Entry)) ++ F) := by
  simp only [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
  refine Go.alu (pc := 385) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 386) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 387) (ns := [P, 1]) (w := (1 - P)) (h.text t) rfl rfl rfl rfl rfl ((a_flip (by omega) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 388) (ns := [0, 3]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 389) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 390) (ns := [(adr t.1 0), 0]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 391) (ns := [(adr t.1 0), 213120]) (w := (adr t.1 213120)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 392) (ns := [10000000]) (w := 10000000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 393) (o := 213120) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.alu (pc := 394) (ns := [0, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 395) (ns := [0, 1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 396) (ns := [0, 1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 397) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 398) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 399) (ns := [(1 - P), 0]) (w := (1 - P)) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.alu (pc := 400) (ns := [1, 3]) (w := 8) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 401) (ns := [(adr t.1 0), 8]) (w := (adr t.1 8)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 402) (ns := [(adr t.1 8), 213120]) (w := (adr t.1 213128)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.wait (pc := 403) (o := 213128) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.alu (pc := 404) (ns := [1, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 405) (ns := [1, 1]) (w := 2) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 406) (ns := [0, 2, 0]) (w := 2) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 407) (ns := [2, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 408) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(310, 0), (308, 2), (301, (1 - P)), (294, 10000000), (291, (adr t.1 0)), (15, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 409) (ns := [(1 - P), 0]) (w := (1 - P)) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.alu (pc := 410) (ns := [2, 3]) (w := 16) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 411) (ns := [(adr t.1 0), 16]) (w := (adr t.1 16)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 412) (ns := [(adr t.1 16), 213120]) (w := (adr t.1 213136)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.wait (pc := 413) (o := 213136) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.alu (pc := 414) (ns := [2, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 415) (ns := [2, 1]) (w := 3) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 416) (ns := [0, 3, 0]) (w := 3) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 417) (ns := [3, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 418) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 419) (ns := [(1 - P), 0]) (w := (1 - P)) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.alu (pc := 420) (ns := [3, 3]) (w := 24) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 421) (ns := [(adr t.1 0), 24]) (w := (adr t.1 24)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 422) (ns := [(adr t.1 24), 213120]) (w := (adr t.1 213144)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.wait (pc := 423) (o := 213144) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.alu (pc := 424) (ns := [3, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 425) (ns := [3, 1]) (w := 4) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 426) (ns := [0, 4, 0]) (w := 4) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 427) (ns := [4, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 428) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 429) (ns := [(1 - P), 0]) (w := (1 - P)) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.alu (pc := 430) (ns := [4, 3]) (w := 32) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 431) (ns := [(adr t.1 0), 32]) (w := (adr t.1 32)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 432) (ns := [(adr t.1 32), 213120]) (w := (adr t.1 213152)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.sel (b' := [(334, (adr t.1 213152)), (331, (1 - P)), (328, 4), (294, 10000000), (291, (adr t.1 0)), (15, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.wait (pc := 433) (o := 213152) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.alu (pc := 434) (ns := [4, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 435) (ns := [4, 1]) (w := 5) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 436) (ns := [0, 5, 0]) (w := 5) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 437) (ns := [5, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 438) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 439) (ns := [(1 - P), 0]) (w := (1 - P)) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.alu (pc := 440) (ns := [5, 3]) (w := 40) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 441) (ns := [(adr t.1 0), 40]) (w := (adr t.1 40)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 442) (ns := [(adr t.1 40), 213120]) (w := (adr t.1 213160)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.wait (pc := 443) (o := 213160) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.alu (pc := 444) (ns := [5, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 445) (ns := [5, 1]) (w := 6) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 446) (ns := [0, 6, 0]) (w := 6) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 447) (ns := [6, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 448) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 449) (ns := [(1 - P), 0]) (w := (1 - P)) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.alu (pc := 450) (ns := [6, 3]) (w := 48) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 451) (ns := [(adr t.1 0), 48]) (w := (adr t.1 48)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 452) (ns := [(adr t.1 48), 213120]) (w := (adr t.1 213168)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.wait (pc := 453) (o := 213168) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.alu (pc := 454) (ns := [6, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 455) (ns := [6, 1]) (w := 7) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 456) (ns := [0, 7, 0]) (w := 7) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(358, 7), (351, (1 - P)), (294, 10000000), (291, (adr t.1 0)), (15, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 457) (ns := [7, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 458) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 459) (ns := [(1 - P), 0]) (w := (1 - P)) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.alu (pc := 460) (ns := [7, 3]) (w := 56) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 461) (ns := [(adr t.1 0), 56]) (w := (adr t.1 56)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 462) (ns := [(adr t.1 56), 213120]) (w := (adr t.1 213176)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.wait (pc := 463) (o := 213176) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.jump (pc := 464) (h.text t) rfl rfl ?_
  refine Go.sel (b' := [(15, 0)]) ⟨rfl, trivial⟩ ?_
  exact cont

end
end Lachesis.MoeGemm
