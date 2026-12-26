import Kernels.GemmListener.StoringBase

/-! # The storing warps: the answer read, the scales loaded

Written by `scripts/storing.py`. -/

namespace Lachesis.GemmListener
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {a : Nat → Nat} {n m : Nat} {q : St} {F : List Entry}

theorem sto_read11 (h : Setup k d) {v l p : Nat} (hl : l < 128) (ht : turned k) (hy : more (a v) = true)
    (cont : Go k d t a n 1187 m 2 q [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (217, (across2 k t.1 a v)), (218, (slice k t.1 a v)), (219, 0), (221, (down2 k t.1 a v)), (278, (field k 1968 4)), (895, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (898, l), (899, l), (900, (((p + l / 32 * 2097152) % 4294967296))), (905, (adr (rk k t.1) (4 * l))), (910, 4398046774912), (911, (v % 4)), (913, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (915, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (917, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (918, (v / 4 % 2)), (919, (v % 2)), (920, (v / 2 % 2)), (931, (ind (more (a v) = true))), (932, ((2 * ((bits (a v) 32 16) / 2) + (bits (a v) 0 32) % 2))), (933, ((2 * ((bits (a v) 0 32) / 2) + (bits (a v) 32 16) % 2))), (934, (bits (a v) 48 16))] F) :
    Go k d t a (n + 42) 1093 m 2 q [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (217, (across2 k t.1 a v)), (218, (slice k t.1 a v)), (219, 0), (221, (down2 k t.1 a v)), (278, (field k 1968 4)), (895, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (898, l), (899, l), (900, (((p + l / 32 * 2097152) % 4294967296))), (905, (adr (rk k t.1) (4 * l))), (910, 4398046774912), (911, (v % 4)), (913, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (915, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (917, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (918, (v / 4 % 2)), (919, (v % 2)), (920, (v / 2 % 2))] (⟨(v + 1), 0, 1098, m, .wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta, false⟩ :: ⟨(v + 1), 0, 1101, m, .answer (v % 2) v, false⟩ :: ⟨(v + 1), 0, 1110, m, .fence (.proxy (.sp .shared)), false⟩ :: ⟨(v + 1), 0, 1111, m, .fence (.restricted (.sharedCta true)), false⟩ :: ⟨(v + 1), 0, 1115, m, .arrive 0 (backAt (v % 2)) 0 .relaxed .cluster, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ho : field k 1968 4 = 1 := by rw [h.host.order]; simp [ht]
  have hh := h.half
  have hx1 : (bits (a v) 0 32) < 4294967296 := bits_lt; have hx2 : (bits (a v) 32 16) < 65536 := bits_lt
  refine Go.alu (pc := 1093) (ns := [(v % 2), 3]) (w := (8 * (v % 2))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1094) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 1095) (ns := [(adr (rk k t.1) 0), (8 * (v % 2))]) (w := (adr (rk k t.1) (8 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1096) (ns := [(adr (rk k t.1) (8 * (v % 2))), 208]) (w := (adr (rk k t.1) (8 * (v % 2) + 208))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1097) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 1098) (r := (rk k t.1)) (o := (8 * (v % 2) + 208)) (u := (v / 2 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 1099) (ns := [(adr (rk k t.1) (8 * (v % 2))), (8 * (v % 2))]) (w := (adr (rk k t.1) (16 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1100) (ns := [(adr (rk k t.1) (16 * (v % 2))), 352]) (w := (adr (rk k t.1) (16 * (v % 2) + 352))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.answer (pc := 1101) (s := (v % 2)) (c := v) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) (by unfold respAt; omega)) (by omega) ?_
  refine Go.yes (pc := 1102) h rfl rfl rfl ?_
  refine Go.alu (pc := 1103) (ns := [1, 0, (ind (more (a v) = true))]) (w := (ind (more (a v) = true))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.overNot (pc := 1104) h rfl rfl rfl (ind_ne.2 hy) ?_
  refine Go.overNot (pc := 1105) h rfl rfl rfl (ind_ne.2 hy) ?_
  refine Go.overNot (pc := 1106) h rfl rfl rfl (ind_ne.2 hy) ?_
  refine Go.field (pc := 1107) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
  refine Go.field (pc := 1108) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
  refine Go.field (pc := 1109) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
  refine Go.fence (pc := 1110) h rfl rfl rfl (by omega) nofun ?_
  refine Go.fence (pc := 1111) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 1112) (ns := [(adr (rk k t.1) (8 * (v % 2))), 224]) (w := (adr (rk k t.1) (8 * (v % 2) + 224))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1113) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 1114) (r := (rk k t.1)) (o := (8 * (v % 2) + 224)) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 1115) (r := 0) (o := (8 * (v % 2) + 224)) (tx := 0) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v938 =>  ?_
  refine Go.alu (pc := 1116) (ns := [0, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (217, (across2 k t.1 a v)), (218, (slice k t.1 a v)), (219, 0), (221, (down2 k t.1 a v)), (278, (field k 1968 4)), (895, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (898, l), (899, l), (900, (((p + l / 32 * 2097152) % 4294967296))), (905, (adr (rk k t.1) (4 * l))), (910, 4398046774912), (911, (v % 4)), (913, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (915, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (917, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (918, (v / 4 % 2)), (919, (v % 2)), (920, (v / 2 % 2)), (931, (ind (more (a v) = true))), (932, (bits (a v) 0 32)), (933, (bits (a v) 32 16)), (934, (bits (a v) 48 16)), (939, 1)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.taken (pc := 1117) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1170) (ns := [(field k 1968 4), 1]) (w := 0) h rfl rfl rfl rfl rfl (by rw [ho]; rfl) ?_
  refine Go.past (pc := 1171) h rfl rfl rfl rfl ?_
  refine Go.known (pc := 1172) (o := 1952) (z := 0) h rfl rfl rfl rfl (by decide) (by decide) hh.2.2.2.2.2 ?_
  refine Go.known4 (pc := 1173) (o := 1936) (z0 := 2147483648) (z1 := 0) (z2 := 2) (z3 := 2147483648) h rfl rfl rfl rfl (by decide) (by decide) hh.2.1 hh.2.2.1 hh.2.2.2.1 hh.2.2.2.2.1 ?_
  refine Go.known (pc := 1174) (o := 1932) (z := 2) h rfl rfl rfl rfl (by decide) (by decide) hh.1 ?_
  refine Go.alu (pc := 1175) (ns := [2, 1]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1176) (ns := [(bits (a v) 0 32), 2147483648]) (w := ((bits (a v) 0 32) / 2)) h rfl rfl rfl rfl rfl (half (by omega)) ?_
  refine Go.alu (pc := 1177) (ns := [((bits (a v) 0 32) / 2), 0]) (w := ((bits (a v) 0 32) / 2)) h rfl rfl rfl rfl rfl ((a_shr_div (P := 1) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1178) (ns := [(bits (a v) 0 32), ((bits (a v) 0 32) / 2), 0]) (w := ((bits (a v) 0 32) / 2)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1179) (ns := [2, 1]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1180) (ns := [(bits (a v) 32 16), 2147483648]) (w := ((bits (a v) 32 16) / 2)) h rfl rfl rfl rfl rfl (half (by omega)) ?_
  refine Go.alu (pc := 1181) (ns := [((bits (a v) 32 16) / 2), 0]) (w := ((bits (a v) 32 16) / 2)) h rfl rfl rfl rfl rfl ((a_shr_div (P := 1) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1182) (ns := [(bits (a v) 32 16), ((bits (a v) 32 16) / 2), 0]) (w := ((bits (a v) 32 16) / 2)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1183) (ns := [((bits (a v) 32 16) / 2), ((bits (a v) 0 32) / 2)]) (w := (ofInt 32 (((bits (a v) 32 16) / 2 : Nat) - ((bits (a v) 0 32) / 2 : Nat) : Int))) h rfl rfl rfl rfl rfl (a_sub ..) ?_
  refine Go.alu (pc := 1184) (ns := [(ofInt 32 (((bits (a v) 32 16) / 2 : Nat) - ((bits (a v) 0 32) / 2 : Nat) : Int)), 2, (bits (a v) 0 32)]) (w := ((2 * ((bits (a v) 32 16) / 2) + (bits (a v) 0 32) % 2))) h rfl rfl rfl rfl rfl (turnd rfl (by omega)) ?_
  refine Go.alu (pc := 1185) (ns := [((bits (a v) 0 32) / 2), ((bits (a v) 32 16) / 2)]) (w := (ofInt 32 (((bits (a v) 0 32) / 2 : Nat) - ((bits (a v) 32 16) / 2 : Nat) : Int))) h rfl rfl rfl rfl rfl (a_sub ..) ?_
  refine Go.alu (pc := 1186) (ns := [(ofInt 32 (((bits (a v) 0 32) / 2 : Nat) - ((bits (a v) 32 16) / 2 : Nat) : Int)), 2, (bits (a v) 32 16)]) (w := ((2 * ((bits (a v) 0 32) / 2) + (bits (a v) 32 16) % 2))) h rfl rfl rfl rfl rfl (turnd rfl (by omega)) ?_
  refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (217, (across2 k t.1 a v)), (218, (slice k t.1 a v)), (219, 0), (221, (down2 k t.1 a v)), (278, (field k 1968 4)), (895, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (898, l), (899, l), (900, (((p + l / 32 * 2097152) % 4294967296))), (905, (adr (rk k t.1) (4 * l))), (910, 4398046774912), (911, (v % 4)), (913, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (915, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (917, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (918, (v / 4 % 2)), (919, (v % 2)), (920, (v / 2 % 2)), (931, (ind (more (a v) = true))), (932, ((2 * ((bits (a v) 32 16) / 2) + (bits (a v) 0 32) % 2))), (933, ((2 * ((bits (a v) 0 32) / 2) + (bits (a v) 32 16) % 2))), (934, (bits (a v) 48 16))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem sto_read10 (h : Setup k d) {v l p : Nat} (hl : l < 128) (ht : turned k) (hy : ¬more (a v) = true)
    (cont : Go k d t a n 1187 m 2 q [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (217, (across2 k t.1 a v)), (218, (slice k t.1 a v)), (219, 0), (221, (down2 k t.1 a v)), (278, (field k 1968 4)), (895, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (898, l), (899, l), (900, (((p + l / 32 * 2097152) % 4294967296))), (905, (adr (rk k t.1) (4 * l))), (910, 4398046774912), (911, (v % 4)), (913, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (915, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (917, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (918, (v / 4 % 2)), (919, (v % 2)), (920, (v / 2 % 2)), (931, (ind (more (a v) = true))), (932, 0), (933, 0), (934, 0)] F) :
    Go k d t a (n + 42) 1093 m 2 q [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (217, (across2 k t.1 a v)), (218, (slice k t.1 a v)), (219, 0), (221, (down2 k t.1 a v)), (278, (field k 1968 4)), (895, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (898, l), (899, l), (900, (((p + l / 32 * 2097152) % 4294967296))), (905, (adr (rk k t.1) (4 * l))), (910, 4398046774912), (911, (v % 4)), (913, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (915, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (917, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (918, (v / 4 % 2)), (919, (v % 2)), (920, (v / 2 % 2))] (⟨(v + 1), 0, 1098, m, .wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta, false⟩ :: ⟨(v + 1), 0, 1101, m, .answer (v % 2) v, false⟩ :: ⟨(v + 1), 0, 1110, m, .fence (.proxy (.sp .shared)), false⟩ :: ⟨(v + 1), 0, 1111, m, .fence (.restricted (.sharedCta true)), false⟩ :: ⟨(v + 1), 0, 1115, m, .arrive 0 (backAt (v % 2)) 0 .relaxed .cluster, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ho : field k 1968 4 = 1 := by rw [h.host.order]; simp [ht]
  have hh := h.half
  have hx1 : (bits (a v) 0 32) < 4294967296 := bits_lt; have hx2 : (bits (a v) 32 16) < 65536 := bits_lt
  refine Go.alu (pc := 1093) (ns := [(v % 2), 3]) (w := (8 * (v % 2))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1094) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 1095) (ns := [(adr (rk k t.1) 0), (8 * (v % 2))]) (w := (adr (rk k t.1) (8 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1096) (ns := [(adr (rk k t.1) (8 * (v % 2))), 208]) (w := (adr (rk k t.1) (8 * (v % 2) + 208))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1097) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 1098) (r := (rk k t.1)) (o := (8 * (v % 2) + 208)) (u := (v / 2 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 1099) (ns := [(adr (rk k t.1) (8 * (v % 2))), (8 * (v % 2))]) (w := (adr (rk k t.1) (16 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1100) (ns := [(adr (rk k t.1) (16 * (v % 2))), 352]) (w := (adr (rk k t.1) (16 * (v % 2) + 352))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.answer (pc := 1101) (s := (v % 2)) (c := v) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) (by unfold respAt; omega)) (by omega) ?_
  refine Go.yes (pc := 1102) h rfl rfl rfl ?_
  refine Go.alu (pc := 1103) (ns := [1, 0, (ind (more (a v) = true))]) (w := (ind (more (a v) = true))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.movNot (pc := 1104) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.movNot (pc := 1105) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.movNot (pc := 1106) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.past (pc := 1107) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.past (pc := 1108) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.past (pc := 1109) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.fence (pc := 1110) h rfl rfl rfl (by omega) nofun ?_
  refine Go.fence (pc := 1111) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 1112) (ns := [(adr (rk k t.1) (8 * (v % 2))), 224]) (w := (adr (rk k t.1) (8 * (v % 2) + 224))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1113) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 1114) (r := (rk k t.1)) (o := (8 * (v % 2) + 224)) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 1115) (r := 0) (o := (8 * (v % 2) + 224)) (tx := 0) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v938 =>  ?_
  refine Go.alu (pc := 1116) (ns := [0, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (217, (across2 k t.1 a v)), (218, (slice k t.1 a v)), (219, 0), (221, (down2 k t.1 a v)), (278, (field k 1968 4)), (895, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (898, l), (899, l), (900, (((p + l / 32 * 2097152) % 4294967296))), (905, (adr (rk k t.1) (4 * l))), (910, 4398046774912), (911, (v % 4)), (913, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (915, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (917, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (918, (v / 4 % 2)), (919, (v % 2)), (920, (v / 2 % 2)), (931, (ind (more (a v) = true))), (932, 0), (933, 0), (934, 0), (939, 1)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.taken (pc := 1117) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1170) (ns := [(field k 1968 4), 1]) (w := 0) h rfl rfl rfl rfl rfl (by rw [ho]; rfl) ?_
  refine Go.past (pc := 1171) h rfl rfl rfl rfl ?_
  refine Go.known (pc := 1172) (o := 1952) (z := 0) h rfl rfl rfl rfl (by decide) (by decide) hh.2.2.2.2.2 ?_
  refine Go.known4 (pc := 1173) (o := 1936) (z0 := 2147483648) (z1 := 0) (z2 := 2) (z3 := 2147483648) h rfl rfl rfl rfl (by decide) (by decide) hh.2.1 hh.2.2.1 hh.2.2.2.1 hh.2.2.2.2.1 ?_
  refine Go.known (pc := 1174) (o := 1932) (z := 2) h rfl rfl rfl rfl (by decide) (by decide) hh.1 ?_
  refine Go.alu (pc := 1175) (ns := [2, 1]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1176) (ns := [0, 2147483648]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1177) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1178) (ns := [0, 0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1179) (ns := [2, 1]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1180) (ns := [0, 2147483648]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1181) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1182) (ns := [0, 0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1183) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1184) (ns := [0, 2, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1185) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1186) (ns := [0, 2, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (217, (across2 k t.1 a v)), (218, (slice k t.1 a v)), (219, 0), (221, (down2 k t.1 a v)), (278, (field k 1968 4)), (895, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (898, l), (899, l), (900, (((p + l / 32 * 2097152) % 4294967296))), (905, (adr (rk k t.1) (4 * l))), (910, 4398046774912), (911, (v % 4)), (913, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (915, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (917, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (918, (v / 4 % 2)), (919, (v % 2)), (920, (v / 2 % 2)), (931, (ind (more (a v) = true))), (932, 0), (933, 0), (934, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem sto_read01 (h : Setup k d) {v l p : Nat} (hl : l < 128) (ht : ¬turned k) (hy : more (a v) = true)
    (cont : Go k d t a n 1187 m 2 q [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (217, (across2 k t.1 a v)), (218, (slice k t.1 a v)), (219, 0), (221, (down2 k t.1 a v)), (278, (field k 1968 4)), (895, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (898, l), (899, l), (900, (((p + l / 32 * 2097152) % 4294967296))), (905, (adr (rk k t.1) (4 * l))), (910, 4398046774912), (911, (v % 4)), (913, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (915, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (917, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (918, (v / 4 % 2)), (919, (v % 2)), (920, (v / 2 % 2)), (931, (ind (more (a v) = true))), (932, (bits (a v) 0 32)), (933, (bits (a v) 32 16)), (934, (bits (a v) 48 16))] F) :
    Go k d t a (n + 27) 1093 m 2 q [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (217, (across2 k t.1 a v)), (218, (slice k t.1 a v)), (219, 0), (221, (down2 k t.1 a v)), (278, (field k 1968 4)), (895, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (898, l), (899, l), (900, (((p + l / 32 * 2097152) % 4294967296))), (905, (adr (rk k t.1) (4 * l))), (910, 4398046774912), (911, (v % 4)), (913, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (915, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (917, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (918, (v / 4 % 2)), (919, (v % 2)), (920, (v / 2 % 2))] (⟨(v + 1), 0, 1098, m, .wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta, false⟩ :: ⟨(v + 1), 0, 1101, m, .answer (v % 2) v, false⟩ :: ⟨(v + 1), 0, 1110, m, .fence (.proxy (.sp .shared)), false⟩ :: ⟨(v + 1), 0, 1111, m, .fence (.restricted (.sharedCta true)), false⟩ :: ⟨(v + 1), 0, 1115, m, .arrive 0 (backAt (v % 2)) 0 .relaxed .cluster, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ho : field k 1968 4 = 0 := by rw [h.host.order]; simp [ht]
  have hh := h.half
  have hx1 : (bits (a v) 0 32) < 4294967296 := bits_lt; have hx2 : (bits (a v) 32 16) < 65536 := bits_lt
  refine Go.alu (pc := 1093) (ns := [(v % 2), 3]) (w := (8 * (v % 2))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1094) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 1095) (ns := [(adr (rk k t.1) 0), (8 * (v % 2))]) (w := (adr (rk k t.1) (8 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1096) (ns := [(adr (rk k t.1) (8 * (v % 2))), 208]) (w := (adr (rk k t.1) (8 * (v % 2) + 208))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1097) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 1098) (r := (rk k t.1)) (o := (8 * (v % 2) + 208)) (u := (v / 2 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 1099) (ns := [(adr (rk k t.1) (8 * (v % 2))), (8 * (v % 2))]) (w := (adr (rk k t.1) (16 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1100) (ns := [(adr (rk k t.1) (16 * (v % 2))), 352]) (w := (adr (rk k t.1) (16 * (v % 2) + 352))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.answer (pc := 1101) (s := (v % 2)) (c := v) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) (by unfold respAt; omega)) (by omega) ?_
  refine Go.yes (pc := 1102) h rfl rfl rfl ?_
  refine Go.alu (pc := 1103) (ns := [1, 0, (ind (more (a v) = true))]) (w := (ind (more (a v) = true))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.overNot (pc := 1104) h rfl rfl rfl (ind_ne.2 hy) ?_
  refine Go.overNot (pc := 1105) h rfl rfl rfl (ind_ne.2 hy) ?_
  refine Go.overNot (pc := 1106) h rfl rfl rfl (ind_ne.2 hy) ?_
  refine Go.field (pc := 1107) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
  refine Go.field (pc := 1108) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
  refine Go.field (pc := 1109) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
  refine Go.fence (pc := 1110) h rfl rfl rfl (by omega) nofun ?_
  refine Go.fence (pc := 1111) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 1112) (ns := [(adr (rk k t.1) (8 * (v % 2))), 224]) (w := (adr (rk k t.1) (8 * (v % 2) + 224))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1113) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 1114) (r := (rk k t.1)) (o := (8 * (v % 2) + 224)) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 1115) (r := 0) (o := (8 * (v % 2) + 224)) (tx := 0) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v938 =>  ?_
  refine Go.alu (pc := 1116) (ns := [0, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (217, (across2 k t.1 a v)), (218, (slice k t.1 a v)), (219, 0), (221, (down2 k t.1 a v)), (278, (field k 1968 4)), (895, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (898, l), (899, l), (900, (((p + l / 32 * 2097152) % 4294967296))), (905, (adr (rk k t.1) (4 * l))), (910, 4398046774912), (911, (v % 4)), (913, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (915, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (917, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (918, (v / 4 % 2)), (919, (v % 2)), (920, (v / 2 % 2)), (931, (ind (more (a v) = true))), (932, (bits (a v) 0 32)), (933, (bits (a v) 32 16)), (934, (bits (a v) 48 16)), (939, 1)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.taken (pc := 1117) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1170) (ns := [(field k 1968 4), 1]) (w := 1) h rfl rfl rfl rfl rfl (by rw [ho]; rfl) ?_
  refine Go.taken (pc := 1171) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (217, (across2 k t.1 a v)), (218, (slice k t.1 a v)), (219, 0), (221, (down2 k t.1 a v)), (278, (field k 1968 4)), (895, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (898, l), (899, l), (900, (((p + l / 32 * 2097152) % 4294967296))), (905, (adr (rk k t.1) (4 * l))), (910, 4398046774912), (911, (v % 4)), (913, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (915, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (917, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (918, (v / 4 % 2)), (919, (v % 2)), (920, (v / 2 % 2)), (931, (ind (more (a v) = true))), (932, (bits (a v) 0 32)), (933, (bits (a v) 32 16)), (934, (bits (a v) 48 16))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem sto_read00 (h : Setup k d) {v l p : Nat} (hl : l < 128) (ht : ¬turned k) (hy : ¬more (a v) = true)
    (cont : Go k d t a n 1187 m 2 q [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (217, (across2 k t.1 a v)), (218, (slice k t.1 a v)), (219, 0), (221, (down2 k t.1 a v)), (278, (field k 1968 4)), (895, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (898, l), (899, l), (900, (((p + l / 32 * 2097152) % 4294967296))), (905, (adr (rk k t.1) (4 * l))), (910, 4398046774912), (911, (v % 4)), (913, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (915, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (917, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (918, (v / 4 % 2)), (919, (v % 2)), (920, (v / 2 % 2)), (931, (ind (more (a v) = true))), (932, 0), (933, 0), (934, 0)] F) :
    Go k d t a (n + 27) 1093 m 2 q [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (217, (across2 k t.1 a v)), (218, (slice k t.1 a v)), (219, 0), (221, (down2 k t.1 a v)), (278, (field k 1968 4)), (895, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (898, l), (899, l), (900, (((p + l / 32 * 2097152) % 4294967296))), (905, (adr (rk k t.1) (4 * l))), (910, 4398046774912), (911, (v % 4)), (913, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (915, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (917, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (918, (v / 4 % 2)), (919, (v % 2)), (920, (v / 2 % 2))] (⟨(v + 1), 0, 1098, m, .wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta, false⟩ :: ⟨(v + 1), 0, 1101, m, .answer (v % 2) v, false⟩ :: ⟨(v + 1), 0, 1110, m, .fence (.proxy (.sp .shared)), false⟩ :: ⟨(v + 1), 0, 1111, m, .fence (.restricted (.sharedCta true)), false⟩ :: ⟨(v + 1), 0, 1115, m, .arrive 0 (backAt (v % 2)) 0 .relaxed .cluster, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ho : field k 1968 4 = 0 := by rw [h.host.order]; simp [ht]
  have hh := h.half
  have hx1 : (bits (a v) 0 32) < 4294967296 := bits_lt; have hx2 : (bits (a v) 32 16) < 65536 := bits_lt
  refine Go.alu (pc := 1093) (ns := [(v % 2), 3]) (w := (8 * (v % 2))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1094) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 1095) (ns := [(adr (rk k t.1) 0), (8 * (v % 2))]) (w := (adr (rk k t.1) (8 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1096) (ns := [(adr (rk k t.1) (8 * (v % 2))), 208]) (w := (adr (rk k t.1) (8 * (v % 2) + 208))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1097) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 1098) (r := (rk k t.1)) (o := (8 * (v % 2) + 208)) (u := (v / 2 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 1099) (ns := [(adr (rk k t.1) (8 * (v % 2))), (8 * (v % 2))]) (w := (adr (rk k t.1) (16 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1100) (ns := [(adr (rk k t.1) (16 * (v % 2))), 352]) (w := (adr (rk k t.1) (16 * (v % 2) + 352))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.answer (pc := 1101) (s := (v % 2)) (c := v) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) (by unfold respAt; omega)) (by omega) ?_
  refine Go.yes (pc := 1102) h rfl rfl rfl ?_
  refine Go.alu (pc := 1103) (ns := [1, 0, (ind (more (a v) = true))]) (w := (ind (more (a v) = true))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.movNot (pc := 1104) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.movNot (pc := 1105) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.movNot (pc := 1106) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.past (pc := 1107) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.past (pc := 1108) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.past (pc := 1109) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.fence (pc := 1110) h rfl rfl rfl (by omega) nofun ?_
  refine Go.fence (pc := 1111) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 1112) (ns := [(adr (rk k t.1) (8 * (v % 2))), 224]) (w := (adr (rk k t.1) (8 * (v % 2) + 224))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1113) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 1114) (r := (rk k t.1)) (o := (8 * (v % 2) + 224)) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 1115) (r := 0) (o := (8 * (v % 2) + 224)) (tx := 0) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v938 =>  ?_
  refine Go.alu (pc := 1116) (ns := [0, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (217, (across2 k t.1 a v)), (218, (slice k t.1 a v)), (219, 0), (221, (down2 k t.1 a v)), (278, (field k 1968 4)), (895, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (898, l), (899, l), (900, (((p + l / 32 * 2097152) % 4294967296))), (905, (adr (rk k t.1) (4 * l))), (910, 4398046774912), (911, (v % 4)), (913, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (915, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (917, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (918, (v / 4 % 2)), (919, (v % 2)), (920, (v / 2 % 2)), (931, (ind (more (a v) = true))), (932, 0), (933, 0), (934, 0), (939, 1)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.taken (pc := 1117) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1170) (ns := [(field k 1968 4), 1]) (w := 1) h rfl rfl rfl rfl rfl (by rw [ho]; rfl) ?_
  refine Go.taken (pc := 1171) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (217, (across2 k t.1 a v)), (218, (slice k t.1 a v)), (219, 0), (221, (down2 k t.1 a v)), (278, (field k 1968 4)), (895, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (898, l), (899, l), (900, (((p + l / 32 * 2097152) % 4294967296))), (905, (adr (rk k t.1) (4 * l))), (910, 4398046774912), (911, (v % 4)), (913, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (915, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (917, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (918, (v / 4 % 2)), (919, (v % 2)), (920, (v / 2 % 2)), (931, (ind (more (a v) = true))), (932, 0), (933, 0), (934, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem sto_row_one (h : Setup k d) {v l p dn dc sl : Nat} (hl : l < 128) (h1 : field k 1288 1 = 0) (hR : Real k a v → (firstCol k t.1 a v) < 2 ^ 31 ∧ (ownRow k t.1 a v) < 2 ^ 31)
    (cont : ∀ (q1 : St) (r u : Nat), q1.ptr = q.ptr → (isRow k t.1 a v l = true → r = q1.row) → (((firstCol k t.1 a v) < 2 ^ 31 → u = (Arr.weightScale.addr k + 4 * ((firstCol k t.1 a v) + l)) % 2 ^ 64) ∧ u < 2 ^ 64) → Go k d t a n 1309 m 2 q1 [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (218, (slice k t.1 a v)), (219, 0), (278, (field k 1968 4)), (895, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (898, l), (899, l), (900, (((p + l / 32 * 2097152) % 4294967296))), (905, (adr (rk k t.1) (4 * l))), (910, 4398046774912), (911, (v % 4)), (913, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (915, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (917, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (918, (v / 4 % 2)), (920, (v / 2 % 2)), (931, (ind (more (a v) = true))), (932, dn), (933, dc), (934, sl), (1013, ((v % 2) + 1)), (1014, (ownRow k t.1 a v)), (1015, (firstCol k t.1 a v)), (1024, u), (1025, r)] F) :
    Go k d t a (n + 17) 1187 m 2 q [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (217, (across2 k t.1 a v)), (218, (slice k t.1 a v)), (219, 0), (221, (down2 k t.1 a v)), (278, (field k 1968 4)), (895, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (898, l), (899, l), (900, (((p + l / 32 * 2097152) % 4294967296))), (905, (adr (rk k t.1) (4 * l))), (910, 4398046774912), (911, (v % 4)), (913, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (915, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (917, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (918, (v / 4 % 2)), (919, (v % 2)), (920, (v / 2 % 2)), (931, (ind (more (a v) = true))), (932, dn), (933, dc), (934, sl)] (⟨(v + 1), 0, 1202, m, .row 0, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hfr : (ownRow k t.1 a v) % 128 = 0 ∧ (ownRow k t.1 a v) < 4294967296 := own_row
  have hfc : (firstCol k t.1 a v) % 128 = 0 ∧ (firstCol k t.1 a v) < 4294967296 := first_col
  have hz := h.sizes
  refine Go.alu (pc := 1187) (ns := [(field k 1288 1), 0]) (w := 0) h rfl rfl rfl rfl rfl (by rw [h1]; rfl) ?_
  refine Go.alu (pc := 1188) (ns := [l]) (w := l) h rfl rfl rfl rfl rfl ((a_cvt ..).trans (by omega)) ?_
  refine Go.alu (pc := 1189) (ns := [(v % 2), 1]) (w := ((v % 2) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1190) (ns := [(down2 k t.1 a v), 7]) (w := (ownRow k t.1 a v)) h rfl rfl rfl rfl rfl ((a_shl (P := 128) (by decide)).trans rfl) ?_
  refine Go.alu (pc := 1191) (ns := [(across2 k t.1 a v), 7]) (w := (firstCol k t.1 a v)) h rfl rfl rfl rfl rfl ((a_shl (P := 128) (by decide)).trans rfl) ?_
  refine Go.any (pc := 1192) (ns := [(ownRow k t.1 a v)]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v1016 e1016 =>  ?_
  refine Go.any (pc := 1193) (ns := [v1016, l]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v1017 e1017 =>  ?_
  refine Go.any (pc := 1194) (ns := [v1017, 2]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v1018 e1018 =>  ?_
  refine Go.any (pc := 1195) (ns := [(Arr.tokenScale.addr k), v1018]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v1019 e1019 =>  ?_
  refine Go.alu (pc := 1196) (ns := [(ownRow k t.1 a v), l]) (w := ((ownRow k t.1 a v) + l)) h rfl rfl rfl rfl rfl (below (j := 7) (by omega) hl rfl (by omega)) ?_
  refine Go.any (pc := 1197) (ns := [(firstCol k t.1 a v)]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v1021 e1021 =>  ?_
  refine Go.any (pc := 1198) (ns := [v1021, l]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v1022 e1022 =>  ?_
  refine Go.any (pc := 1199) (ns := [v1022, 2]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v1023 e1023 =>  ?_
  refine Go.any (pc := 1200) (ns := [(Arr.weightScale.addr k), v1023]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v1024 e1024 =>  ?_
  refine Go.past (pc := 1201) h rfl rfl rfl rfl ?_
  refine Go.row (pc := 1202) h rfl rfl rfl (by omega) (dV rfl h.scaleTop.1 rfl) (.inl (oneRow h1)) fun e1202 =>  ?_
  refine Go.jump (pc := 1203) h rfl rfl ?_
  refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (218, (slice k t.1 a v)), (219, 0), (278, (field k 1968 4)), (895, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (898, l), (899, l), (900, (((p + l / 32 * 2097152) % 4294967296))), (905, (adr (rk k t.1) (4 * l))), (910, 4398046774912), (911, (v % 4)), (913, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (915, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (917, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (918, (v / 4 % 2)), (920, (v / 2 % 2)), (931, (ind (more (a v) = true))), (932, dn), (933, dc), (934, sl), (1013, ((v % 2) + 1)), (1014, (ownRow k t.1 a v)), (1015, (firstCol k t.1 a v)), (1024, v1024), (1025, e1202)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont { q with row := e1202 } e1202 _ rfl (fun _ => rfl) ⟨scaleAddr e1021 e1022 e1023 e1024 (by omega) hl, add64_lt e1024⟩

theorem sto_row_low (h : Setup k d) {v l p dn dc sl : Nat} (hl : l < 128) (h1 : field k 1288 1 = 1) (hL : Low ((ownRow k t.1 a v) + l) (M k)) (hR : Real k a v → (firstCol k t.1 a v) < 2 ^ 31 ∧ (ownRow k t.1 a v) < 2 ^ 31)
    (cont : ∀ (q1 : St) (r u : Nat), q1.ptr = q.ptr → (isRow k t.1 a v l = true → r = q1.row) → (((firstCol k t.1 a v) < 2 ^ 31 → u = (Arr.weightScale.addr k + 4 * ((firstCol k t.1 a v) + l)) % 2 ^ 64) ∧ u < 2 ^ 64) → Go k d t a n 1309 m 2 q1 [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (218, (slice k t.1 a v)), (219, 0), (278, (field k 1968 4)), (895, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (898, l), (899, l), (900, (((p + l / 32 * 2097152) % 4294967296))), (905, (adr (rk k t.1) (4 * l))), (910, 4398046774912), (911, (v % 4)), (913, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (915, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (917, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (918, (v / 4 % 2)), (920, (v / 2 % 2)), (931, (ind (more (a v) = true))), (932, dn), (933, dc), (934, sl), (1013, ((v % 2) + 1)), (1014, (ownRow k t.1 a v)), (1015, (firstCol k t.1 a v)), (1024, u), (1025, r)] F) :
    Go k d t a (n + 120) 1187 m 2 q [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (217, (across2 k t.1 a v)), (218, (slice k t.1 a v)), (219, 0), (221, (down2 k t.1 a v)), (278, (field k 1968 4)), (895, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (898, l), (899, l), (900, (((p + l / 32 * 2097152) % 4294967296))), (905, (adr (rk k t.1) (4 * l))), (910, 4398046774912), (911, (v % 4)), (913, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (915, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (917, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (918, (v / 4 % 2)), (919, (v % 2)), (920, (v / 2 % 2)), (931, (ind (more (a v) = true))), (932, dn), (933, dc), (934, sl)] (⟨(v + 1), 0, 1308, m, .row ((ownRow k t.1 a v) + l), false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hfr : (ownRow k t.1 a v) % 128 = 0 ∧ (ownRow k t.1 a v) < 4294967296 := own_row
  have hfc : (firstCol k t.1 a v) % 128 = 0 ∧ (firstCol k t.1 a v) < 4294967296 := first_col
  have hz := h.sizes
  refine Go.alu (pc := 1187) (ns := [(field k 1288 1), 0]) (w := 1) h rfl rfl rfl rfl rfl (by rw [h1]; rfl) ?_
  refine Go.alu (pc := 1188) (ns := [l]) (w := l) h rfl rfl rfl rfl rfl ((a_cvt ..).trans (by omega)) ?_
  refine Go.alu (pc := 1189) (ns := [(v % 2), 1]) (w := ((v % 2) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1190) (ns := [(down2 k t.1 a v), 7]) (w := (ownRow k t.1 a v)) h rfl rfl rfl rfl rfl ((a_shl (P := 128) (by decide)).trans rfl) ?_
  refine Go.alu (pc := 1191) (ns := [(across2 k t.1 a v), 7]) (w := (firstCol k t.1 a v)) h rfl rfl rfl rfl rfl ((a_shl (P := 128) (by decide)).trans rfl) ?_
  refine Go.any (pc := 1192) (ns := [(ownRow k t.1 a v)]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v1016 e1016 =>  ?_
  refine Go.any (pc := 1193) (ns := [v1016, l]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v1017 e1017 =>  ?_
  refine Go.any (pc := 1194) (ns := [v1017, 2]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v1018 e1018 =>  ?_
  refine Go.any (pc := 1195) (ns := [(Arr.tokenScale.addr k), v1018]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v1019 e1019 =>  ?_
  refine Go.alu (pc := 1196) (ns := [(ownRow k t.1 a v), l]) (w := ((ownRow k t.1 a v) + l)) h rfl rfl rfl rfl rfl (below (j := 7) (by omega) hl rfl (by omega)) ?_
  refine Go.any (pc := 1197) (ns := [(firstCol k t.1 a v)]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v1021 e1021 =>  ?_
  refine Go.any (pc := 1198) (ns := [v1021, l]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v1022 e1022 =>  ?_
  refine Go.any (pc := 1199) (ns := [v1022, 2]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v1023 e1023 =>  ?_
  refine Go.any (pc := 1200) (ns := [(Arr.weightScale.addr k), v1023]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v1024 e1024 =>  ?_
  refine Go.taken (pc := 1201) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1204) (ns := [((ownRow k t.1 a v) + l), (M k)]) (w := (ind (¬Low ((ownRow k t.1 a v) + l) (M k)))) h rfl rfl rfl rfl rfl (geLow (by omega) (by omega)) ?_
  refine Go.alu (pc := 1205) (ns := [((ownRow k t.1 a v) + l), (M k)]) (w := (ind (Low ((ownRow k t.1 a v) + l) (M k)))) h rfl rfl rfl rfl rfl (ltLow (by omega) (by omega)) ?_
  refine Go.alu (pc := 1206) (ns := [65534, 0, (ind (Low ((ownRow k t.1 a v) + l) (M k)))]) (w := 65534) h rfl rfl rfl rfl rfl (selInd (ite_eq_left hL).symm) ?_
  refine Go.alu (pc := 1207) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1208) h rfl rfl rfl (ind_zero (not_not_intro hL)) ?_
  refine Go.scale (pc := 1209) h rfl rfl (dV rfl (add64_lt e1019) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1016 e1017 e1018 e1019 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1209 =>  ?_
  refine Go.alu (pc := 1210) (ns := [65534, 2]) (w := 2) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1211) (ns := [2, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1212) h rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (218, (slice k t.1 a v)), (219, 0), (278, (field k 1968 4)), (895, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (898, l), (899, l), (900, (((p + l / 32 * 2097152) % 4294967296))), (905, (adr (rk k t.1) (4 * l))), (910, 4398046774912), (911, (v % 4)), (913, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (915, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (917, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (918, (v / 4 % 2)), (920, (v / 2 % 2)), (931, (ind (more (a v) = true))), (932, dn), (933, dc), (934, sl), (1013, ((v % 2) + 1)), (1014, (ownRow k t.1 a v)), (1015, (firstCol k t.1 a v)), (1019, v1019), (1020, ((ownRow k t.1 a v) + l)), (1024, v1024), (1028, 65534), (1029, 2)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.scale (pc := 1213) h rfl rfl (dV rfl (add64_lt e1019) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1016 e1017 e1018 e1019 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1213 =>  ?_
  refine Go.alu (pc := 1214) (ns := [65534, 4]) (w := 4) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1215) (ns := [4, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1216) h rfl rfl rfl rfl ?_
  refine Go.scale (pc := 1217) h rfl rfl (dV rfl (add64_lt e1019) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1016 e1017 e1018 e1019 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1217 =>  ?_
  refine Go.alu (pc := 1218) (ns := [65534, 8]) (w := 8) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1219) (ns := [8, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1220) h rfl rfl rfl rfl ?_
  refine Go.scale (pc := 1221) h rfl rfl (dV rfl (add64_lt e1019) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1016 e1017 e1018 e1019 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1221 =>  ?_
  refine Go.alu (pc := 1222) (ns := [65534, 16]) (w := 16) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1223) (ns := [16, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1224) h rfl rfl rfl rfl ?_
  refine Go.scale (pc := 1225) h rfl rfl (dV rfl (add64_lt e1019) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1016 e1017 e1018 e1019 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1225 =>  ?_
  refine Go.alu (pc := 1226) (ns := [65534, 32]) (w := 32) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1227) (ns := [32, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1228) h rfl rfl rfl rfl ?_
  refine Go.scale (pc := 1229) h rfl rfl (dV rfl (add64_lt e1019) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1016 e1017 e1018 e1019 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1229 =>  ?_
  refine Go.alu (pc := 1230) (ns := [65534, 64]) (w := 64) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1231) (ns := [64, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1232) h rfl rfl rfl rfl ?_
  refine Go.scale (pc := 1233) h rfl rfl (dV rfl (add64_lt e1019) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1016 e1017 e1018 e1019 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1233 =>  ?_
  refine Go.alu (pc := 1234) (ns := [((ownRow k t.1 a v) + l), (M k)]) (w := (ind (¬Low ((ownRow k t.1 a v) + l) (M k)))) h rfl rfl rfl rfl rfl (geLow (by omega) (by omega)) ?_
  refine Go.past (pc := 1235) h rfl rfl rfl (ind_zero (not_not_intro hL)) ?_
  refine Go.scale (pc := 1236) h rfl rfl (dV rfl (add64_lt e1019) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1016 e1017 e1018 e1019 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1236 =>  ?_
  refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (218, (slice k t.1 a v)), (219, 0), (278, (field k 1968 4)), (895, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (898, l), (899, l), (900, (((p + l / 32 * 2097152) % 4294967296))), (905, (adr (rk k t.1) (4 * l))), (910, 4398046774912), (911, (v % 4)), (913, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (915, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (917, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (918, (v / 4 % 2)), (920, (v / 2 % 2)), (931, (ind (more (a v) = true))), (932, dn), (933, dc), (934, sl), (1013, ((v % 2) + 1)), (1014, (ownRow k t.1 a v)), (1015, (firstCol k t.1 a v)), (1019, v1019), (1020, ((ownRow k t.1 a v) + l)), (1024, v1024), (1025, e1236), (1029, 2), (1031, 4), (1033, 8), (1035, 16), (1037, 32), (1039, 64)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 1237) (ns := [((ownRow k t.1 a v) + l), (M k)]) (w := (ind (¬Low ((ownRow k t.1 a v) + l) (M k)))) h rfl rfl rfl rfl rfl (geLow (by omega) (by omega)) ?_
  refine Go.past (pc := 1238) h rfl rfl rfl (ind_zero (not_not_intro hL)) ?_
  refine Go.scale (pc := 1239) h rfl rfl (dV rfl (add64_lt e1019) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1016 e1017 e1018 e1019 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1239 =>  ?_
  refine Go.alu (pc := 1240) (ns := [2, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1241) h rfl rfl rfl rfl ?_
  refine Go.scale (pc := 1242) h rfl rfl (dV rfl (add64_lt e1019) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1016 e1017 e1018 e1019 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1242 =>  ?_
  refine Go.alu (pc := 1243) (ns := [4, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1244) h rfl rfl rfl rfl ?_
  refine Go.scale (pc := 1245) h rfl rfl (dV rfl (add64_lt e1019) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1016 e1017 e1018 e1019 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1245 =>  ?_
  refine Go.alu (pc := 1246) (ns := [8, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1247) h rfl rfl rfl rfl ?_
  refine Go.scale (pc := 1248) h rfl rfl (dV rfl (add64_lt e1019) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1016 e1017 e1018 e1019 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1248 =>  ?_
  refine Go.alu (pc := 1249) (ns := [16, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1250) h rfl rfl rfl rfl ?_
  refine Go.scale (pc := 1251) h rfl rfl (dV rfl (add64_lt e1019) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1016 e1017 e1018 e1019 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1251 =>  ?_
  refine Go.alu (pc := 1252) (ns := [32, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1253) h rfl rfl rfl rfl ?_
  refine Go.scale (pc := 1254) h rfl rfl (dV rfl (add64_lt e1019) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1016 e1017 e1018 e1019 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1254 =>  ?_
  refine Go.alu (pc := 1255) (ns := [64, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1256) h rfl rfl rfl rfl ?_
  refine Go.scale (pc := 1257) h rfl rfl (dV rfl (add64_lt e1019) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1016 e1017 e1018 e1019 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1257 =>  ?_
  refine Go.alu (pc := 1258) (ns := [((ownRow k t.1 a v) + l), (M k)]) (w := (ind (¬Low ((ownRow k t.1 a v) + l) (M k)))) h rfl rfl rfl rfl rfl (geLow (by omega) (by omega)) ?_
  refine Go.past (pc := 1259) h rfl rfl rfl (ind_zero (not_not_intro hL)) ?_
  refine Go.scale (pc := 1260) h rfl rfl (dV rfl (add64_lt e1019) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1016 e1017 e1018 e1019 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1260 =>  ?_
  refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (218, (slice k t.1 a v)), (219, 0), (278, (field k 1968 4)), (895, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (898, l), (899, l), (900, (((p + l / 32 * 2097152) % 4294967296))), (905, (adr (rk k t.1) (4 * l))), (910, 4398046774912), (911, (v % 4)), (913, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (915, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (917, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (918, (v / 4 % 2)), (920, (v / 2 % 2)), (931, (ind (more (a v) = true))), (932, dn), (933, dc), (934, sl), (1013, ((v % 2) + 1)), (1014, (ownRow k t.1 a v)), (1015, (firstCol k t.1 a v)), (1019, v1019), (1020, ((ownRow k t.1 a v) + l)), (1024, v1024), (1025, e1260), (1029, 2), (1031, 4), (1033, 8), (1035, 16), (1037, 32), (1039, 64)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 1261) (ns := [((ownRow k t.1 a v) + l), (M k)]) (w := (ind (¬Low ((ownRow k t.1 a v) + l) (M k)))) h rfl rfl rfl rfl rfl (geLow (by omega) (by omega)) ?_
  refine Go.past (pc := 1262) h rfl rfl rfl (ind_zero (not_not_intro hL)) ?_
  refine Go.scale (pc := 1263) h rfl rfl (dV rfl (add64_lt e1019) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1016 e1017 e1018 e1019 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1263 =>  ?_
  refine Go.alu (pc := 1264) (ns := [2, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1265) h rfl rfl rfl rfl ?_
  refine Go.scale (pc := 1266) h rfl rfl (dV rfl (add64_lt e1019) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1016 e1017 e1018 e1019 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1266 =>  ?_
  refine Go.alu (pc := 1267) (ns := [4, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1268) h rfl rfl rfl rfl ?_
  refine Go.scale (pc := 1269) h rfl rfl (dV rfl (add64_lt e1019) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1016 e1017 e1018 e1019 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1269 =>  ?_
  refine Go.alu (pc := 1270) (ns := [8, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1271) h rfl rfl rfl rfl ?_
  refine Go.scale (pc := 1272) h rfl rfl (dV rfl (add64_lt e1019) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1016 e1017 e1018 e1019 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1272 =>  ?_
  refine Go.alu (pc := 1273) (ns := [16, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1274) h rfl rfl rfl rfl ?_
  refine Go.scale (pc := 1275) h rfl rfl (dV rfl (add64_lt e1019) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1016 e1017 e1018 e1019 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1275 =>  ?_
  refine Go.alu (pc := 1276) (ns := [32, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1277) h rfl rfl rfl rfl ?_
  refine Go.scale (pc := 1278) h rfl rfl (dV rfl (add64_lt e1019) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1016 e1017 e1018 e1019 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1278 =>  ?_
  refine Go.alu (pc := 1279) (ns := [64, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1280) h rfl rfl rfl rfl ?_
  refine Go.scale (pc := 1281) h rfl rfl (dV rfl (add64_lt e1019) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1016 e1017 e1018 e1019 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1281 =>  ?_
  refine Go.alu (pc := 1282) (ns := [((ownRow k t.1 a v) + l), (M k)]) (w := (ind (¬Low ((ownRow k t.1 a v) + l) (M k)))) h rfl rfl rfl rfl rfl (geLow (by omega) (by omega)) ?_
  refine Go.past (pc := 1283) h rfl rfl rfl (ind_zero (not_not_intro hL)) ?_
  refine Go.scale (pc := 1284) h rfl rfl (dV rfl (add64_lt e1019) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1016 e1017 e1018 e1019 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1284 =>  ?_
  refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (218, (slice k t.1 a v)), (219, 0), (278, (field k 1968 4)), (895, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (898, l), (899, l), (900, (((p + l / 32 * 2097152) % 4294967296))), (905, (adr (rk k t.1) (4 * l))), (910, 4398046774912), (911, (v % 4)), (913, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (915, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (917, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (918, (v / 4 % 2)), (920, (v / 2 % 2)), (931, (ind (more (a v) = true))), (932, dn), (933, dc), (934, sl), (1013, ((v % 2) + 1)), (1014, (ownRow k t.1 a v)), (1015, (firstCol k t.1 a v)), (1019, v1019), (1020, ((ownRow k t.1 a v) + l)), (1024, v1024), (1025, e1284), (1029, 2), (1031, 4), (1033, 8), (1035, 16), (1037, 32), (1039, 64)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 1285) (ns := [((ownRow k t.1 a v) + l), (M k)]) (w := (ind (¬Low ((ownRow k t.1 a v) + l) (M k)))) h rfl rfl rfl rfl rfl (geLow (by omega) (by omega)) ?_
  refine Go.past (pc := 1286) h rfl rfl rfl (ind_zero (not_not_intro hL)) ?_
  refine Go.scale (pc := 1287) h rfl rfl (dV rfl (add64_lt e1019) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1016 e1017 e1018 e1019 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1287 =>  ?_
  refine Go.alu (pc := 1288) (ns := [2, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1289) h rfl rfl rfl rfl ?_
  refine Go.scale (pc := 1290) h rfl rfl (dV rfl (add64_lt e1019) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1016 e1017 e1018 e1019 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1290 =>  ?_
  refine Go.alu (pc := 1291) (ns := [4, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1292) h rfl rfl rfl rfl ?_
  refine Go.scale (pc := 1293) h rfl rfl (dV rfl (add64_lt e1019) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1016 e1017 e1018 e1019 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1293 =>  ?_
  refine Go.alu (pc := 1294) (ns := [8, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1295) h rfl rfl rfl rfl ?_
  refine Go.scale (pc := 1296) h rfl rfl (dV rfl (add64_lt e1019) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1016 e1017 e1018 e1019 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1296 =>  ?_
  refine Go.alu (pc := 1297) (ns := [16, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1298) h rfl rfl rfl rfl ?_
  refine Go.scale (pc := 1299) h rfl rfl (dV rfl (add64_lt e1019) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1016 e1017 e1018 e1019 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1299 =>  ?_
  refine Go.alu (pc := 1300) (ns := [32, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1301) h rfl rfl rfl rfl ?_
  refine Go.scale (pc := 1302) h rfl rfl (dV rfl (add64_lt e1019) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1016 e1017 e1018 e1019 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1302 =>  ?_
  refine Go.alu (pc := 1303) (ns := [64, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1304) h rfl rfl rfl rfl ?_
  refine Go.scale (pc := 1305) h rfl rfl (dV rfl (add64_lt e1019) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1016 e1017 e1018 e1019 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1305 =>  ?_
  refine Go.alu (pc := 1306) (ns := [((ownRow k t.1 a v) + l), (M k)]) (w := (ind (¬Low ((ownRow k t.1 a v) + l) (M k)))) h rfl rfl rfl rfl rfl (geLow (by omega) (by omega)) ?_
  refine Go.past (pc := 1307) h rfl rfl rfl (ind_zero (not_not_intro hL)) ?_
  refine Go.row (pc := 1308) h rfl rfl rfl (by omega) (dV rfl (add64_lt e1019) rfl) (eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1016 e1017 e1018 e1019 (by omega) hl) hL) fun e1308 =>  ?_
  refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (218, (slice k t.1 a v)), (219, 0), (278, (field k 1968 4)), (895, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (898, l), (899, l), (900, (((p + l / 32 * 2097152) % 4294967296))), (905, (adr (rk k t.1) (4 * l))), (910, 4398046774912), (911, (v % 4)), (913, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (915, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (917, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (918, (v / 4 % 2)), (920, (v / 2 % 2)), (931, (ind (more (a v) = true))), (932, dn), (933, dc), (934, sl), (1013, ((v % 2) + 1)), (1014, (ownRow k t.1 a v)), (1015, (firstCol k t.1 a v)), (1024, v1024), (1025, e1308)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (218, (slice k t.1 a v)), (219, 0), (278, (field k 1968 4)), (895, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (898, l), (899, l), (900, (((p + l / 32 * 2097152) % 4294967296))), (905, (adr (rk k t.1) (4 * l))), (910, 4398046774912), (911, (v % 4)), (913, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (915, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (917, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (918, (v / 4 % 2)), (920, (v / 2 % 2)), (931, (ind (more (a v) = true))), (932, dn), (933, dc), (934, sl), (1013, ((v % 2) + 1)), (1014, (ownRow k t.1 a v)), (1015, (firstCol k t.1 a v)), (1024, v1024), (1025, e1308)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont { q with row := e1308 } e1308 _ rfl (fun _ => rfl) ⟨scaleAddr e1021 e1022 e1023 e1024 (by omega) hl, add64_lt e1024⟩

theorem sto_row_high (h : Setup k d) {v l p dn dc sl : Nat} (hl : l < 128) (h1 : field k 1288 1 = 1) (hL : ¬Low ((ownRow k t.1 a v) + l) (M k)) (hR : Real k a v → (firstCol k t.1 a v) < 2 ^ 31 ∧ (ownRow k t.1 a v) < 2 ^ 31)
    (cont : ∀ (q1 : St) (r u : Nat), q1.ptr = q.ptr → (isRow k t.1 a v l = true → r = q1.row) → (((firstCol k t.1 a v) < 2 ^ 31 → u = (Arr.weightScale.addr k + 4 * ((firstCol k t.1 a v) + l)) % 2 ^ 64) ∧ u < 2 ^ 64) → Go k d t a n 1309 m 2 q1 [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (218, (slice k t.1 a v)), (219, 0), (278, (field k 1968 4)), (895, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (898, l), (899, l), (900, (((p + l / 32 * 2097152) % 4294967296))), (905, (adr (rk k t.1) (4 * l))), (910, 4398046774912), (911, (v % 4)), (913, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (915, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (917, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (918, (v / 4 % 2)), (920, (v / 2 % 2)), (931, (ind (more (a v) = true))), (932, dn), (933, dc), (934, sl), (1013, ((v % 2) + 1)), (1014, (ownRow k t.1 a v)), (1015, (firstCol k t.1 a v)), (1024, u), (1025, r)] F) :
    Go k d t a (n + 88) 1187 m 2 q [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (217, (across2 k t.1 a v)), (218, (slice k t.1 a v)), (219, 0), (221, (down2 k t.1 a v)), (278, (field k 1968 4)), (895, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (898, l), (899, l), (900, (((p + l / 32 * 2097152) % 4294967296))), (905, (adr (rk k t.1) (4 * l))), (910, 4398046774912), (911, (v % 4)), (913, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (915, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (917, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (918, (v / 4 % 2)), (919, (v % 2)), (920, (v / 2 % 2)), (931, (ind (more (a v) = true))), (932, dn), (933, dc), (934, sl)] F := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hfr : (ownRow k t.1 a v) % 128 = 0 ∧ (ownRow k t.1 a v) < 4294967296 := own_row
  have hfc : (firstCol k t.1 a v) % 128 = 0 ∧ (firstCol k t.1 a v) < 4294967296 := first_col
  have hz := h.sizes
  refine Go.alu (pc := 1187) (ns := [(field k 1288 1), 0]) (w := 1) h rfl rfl rfl rfl rfl (by rw [h1]; rfl) ?_
  refine Go.alu (pc := 1188) (ns := [l]) (w := l) h rfl rfl rfl rfl rfl ((a_cvt ..).trans (by omega)) ?_
  refine Go.alu (pc := 1189) (ns := [(v % 2), 1]) (w := ((v % 2) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1190) (ns := [(down2 k t.1 a v), 7]) (w := (ownRow k t.1 a v)) h rfl rfl rfl rfl rfl ((a_shl (P := 128) (by decide)).trans rfl) ?_
  refine Go.alu (pc := 1191) (ns := [(across2 k t.1 a v), 7]) (w := (firstCol k t.1 a v)) h rfl rfl rfl rfl rfl ((a_shl (P := 128) (by decide)).trans rfl) ?_
  refine Go.any (pc := 1192) (ns := [(ownRow k t.1 a v)]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v1016 e1016 =>  ?_
  refine Go.any (pc := 1193) (ns := [v1016, l]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v1017 e1017 =>  ?_
  refine Go.any (pc := 1194) (ns := [v1017, 2]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v1018 e1018 =>  ?_
  refine Go.any (pc := 1195) (ns := [(Arr.tokenScale.addr k), v1018]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v1019 e1019 =>  ?_
  refine Go.alu (pc := 1196) (ns := [(ownRow k t.1 a v), l]) (w := ((ownRow k t.1 a v) + l)) h rfl rfl rfl rfl rfl (below (j := 7) (by omega) hl rfl (by omega)) ?_
  refine Go.any (pc := 1197) (ns := [(firstCol k t.1 a v)]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v1021 e1021 =>  ?_
  refine Go.any (pc := 1198) (ns := [v1021, l]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v1022 e1022 =>  ?_
  refine Go.any (pc := 1199) (ns := [v1022, 2]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v1023 e1023 =>  ?_
  refine Go.any (pc := 1200) (ns := [(Arr.weightScale.addr k), v1023]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v1024 e1024 =>  ?_
  refine Go.taken (pc := 1201) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1204) (ns := [((ownRow k t.1 a v) + l), (M k)]) (w := (ind (¬Low ((ownRow k t.1 a v) + l) (M k)))) h rfl rfl rfl rfl rfl (geLow (by omega) (by omega)) ?_
  refine Go.alu (pc := 1205) (ns := [((ownRow k t.1 a v) + l), (M k)]) (w := (ind (Low ((ownRow k t.1 a v) + l) (M k)))) h rfl rfl rfl rfl rfl (ltLow (by omega) (by omega)) ?_
  refine Go.alu (pc := 1206) (ns := [65534, 0, (ind (Low ((ownRow k t.1 a v) + l) (M k)))]) (w := 0) h rfl rfl rfl rfl rfl (selInd (ite_eq_right hL).symm) ?_
  refine Go.alu (pc := 1207) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1208) h rfl rfl rfl (ind_ne.2 hL) ?_
  refine Go.alu (pc := 1210) (ns := [0, 2]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1211) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1212) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1214) (ns := [0, 4]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (218, (slice k t.1 a v)), (219, 0), (278, (field k 1968 4)), (895, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (898, l), (899, l), (900, (((p + l / 32 * 2097152) % 4294967296))), (905, (adr (rk k t.1) (4 * l))), (910, 4398046774912), (911, (v % 4)), (913, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (915, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (917, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (918, (v / 4 % 2)), (920, (v / 2 % 2)), (931, (ind (more (a v) = true))), (932, dn), (933, dc), (934, sl), (1013, ((v % 2) + 1)), (1014, (ownRow k t.1 a v)), (1015, (firstCol k t.1 a v)), (1019, v1019), (1020, ((ownRow k t.1 a v) + l)), (1024, v1024), (1025, 0), (1028, 0), (1029, 0), (1031, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 1215) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1216) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1218) (ns := [0, 8]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1219) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1220) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1222) (ns := [0, 16]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1223) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1224) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1226) (ns := [0, 32]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1227) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1228) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1230) (ns := [0, 64]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1231) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1232) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1234) (ns := [((ownRow k t.1 a v) + l), (M k)]) (w := (ind (¬Low ((ownRow k t.1 a v) + l) (M k)))) h rfl rfl rfl rfl rfl (geLow (by omega) (by omega)) ?_
  refine Go.taken (pc := 1235) h rfl rfl rfl (ind_ne.2 hL) ?_
  refine Go.alu (pc := 1237) (ns := [((ownRow k t.1 a v) + l), (M k)]) (w := (ind (¬Low ((ownRow k t.1 a v) + l) (M k)))) h rfl rfl rfl rfl rfl (geLow (by omega) (by omega)) ?_
  refine Go.taken (pc := 1238) h rfl rfl rfl (ind_ne.2 hL) ?_
  refine Go.alu (pc := 1240) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1241) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1243) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1244) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1246) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1247) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (218, (slice k t.1 a v)), (219, 0), (278, (field k 1968 4)), (895, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (898, l), (899, l), (900, (((p + l / 32 * 2097152) % 4294967296))), (905, (adr (rk k t.1) (4 * l))), (910, 4398046774912), (911, (v % 4)), (913, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (915, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (917, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (918, (v / 4 % 2)), (920, (v / 2 % 2)), (931, (ind (more (a v) = true))), (932, dn), (933, dc), (934, sl), (1013, ((v % 2) + 1)), (1014, (ownRow k t.1 a v)), (1015, (firstCol k t.1 a v)), (1019, v1019), (1020, ((ownRow k t.1 a v) + l)), (1024, v1024), (1025, 0), (1029, 0), (1031, 0), (1033, 0), (1035, 0), (1037, 0), (1039, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 1249) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1250) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1252) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1253) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1255) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1256) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1258) (ns := [((ownRow k t.1 a v) + l), (M k)]) (w := (ind (¬Low ((ownRow k t.1 a v) + l) (M k)))) h rfl rfl rfl rfl rfl (geLow (by omega) (by omega)) ?_
  refine Go.taken (pc := 1259) h rfl rfl rfl (ind_ne.2 hL) ?_
  refine Go.alu (pc := 1261) (ns := [((ownRow k t.1 a v) + l), (M k)]) (w := (ind (¬Low ((ownRow k t.1 a v) + l) (M k)))) h rfl rfl rfl rfl rfl (geLow (by omega) (by omega)) ?_
  refine Go.taken (pc := 1262) h rfl rfl rfl (ind_ne.2 hL) ?_
  refine Go.alu (pc := 1264) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1265) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1267) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1268) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1270) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1271) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1273) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1274) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1276) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1277) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1279) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1280) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1282) (ns := [((ownRow k t.1 a v) + l), (M k)]) (w := (ind (¬Low ((ownRow k t.1 a v) + l) (M k)))) h rfl rfl rfl rfl rfl (geLow (by omega) (by omega)) ?_
  refine Go.taken (pc := 1283) h rfl rfl rfl (ind_ne.2 hL) ?_
  refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (218, (slice k t.1 a v)), (219, 0), (278, (field k 1968 4)), (895, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (898, l), (899, l), (900, (((p + l / 32 * 2097152) % 4294967296))), (905, (adr (rk k t.1) (4 * l))), (910, 4398046774912), (911, (v % 4)), (913, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (915, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (917, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (918, (v / 4 % 2)), (920, (v / 2 % 2)), (931, (ind (more (a v) = true))), (932, dn), (933, dc), (934, sl), (1013, ((v % 2) + 1)), (1014, (ownRow k t.1 a v)), (1015, (firstCol k t.1 a v)), (1019, v1019), (1020, ((ownRow k t.1 a v) + l)), (1024, v1024), (1025, 0), (1029, 0), (1031, 0), (1033, 0), (1035, 0), (1037, 0), (1039, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 1285) (ns := [((ownRow k t.1 a v) + l), (M k)]) (w := (ind (¬Low ((ownRow k t.1 a v) + l) (M k)))) h rfl rfl rfl rfl rfl (geLow (by omega) (by omega)) ?_
  refine Go.taken (pc := 1286) h rfl rfl rfl (ind_ne.2 hL) ?_
  refine Go.alu (pc := 1288) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1289) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1291) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1292) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1294) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1295) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1297) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1298) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1300) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1301) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1303) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1304) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1306) (ns := [((ownRow k t.1 a v) + l), (M k)]) (w := (ind (¬Low ((ownRow k t.1 a v) + l) (M k)))) h rfl rfl rfl rfl rfl (geLow (by omega) (by omega)) ?_
  refine Go.taken (pc := 1307) h rfl rfl rfl (ind_ne.2 hL) ?_
  refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (218, (slice k t.1 a v)), (219, 0), (278, (field k 1968 4)), (895, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (898, l), (899, l), (900, (((p + l / 32 * 2097152) % 4294967296))), (905, (adr (rk k t.1) (4 * l))), (910, 4398046774912), (911, (v % 4)), (913, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (915, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (917, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (918, (v / 4 % 2)), (920, (v / 2 % 2)), (931, (ind (more (a v) = true))), (932, dn), (933, dc), (934, sl), (1013, ((v % 2) + 1)), (1014, (ownRow k t.1 a v)), (1015, (firstCol k t.1 a v)), (1024, v1024), (1025, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont q 0 _ rfl (fun h2 => absurd (of_decide_eq_true h2 h1) hL) ⟨scaleAddr e1021 e1022 e1023 e1024 (by omega) hl, add64_lt e1024⟩

theorem sto_col_one (h : Setup k d) {v l p dn dc sl r u : Nat} (hl : l < 128) (h1 : field k 1304 1 = 0) (hR : Real k a v → (firstCol k t.1 a v) < 2 ^ 31 ∧ (ownRow k t.1 a v) < 2 ^ 31) (hu : ((firstCol k t.1 a v) < 2 ^ 31 → u = (Arr.weightScale.addr k + 4 * ((firstCol k t.1 a v) + l)) % 2 ^ 64) ∧ u < 2 ^ 64)
    (cont : ∀ q1 : St, q1.ptr = q.ptr → q1.row = q.row → Go k d t a n 1369 m 2 q1 [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (218, (slice k t.1 a v)), (219, 0), (278, (field k 1968 4)), (895, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (898, l), (899, l), (900, (((p + l / 32 * 2097152) % 4294967296))), (905, (adr (rk k t.1) (4 * l))), (910, 4398046774912), (911, (v % 4)), (913, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (915, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (917, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (918, (v / 4 % 2)), (920, (v / 2 % 2)), (931, (ind (more (a v) = true))), (932, dn), (933, dc), (934, sl), (1013, ((v % 2) + 1)), (1014, (ownRow k t.1 a v)), (1015, (firstCol k t.1 a v)), (1025, r), (1067, (q1.col 31)), (1078, (((p + l / 32 * 2097152 + 128 * (v % 4)) % 4294967296))), (1079, (q1.col 30)), (1080, (q1.col 29)), (1081, (q1.col 28)), (1082, (q1.col 27)), (1083, (q1.col 26)), (1084, (q1.col 25)), (1085, (q1.col 24)), (1086, (q1.col 23)), (1087, (q1.col 22)), (1088, (q1.col 21)), (1089, (q1.col 20)), (1090, (q1.col 19)), (1091, (q1.col 18)), (1092, (q1.col 17)), (1093, (q1.col 16)), (1094, (q1.col 15)), (1095, (q1.col 14)), (1096, (q1.col 13)), (1097, (q1.col 12)), (1098, (q1.col 11)), (1099, (q1.col 10)), (1100, (q1.col 9)), (1101, (q1.col 8)), (1102, (q1.col 7)), (1103, (q1.col 6)), (1104, (q1.col 5)), (1105, (q1.col 4)), (1106, (q1.col 3)), (1107, (q1.col 2)), (1108, (q1.col 1)), (1109, (q1.col 0))] F) :
    Go k d t a (n + 39) 1309 m 2 q [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (218, (slice k t.1 a v)), (219, 0), (278, (field k 1968 4)), (895, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (898, l), (899, l), (900, (((p + l / 32 * 2097152) % 4294967296))), (905, (adr (rk k t.1) (4 * l))), (910, 4398046774912), (911, (v % 4)), (913, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (915, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (917, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (918, (v / 4 % 2)), (920, (v / 2 % 2)), (931, (ind (more (a v) = true))), (932, dn), (933, dc), (934, sl), (1013, ((v % 2) + 1)), (1014, (ownRow k t.1 a v)), (1015, (firstCol k t.1 a v)), (1024, u), (1025, r)] (⟨(v + 1), 0, 1311, m, .colOne 0, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hfr : (ownRow k t.1 a v) % 128 = 0 ∧ (ownRow k t.1 a v) < 4294967296 := own_row
  have hfc : (firstCol k t.1 a v) % 128 = 0 ∧ (firstCol k t.1 a v) < 4294967296 := first_col
  have hz := h.sizes
  refine Go.alu (pc := 1309) (ns := [(field k 1304 1), 0]) (w := 0) h rfl rfl rfl rfl rfl (by rw [h1]; rfl) ?_
  refine Go.past (pc := 1310) h rfl rfl rfl rfl ?_
  refine Go.colOne (pc := 1311) h rfl rfl rfl (by omega) (dV rfl h.scaleTop.2 rfl) (.inl (oneCol h1)) fun e1311 =>  ?_
  refine Go.jump (pc := 1312) h rfl rfl ?_
  refine Go.alu (pc := 1326) (ns := [(field k 1304 1), 0]) (w := 1) h rfl rfl rfl rfl rfl (by rw [h1]; rfl) ?_
  refine Go.alu (pc := 1327) (ns := [(v % 4), 7]) (w := (128 * (v % 4))) h rfl rfl rfl rfl rfl ((a_shl (P := 128) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1328) (ns := [(((p + l / 32 * 2097152) % 4294967296)), (128 * (v % 4))]) (w := (((p + l / 32 * 2097152 + 128 * (v % 4)) % 4294967296))) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1329) (ns := [e1311]) (w := e1311) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1330) (ns := [e1311]) (w := e1311) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1331) (ns := [e1311]) (w := e1311) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1332) (ns := [e1311]) (w := e1311) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1333) (ns := [e1311]) (w := e1311) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1334) (ns := [e1311]) (w := e1311) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1335) (ns := [e1311]) (w := e1311) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1336) (ns := [e1311]) (w := e1311) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1337) (ns := [e1311]) (w := e1311) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1338) (ns := [e1311]) (w := e1311) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1339) (ns := [e1311]) (w := e1311) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1340) (ns := [e1311]) (w := e1311) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1341) (ns := [e1311]) (w := e1311) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1342) (ns := [e1311]) (w := e1311) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1343) (ns := [e1311]) (w := e1311) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1344) (ns := [e1311]) (w := e1311) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1345) (ns := [e1311]) (w := e1311) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (218, (slice k t.1 a v)), (219, 0), (278, (field k 1968 4)), (895, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (898, l), (899, l), (900, (((p + l / 32 * 2097152) % 4294967296))), (905, (adr (rk k t.1) (4 * l))), (910, 4398046774912), (911, (v % 4)), (913, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (915, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (917, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (918, (v / 4 % 2)), (920, (v / 2 % 2)), (931, (ind (more (a v) = true))), (932, dn), (933, dc), (934, sl), (1013, ((v % 2) + 1)), (1014, (ownRow k t.1 a v)), (1015, (firstCol k t.1 a v)), (1025, r), (1067, e1311), (1076, 1), (1078, (((p + l / 32 * 2097152 + 128 * (v % 4)) % 4294967296))), (1079, e1311), (1080, e1311), (1081, e1311), (1082, e1311), (1083, e1311), (1084, e1311), (1085, e1311), (1086, e1311), (1087, e1311), (1088, e1311), (1089, e1311), (1090, e1311), (1091, e1311), (1092, e1311), (1093, e1311), (1094, e1311), (1095, e1311)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 1346) (ns := [e1311]) (w := e1311) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1347) (ns := [e1311]) (w := e1311) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1348) (ns := [e1311]) (w := e1311) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1349) (ns := [e1311]) (w := e1311) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1350) (ns := [e1311]) (w := e1311) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1351) (ns := [e1311]) (w := e1311) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1352) (ns := [e1311]) (w := e1311) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1353) (ns := [e1311]) (w := e1311) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1354) (ns := [e1311]) (w := e1311) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1355) (ns := [e1311]) (w := e1311) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1356) (ns := [e1311]) (w := e1311) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1357) (ns := [e1311]) (w := e1311) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1358) (ns := [e1311]) (w := e1311) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1359) (ns := [e1311]) (w := e1311) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1360) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (218, (slice k t.1 a v)), (219, 0), (278, (field k 1968 4)), (895, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (898, l), (899, l), (900, (((p + l / 32 * 2097152) % 4294967296))), (905, (adr (rk k t.1) (4 * l))), (910, 4398046774912), (911, (v % 4)), (913, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (915, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (917, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (918, (v / 4 % 2)), (920, (v / 2 % 2)), (931, (ind (more (a v) = true))), (932, dn), (933, dc), (934, sl), (1013, ((v % 2) + 1)), (1014, (ownRow k t.1 a v)), (1015, (firstCol k t.1 a v)), (1025, r), (1067, e1311), (1078, (((p + l / 32 * 2097152 + 128 * (v % 4)) % 4294967296))), (1079, e1311), (1080, e1311), (1081, e1311), (1082, e1311), (1083, e1311), (1084, e1311), (1085, e1311), (1086, e1311), (1087, e1311), (1088, e1311), (1089, e1311), (1090, e1311), (1091, e1311), (1092, e1311), (1093, e1311), (1094, e1311), (1095, e1311), (1096, e1311), (1097, e1311), (1098, e1311), (1099, e1311), (1100, e1311), (1101, e1311), (1102, e1311), (1103, e1311), (1104, e1311), (1105, e1311), (1106, e1311), (1107, e1311), (1108, e1311), (1109, e1311)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine cont _ ?_ ?_ <;> rfl

theorem sto_col_in (h : Setup k d) {v l p dn dc sl r u : Nat} (hl : l < 128) (h1 : field k 1304 1 = 1) (hL : (Low (ownRow k t.1 a v) (M k) ∧ Low2 l ((N k + (2 ^ 32 - (firstCol k t.1 a v))) % 2 ^ 32))) (hR : Real k a v → (firstCol k t.1 a v) < 2 ^ 31 ∧ (ownRow k t.1 a v) < 2 ^ 31) (hu : ((firstCol k t.1 a v) < 2 ^ 31 → u = (Arr.weightScale.addr k + 4 * ((firstCol k t.1 a v) + l)) % 2 ^ 64) ∧ u < 2 ^ 64)
    (cont : ∀ q1 : St, q1.ptr = q.ptr → q1.row = q.row → Go k d t a n 1369 (m + 1) 2 q1 [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (218, (slice k t.1 a v)), (219, 0), (278, (field k 1968 4)), (895, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (898, l), (899, l), (900, (((p + l / 32 * 2097152) % 4294967296))), (905, (adr (rk k t.1) (4 * l))), (910, 4398046774912), (911, (v % 4)), (913, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (915, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (917, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (918, (v / 4 % 2)), (920, (v / 2 % 2)), (931, (ind (more (a v) = true))), (932, dn), (933, dc), (934, sl), (1013, ((v % 2) + 1)), (1014, (ownRow k t.1 a v)), (1015, (firstCol k t.1 a v)), (1025, r), (1067, (q1.col 31)), (1078, (((p + l / 32 * 2097152 + 128 * (v % 4)) % 4294967296))), (1079, (q1.col 30)), (1080, (q1.col 29)), (1081, (q1.col 28)), (1082, (q1.col 27)), (1083, (q1.col 26)), (1084, (q1.col 25)), (1085, (q1.col 24)), (1086, (q1.col 23)), (1087, (q1.col 22)), (1088, (q1.col 21)), (1089, (q1.col 20)), (1090, (q1.col 19)), (1091, (q1.col 18)), (1092, (q1.col 17)), (1093, (q1.col 16)), (1094, (q1.col 15)), (1095, (q1.col 14)), (1096, (q1.col 13)), (1097, (q1.col 12)), (1098, (q1.col 11)), (1099, (q1.col 10)), (1100, (q1.col 9)), (1101, (q1.col 8)), (1102, (q1.col 7)), (1103, (q1.col 6)), (1104, (q1.col 5)), (1105, (q1.col 4)), (1106, (q1.col 3)), (1107, (q1.col 2)), (1108, (q1.col 1)), (1109, (q1.col 0))] F) :
    Go k d t a (n + 59) 1309 m 2 q [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (218, (slice k t.1 a v)), (219, 0), (278, (field k 1968 4)), (895, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (898, l), (899, l), (900, (((p + l / 32 * 2097152) % 4294967296))), (905, (adr (rk k t.1) (4 * l))), (910, 4398046774912), (911, (v % 4)), (913, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (915, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (917, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (918, (v / 4 % 2)), (920, (v / 2 % 2)), (931, (ind (more (a v) = true))), (932, dn), (933, dc), (934, sl), (1013, ((v % 2) + 1)), (1014, (ownRow k t.1 a v)), (1015, (firstCol k t.1 a v)), (1024, u), (1025, r)] (⟨(v + 1), 0, 1320, m, .colOne ((firstCol k t.1 a v) + l), false⟩ :: ⟨(v + 1), 0, 1321, m, .stage l true, false⟩ :: ⟨(v + 1), 0, 1324, m, .barSync 1 128, false⟩ :: ⟨(v + 1), 0, 1361, (m + 1), .cols 0, false⟩ :: ⟨(v + 1), 0, 1362, (m + 1), .cols 1, false⟩ :: ⟨(v + 1), 0, 1363, (m + 1), .cols 2, false⟩ :: ⟨(v + 1), 0, 1364, (m + 1), .cols 3, false⟩ :: ⟨(v + 1), 0, 1365, (m + 1), .cols 4, false⟩ :: ⟨(v + 1), 0, 1366, (m + 1), .cols 5, false⟩ :: ⟨(v + 1), 0, 1367, (m + 1), .cols 6, false⟩ :: ⟨(v + 1), 0, 1368, (m + 1), .cols 7, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hfr : (ownRow k t.1 a v) % 128 = 0 ∧ (ownRow k t.1 a v) < 4294967296 := own_row
  have hfc : (firstCol k t.1 a v) % 128 = 0 ∧ (firstCol k t.1 a v) < 4294967296 := first_col
  have hz := h.sizes
  refine Go.alu (pc := 1309) (ns := [(field k 1304 1), 0]) (w := 1) h rfl rfl rfl rfl rfl (by rw [h1]; rfl) ?_
  refine Go.taken (pc := 1310) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1313) (ns := [l]) (w := l) h rfl rfl rfl rfl rfl ((a_cvt ..).trans (by omega)) ?_
  refine Go.alu (pc := 1314) (ns := [(M k), (ownRow k t.1 a v)]) (w := (ind (¬Low (ownRow k t.1 a v) (M k)))) h rfl rfl rfl rfl rfl (leLow (by omega) (by omega)) ?_
  refine Go.alu (pc := 1315) (ns := [(N k), (firstCol k t.1 a v)]) (w := ((N k + (2 ^ 32 - (firstCol k t.1 a v))) % 2 ^ 32)) h rfl rfl rfl rfl rfl ((a_sub ..).trans (subWrap (by omega) (by omega))) ?_
  refine Go.alu (pc := 1316) (ns := [l, ((N k + (2 ^ 32 - (firstCol k t.1 a v))) % 2 ^ 32)]) (w := (ind (¬Low2 l ((N k + (2 ^ 32 - (firstCol k t.1 a v))) % 2 ^ 32)))) h rfl rfl rfl rfl rfl (geLow2 hl (by omega)) ?_
  refine Go.alu (pc := 1317) (ns := [(ind (¬Low (ownRow k t.1 a v) (M k))), (ind (¬Low2 l ((N k + (2 ^ 32 - (firstCol k t.1 a v))) % 2 ^ 32)))]) (w := (ind (¬(Low (ownRow k t.1 a v) (M k) ∧ Low2 l ((N k + (2 ^ 32 - (firstCol k t.1 a v))) % 2 ^ 32))))) h rfl rfl rfl rfl rfl orNot ?_
  refine Go.alu (pc := 1318) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1319) h rfl rfl rfl (ind_zero (not_not_intro hL)) ?_
  refine Go.colOne (pc := 1320) h rfl rfl rfl (by omega) (dV rfl hu.2 rfl) (eachCol h h1 (fun hr => (hR hr).1) hu.1 hL.2) fun e1320 =>  ?_
  refine Go.stage (pc := 1321) (c := l) (e := e1320) h rfl rfl rfl (by omega) (dAt (c := 33280) rfl (by omega) (by omega) (by unfold scaleAt; omega)) rfl (fun _ => rfl) hl ?_
  refine Go.alu (pc := 1322) (ns := [1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1323) (ns := [128]) (w := 128) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.barSync (pc := 1324) (id := 1) (c := 128) h rfl rfl rfl (by omega) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1325) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1326) (ns := [(field k 1304 1), 0]) (w := 0) h rfl rfl rfl rfl rfl (by rw [h1]; rfl) ?_
  refine Go.alu (pc := 1327) (ns := [(v % 4), 7]) (w := (128 * (v % 4))) h rfl rfl rfl rfl rfl ((a_shl (P := 128) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1328) (ns := [(((p + l / 32 * 2097152) % 4294967296)), (128 * (v % 4))]) (w := (((p + l / 32 * 2097152 + 128 * (v % 4)) % 4294967296))) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1329) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1330) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1331) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1332) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1333) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1334) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (218, (slice k t.1 a v)), (219, 0), (278, (field k 1968 4)), (895, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (898, l), (899, l), (900, (((p + l / 32 * 2097152) % 4294967296))), (905, (adr (rk k t.1) (4 * l))), (910, 4398046774912), (911, (v % 4)), (913, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (915, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (917, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (918, (v / 4 % 2)), (920, (v / 2 % 2)), (931, (ind (more (a v) = true))), (932, dn), (933, dc), (934, sl), (1013, ((v % 2) + 1)), (1014, (ownRow k t.1 a v)), (1015, (firstCol k t.1 a v)), (1025, r), (1067, 0), (1076, 0), (1078, (((p + l / 32 * 2097152 + 128 * (v % 4)) % 4294967296))), (1079, 0), (1080, 0), (1081, 0), (1082, 0), (1083, 0), (1084, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 1335) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1336) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1337) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1338) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1339) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1340) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1341) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1342) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1343) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1344) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1345) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1346) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1347) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1348) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1349) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1350) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1351) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1352) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1353) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1354) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1355) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1356) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1357) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1358) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (218, (slice k t.1 a v)), (219, 0), (278, (field k 1968 4)), (895, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (898, l), (899, l), (900, (((p + l / 32 * 2097152) % 4294967296))), (905, (adr (rk k t.1) (4 * l))), (910, 4398046774912), (911, (v % 4)), (913, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (915, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (917, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (918, (v / 4 % 2)), (920, (v / 2 % 2)), (931, (ind (more (a v) = true))), (932, dn), (933, dc), (934, sl), (1013, ((v % 2) + 1)), (1014, (ownRow k t.1 a v)), (1015, (firstCol k t.1 a v)), (1025, r), (1067, 0), (1076, 0), (1078, (((p + l / 32 * 2097152 + 128 * (v % 4)) % 4294967296))), (1079, 0), (1080, 0), (1081, 0), (1082, 0), (1083, 0), (1084, 0), (1085, 0), (1086, 0), (1087, 0), (1088, 0), (1089, 0), (1090, 0), (1091, 0), (1092, 0), (1093, 0), (1094, 0), (1095, 0), (1096, 0), (1097, 0), (1098, 0), (1099, 0), (1100, 0), (1101, 0), (1102, 0), (1103, 0), (1104, 0), (1105, 0), (1106, 0), (1107, 0), (1108, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 1359) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1360) h rfl rfl rfl rfl ?_
  refine Go.cols4 (pc := 1361) (c := 0) (i' := 0) h rfl rfl rfl (by omega) (scaleOpd rfl) (by decide) rfl fun c13610 c13611 c13612 c13613 =>  ?_
  refine Go.cols4 (pc := 1362) (c := 1) (i' := 1) h rfl rfl rfl (by omega) (scaleOpd rfl) (by decide) rfl fun c13620 c13621 c13622 c13623 =>  ?_
  refine Go.cols4 (pc := 1363) (c := 2) (i' := 2) h rfl rfl rfl (by omega) (scaleOpd rfl) (by decide) rfl fun c13630 c13631 c13632 c13633 =>  ?_
  refine Go.cols4 (pc := 1364) (c := 3) (i' := 3) h rfl rfl rfl (by omega) (scaleOpd rfl) (by decide) rfl fun c13640 c13641 c13642 c13643 =>  ?_
  refine Go.cols4 (pc := 1365) (c := 4) (i' := 4) h rfl rfl rfl (by omega) (scaleOpd rfl) (by decide) rfl fun c13650 c13651 c13652 c13653 =>  ?_
  refine Go.cols4 (pc := 1366) (c := 5) (i' := 5) h rfl rfl rfl (by omega) (scaleOpd rfl) (by decide) rfl fun c13660 c13661 c13662 c13663 =>  ?_
  refine Go.cols4 (pc := 1367) (c := 6) (i' := 6) h rfl rfl rfl (by omega) (scaleOpd rfl) (by decide) rfl fun c13670 c13671 c13672 c13673 =>  ?_
  refine Go.cols4 (pc := 1368) (c := 7) (i' := 7) h rfl rfl rfl (by omega) (scaleOpd rfl) (by decide) rfl fun c13680 c13681 c13682 c13683 =>  ?_
  refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (218, (slice k t.1 a v)), (219, 0), (278, (field k 1968 4)), (895, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (898, l), (899, l), (900, (((p + l / 32 * 2097152) % 4294967296))), (905, (adr (rk k t.1) (4 * l))), (910, 4398046774912), (911, (v % 4)), (913, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (915, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (917, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (918, (v / 4 % 2)), (920, (v / 2 % 2)), (931, (ind (more (a v) = true))), (932, dn), (933, dc), (934, sl), (1013, ((v % 2) + 1)), (1014, (ownRow k t.1 a v)), (1015, (firstCol k t.1 a v)), (1025, r), (1067, c13683), (1078, (((p + l / 32 * 2097152 + 128 * (v % 4)) % 4294967296))), (1079, c13682), (1080, c13681), (1081, c13680), (1082, c13673), (1083, c13672), (1084, c13671), (1085, c13670), (1086, c13663), (1087, c13662), (1088, c13661), (1089, c13660), (1090, c13653), (1091, c13652), (1092, c13651), (1093, c13650), (1094, c13643), (1095, c13642), (1096, c13641), (1097, c13640), (1098, c13633), (1099, c13632), (1100, c13631), (1101, c13630), (1102, c13623), (1103, c13622), (1104, c13621), (1105, c13620), (1106, c13613), (1107, c13612), (1108, c13611), (1109, c13610)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine cont _ ?_ ?_ <;> rfl

theorem sto_col_out (h : Setup k d) {v l p dn dc sl r u : Nat} (hl : l < 128) (h1 : field k 1304 1 = 1) (hL : ¬(Low (ownRow k t.1 a v) (M k) ∧ Low2 l ((N k + (2 ^ 32 - (firstCol k t.1 a v))) % 2 ^ 32))) (hR : Real k a v → (firstCol k t.1 a v) < 2 ^ 31 ∧ (ownRow k t.1 a v) < 2 ^ 31) (hu : ((firstCol k t.1 a v) < 2 ^ 31 → u = (Arr.weightScale.addr k + 4 * ((firstCol k t.1 a v) + l)) % 2 ^ 64) ∧ u < 2 ^ 64)
    (cont : ∀ q1 : St, q1.ptr = q.ptr → q1.row = q.row → Go k d t a n 1369 (m + 1) 2 q1 [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (218, (slice k t.1 a v)), (219, 0), (278, (field k 1968 4)), (895, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (898, l), (899, l), (900, (((p + l / 32 * 2097152) % 4294967296))), (905, (adr (rk k t.1) (4 * l))), (910, 4398046774912), (911, (v % 4)), (913, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (915, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (917, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (918, (v / 4 % 2)), (920, (v / 2 % 2)), (931, (ind (more (a v) = true))), (932, dn), (933, dc), (934, sl), (1013, ((v % 2) + 1)), (1014, (ownRow k t.1 a v)), (1015, (firstCol k t.1 a v)), (1025, r), (1067, (q1.col 31)), (1078, (((p + l / 32 * 2097152 + 128 * (v % 4)) % 4294967296))), (1079, (q1.col 30)), (1080, (q1.col 29)), (1081, (q1.col 28)), (1082, (q1.col 27)), (1083, (q1.col 26)), (1084, (q1.col 25)), (1085, (q1.col 24)), (1086, (q1.col 23)), (1087, (q1.col 22)), (1088, (q1.col 21)), (1089, (q1.col 20)), (1090, (q1.col 19)), (1091, (q1.col 18)), (1092, (q1.col 17)), (1093, (q1.col 16)), (1094, (q1.col 15)), (1095, (q1.col 14)), (1096, (q1.col 13)), (1097, (q1.col 12)), (1098, (q1.col 11)), (1099, (q1.col 10)), (1100, (q1.col 9)), (1101, (q1.col 8)), (1102, (q1.col 7)), (1103, (q1.col 6)), (1104, (q1.col 5)), (1105, (q1.col 4)), (1106, (q1.col 3)), (1107, (q1.col 2)), (1108, (q1.col 1)), (1109, (q1.col 0))] F) :
    Go k d t a (n + 58) 1309 m 2 q [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (218, (slice k t.1 a v)), (219, 0), (278, (field k 1968 4)), (895, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (898, l), (899, l), (900, (((p + l / 32 * 2097152) % 4294967296))), (905, (adr (rk k t.1) (4 * l))), (910, 4398046774912), (911, (v % 4)), (913, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (915, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (917, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (918, (v / 4 % 2)), (920, (v / 2 % 2)), (931, (ind (more (a v) = true))), (932, dn), (933, dc), (934, sl), (1013, ((v % 2) + 1)), (1014, (ownRow k t.1 a v)), (1015, (firstCol k t.1 a v)), (1024, u), (1025, r)] (⟨(v + 1), 0, 1321, m, .stage l false, false⟩ :: ⟨(v + 1), 0, 1324, m, .barSync 1 128, false⟩ :: ⟨(v + 1), 0, 1361, (m + 1), .cols 0, false⟩ :: ⟨(v + 1), 0, 1362, (m + 1), .cols 1, false⟩ :: ⟨(v + 1), 0, 1363, (m + 1), .cols 2, false⟩ :: ⟨(v + 1), 0, 1364, (m + 1), .cols 3, false⟩ :: ⟨(v + 1), 0, 1365, (m + 1), .cols 4, false⟩ :: ⟨(v + 1), 0, 1366, (m + 1), .cols 5, false⟩ :: ⟨(v + 1), 0, 1367, (m + 1), .cols 6, false⟩ :: ⟨(v + 1), 0, 1368, (m + 1), .cols 7, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hfr : (ownRow k t.1 a v) % 128 = 0 ∧ (ownRow k t.1 a v) < 4294967296 := own_row
  have hfc : (firstCol k t.1 a v) % 128 = 0 ∧ (firstCol k t.1 a v) < 4294967296 := first_col
  have hz := h.sizes
  refine Go.alu (pc := 1309) (ns := [(field k 1304 1), 0]) (w := 1) h rfl rfl rfl rfl rfl (by rw [h1]; rfl) ?_
  refine Go.taken (pc := 1310) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1313) (ns := [l]) (w := l) h rfl rfl rfl rfl rfl ((a_cvt ..).trans (by omega)) ?_
  refine Go.alu (pc := 1314) (ns := [(M k), (ownRow k t.1 a v)]) (w := (ind (¬Low (ownRow k t.1 a v) (M k)))) h rfl rfl rfl rfl rfl (leLow (by omega) (by omega)) ?_
  refine Go.alu (pc := 1315) (ns := [(N k), (firstCol k t.1 a v)]) (w := ((N k + (2 ^ 32 - (firstCol k t.1 a v))) % 2 ^ 32)) h rfl rfl rfl rfl rfl ((a_sub ..).trans (subWrap (by omega) (by omega))) ?_
  refine Go.alu (pc := 1316) (ns := [l, ((N k + (2 ^ 32 - (firstCol k t.1 a v))) % 2 ^ 32)]) (w := (ind (¬Low2 l ((N k + (2 ^ 32 - (firstCol k t.1 a v))) % 2 ^ 32)))) h rfl rfl rfl rfl rfl (geLow2 hl (by omega)) ?_
  refine Go.alu (pc := 1317) (ns := [(ind (¬Low (ownRow k t.1 a v) (M k))), (ind (¬Low2 l ((N k + (2 ^ 32 - (firstCol k t.1 a v))) % 2 ^ 32)))]) (w := (ind (¬(Low (ownRow k t.1 a v) (M k) ∧ Low2 l ((N k + (2 ^ 32 - (firstCol k t.1 a v))) % 2 ^ 32))))) h rfl rfl rfl rfl rfl orNot ?_
  refine Go.alu (pc := 1318) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1319) h rfl rfl rfl (ind_ne.2 hL) ?_
  refine Go.stage (pc := 1321) (c := l) (e := 0) h rfl rfl rfl (by omega) (dAt (c := 33280) rfl (by omega) (by omega) (by unfold scaleAt; omega)) rfl nofun hl ?_
  refine Go.alu (pc := 1322) (ns := [1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1323) (ns := [128]) (w := 128) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.barSync (pc := 1324) (id := 1) (c := 128) h rfl rfl rfl (by omega) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1325) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1326) (ns := [(field k 1304 1), 0]) (w := 0) h rfl rfl rfl rfl rfl (by rw [h1]; rfl) ?_
  refine Go.alu (pc := 1327) (ns := [(v % 4), 7]) (w := (128 * (v % 4))) h rfl rfl rfl rfl rfl ((a_shl (P := 128) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1328) (ns := [(((p + l / 32 * 2097152) % 4294967296)), (128 * (v % 4))]) (w := (((p + l / 32 * 2097152 + 128 * (v % 4)) % 4294967296))) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1329) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1330) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1331) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1332) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1333) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1334) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1335) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (218, (slice k t.1 a v)), (219, 0), (278, (field k 1968 4)), (895, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (898, l), (899, l), (900, (((p + l / 32 * 2097152) % 4294967296))), (905, (adr (rk k t.1) (4 * l))), (910, 4398046774912), (911, (v % 4)), (913, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (915, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (917, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (918, (v / 4 % 2)), (920, (v / 2 % 2)), (931, (ind (more (a v) = true))), (932, dn), (933, dc), (934, sl), (1013, ((v % 2) + 1)), (1014, (ownRow k t.1 a v)), (1015, (firstCol k t.1 a v)), (1025, r), (1067, 0), (1076, 0), (1078, (((p + l / 32 * 2097152 + 128 * (v % 4)) % 4294967296))), (1079, 0), (1080, 0), (1081, 0), (1082, 0), (1083, 0), (1084, 0), (1085, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 1336) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1337) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1338) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1339) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1340) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1341) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1342) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1343) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1344) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1345) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1346) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1347) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1348) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1349) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1350) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1351) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1352) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1353) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1354) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1355) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1356) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1357) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1358) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1359) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (218, (slice k t.1 a v)), (219, 0), (278, (field k 1968 4)), (895, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (898, l), (899, l), (900, (((p + l / 32 * 2097152) % 4294967296))), (905, (adr (rk k t.1) (4 * l))), (910, 4398046774912), (911, (v % 4)), (913, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (915, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (917, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (918, (v / 4 % 2)), (920, (v / 2 % 2)), (931, (ind (more (a v) = true))), (932, dn), (933, dc), (934, sl), (1013, ((v % 2) + 1)), (1014, (ownRow k t.1 a v)), (1015, (firstCol k t.1 a v)), (1025, r), (1067, 0), (1076, 0), (1078, (((p + l / 32 * 2097152 + 128 * (v % 4)) % 4294967296))), (1079, 0), (1080, 0), (1081, 0), (1082, 0), (1083, 0), (1084, 0), (1085, 0), (1086, 0), (1087, 0), (1088, 0), (1089, 0), (1090, 0), (1091, 0), (1092, 0), (1093, 0), (1094, 0), (1095, 0), (1096, 0), (1097, 0), (1098, 0), (1099, 0), (1100, 0), (1101, 0), (1102, 0), (1103, 0), (1104, 0), (1105, 0), (1106, 0), (1107, 0), (1108, 0), (1109, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.past (pc := 1360) h rfl rfl rfl rfl ?_
  refine Go.cols4 (pc := 1361) (c := 0) (i' := 0) h rfl rfl rfl (by omega) (scaleOpd rfl) (by decide) rfl fun c13610 c13611 c13612 c13613 =>  ?_
  refine Go.cols4 (pc := 1362) (c := 1) (i' := 1) h rfl rfl rfl (by omega) (scaleOpd rfl) (by decide) rfl fun c13620 c13621 c13622 c13623 =>  ?_
  refine Go.cols4 (pc := 1363) (c := 2) (i' := 2) h rfl rfl rfl (by omega) (scaleOpd rfl) (by decide) rfl fun c13630 c13631 c13632 c13633 =>  ?_
  refine Go.cols4 (pc := 1364) (c := 3) (i' := 3) h rfl rfl rfl (by omega) (scaleOpd rfl) (by decide) rfl fun c13640 c13641 c13642 c13643 =>  ?_
  refine Go.cols4 (pc := 1365) (c := 4) (i' := 4) h rfl rfl rfl (by omega) (scaleOpd rfl) (by decide) rfl fun c13650 c13651 c13652 c13653 =>  ?_
  refine Go.cols4 (pc := 1366) (c := 5) (i' := 5) h rfl rfl rfl (by omega) (scaleOpd rfl) (by decide) rfl fun c13660 c13661 c13662 c13663 =>  ?_
  refine Go.cols4 (pc := 1367) (c := 6) (i' := 6) h rfl rfl rfl (by omega) (scaleOpd rfl) (by decide) rfl fun c13670 c13671 c13672 c13673 =>  ?_
  refine Go.cols4 (pc := 1368) (c := 7) (i' := 7) h rfl rfl rfl (by omega) (scaleOpd rfl) (by decide) rfl fun c13680 c13681 c13682 c13683 =>  ?_
  refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (218, (slice k t.1 a v)), (219, 0), (278, (field k 1968 4)), (895, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (898, l), (899, l), (900, (((p + l / 32 * 2097152) % 4294967296))), (905, (adr (rk k t.1) (4 * l))), (910, 4398046774912), (911, (v % 4)), (913, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (915, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (917, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (918, (v / 4 % 2)), (920, (v / 2 % 2)), (931, (ind (more (a v) = true))), (932, dn), (933, dc), (934, sl), (1013, ((v % 2) + 1)), (1014, (ownRow k t.1 a v)), (1015, (firstCol k t.1 a v)), (1025, r), (1067, c13683), (1078, (((p + l / 32 * 2097152 + 128 * (v % 4)) % 4294967296))), (1079, c13682), (1080, c13681), (1081, c13680), (1082, c13673), (1083, c13672), (1084, c13671), (1085, c13670), (1086, c13663), (1087, c13662), (1088, c13661), (1089, c13660), (1090, c13653), (1091, c13652), (1092, c13651), (1093, c13650), (1094, c13643), (1095, c13642), (1096, c13641), (1097, c13640), (1098, c13633), (1099, c13632), (1100, c13631), (1101, c13630), (1102, c13623), (1103, c13622), (1104, c13621), (1105, c13620), (1106, c13613), (1107, c13612), (1108, c13611), (1109, c13610)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine cont _ ?_ ?_ <;> rfl

end
end Lachesis.GemmListener
