import Kernels.Gemm.StoringBase

/-! # The storing warps: the answer read, the scales loaded

Written by `scripts/storing.py`. -/

namespace Lachesis.Gemm
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {a : Nat → Nat} {n m : Nat} {q : St} {F : List Entry}

theorem sto_read11 (h : Setup k d) {v l p : Nat} (hl : l < 128) (ht : turned k) (hy : more (a v) = true)
    (cont : Go k d t a n 1233 m 2 q [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (193, (down2 k t.1 a v)), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (240, (across2 k t.1 a v)), (241, (slice k t.1 a v)), (242, 0), (300, (field k 1968 4)), (934, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (937, l), (938, l), (939, (((p + l / 32 * 2097152) % 4294967296))), (944, (adr (rk k t.1) (4 * l))), (949, 4398046774912), (950, (v % 4)), (952, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (957, (v / 4 % 2)), (958, (v % 2)), (959, (v / 2 % 2)), (970, (ind (more (a v) = true))), (971, ((2 * ((bits (a v) 32 16) / 2) + (bits (a v) 0 32) % 2))), (972, ((2 * ((bits (a v) 0 32) / 2) + (bits (a v) 32 16) % 2))), (973, (bits (a v) 48 16))] F) :
    Go k d t a (n + 42) 1139 m 2 q [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (193, (down2 k t.1 a v)), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (240, (across2 k t.1 a v)), (241, (slice k t.1 a v)), (242, 0), (300, (field k 1968 4)), (934, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (937, l), (938, l), (939, (((p + l / 32 * 2097152) % 4294967296))), (944, (adr (rk k t.1) (4 * l))), (949, 4398046774912), (950, (v % 4)), (952, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (957, (v / 4 % 2)), (958, (v % 2)), (959, (v / 2 % 2))] (⟨(v + 1), 0, 1144, m, .wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta, false⟩ :: ⟨(v + 1), 0, 1147, m, .answer (v % 2) v, false⟩ :: ⟨(v + 1), 0, 1156, m, .fence (.proxy (.sp .shared)), false⟩ :: ⟨(v + 1), 0, 1157, m, .fence (.restricted (.sharedCta true)), false⟩ :: ⟨(v + 1), 0, 1161, m, .arrive 0 (backAt (v % 2)) 0 .relaxed .cluster, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ho : field k 1968 4 = 1 := by rw [h.host.order]; simp [ht]
  have hh := h.half
  have hx1 : (bits (a v) 0 32) < 4294967296 := bits_lt; have hx2 : (bits (a v) 32 16) < 65536 := bits_lt
  refine Go.alu (pc := 1139) (ns := [(v % 2), 3]) (w := (8 * (v % 2))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1140) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 1141) (ns := [(adr (rk k t.1) 0), (8 * (v % 2))]) (w := (adr (rk k t.1) (8 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1142) (ns := [(adr (rk k t.1) (8 * (v % 2))), 208]) (w := (adr (rk k t.1) (8 * (v % 2) + 208))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1143) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 1144) (r := (rk k t.1)) (o := (8 * (v % 2) + 208)) (u := (v / 2 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 1145) (ns := [(adr (rk k t.1) (8 * (v % 2))), (8 * (v % 2))]) (w := (adr (rk k t.1) (16 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1146) (ns := [(adr (rk k t.1) (16 * (v % 2))), 352]) (w := (adr (rk k t.1) (16 * (v % 2) + 352))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.answer (pc := 1147) (s := (v % 2)) (c := v) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) (by unfold respAt; omega)) (by omega) ?_
  refine Go.yes (pc := 1148) h rfl rfl rfl ?_
  refine Go.alu (pc := 1149) (ns := [1, 0, (ind (more (a v) = true))]) (w := (ind (more (a v) = true))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.overNot (pc := 1150) h rfl rfl rfl (ind_ne.2 hy) ?_
  refine Go.overNot (pc := 1151) h rfl rfl rfl (ind_ne.2 hy) ?_
  refine Go.overNot (pc := 1152) h rfl rfl rfl (ind_ne.2 hy) ?_
  refine Go.field (pc := 1153) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
  refine Go.field (pc := 1154) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
  refine Go.field (pc := 1155) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
  refine Go.fence (pc := 1156) h rfl rfl rfl (by omega) nofun ?_
  refine Go.fence (pc := 1157) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 1158) (ns := [(adr (rk k t.1) (8 * (v % 2))), 224]) (w := (adr (rk k t.1) (8 * (v % 2) + 224))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1159) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 1160) (r := (rk k t.1)) (o := (8 * (v % 2) + 224)) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 1161) (r := 0) (o := (8 * (v % 2) + 224)) (tx := 0) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v977 =>  ?_
  refine Go.alu (pc := 1162) (ns := [0, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (193, (down2 k t.1 a v)), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (240, (across2 k t.1 a v)), (241, (slice k t.1 a v)), (242, 0), (300, (field k 1968 4)), (934, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (937, l), (938, l), (939, (((p + l / 32 * 2097152) % 4294967296))), (944, (adr (rk k t.1) (4 * l))), (949, 4398046774912), (950, (v % 4)), (952, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (957, (v / 4 % 2)), (958, (v % 2)), (959, (v / 2 % 2)), (970, (ind (more (a v) = true))), (971, (bits (a v) 0 32)), (972, (bits (a v) 32 16)), (973, (bits (a v) 48 16)), (978, 1)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.taken (pc := 1163) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1216) (ns := [(field k 1968 4), 1]) (w := 0) h rfl rfl rfl rfl rfl (by rw [ho]; rfl) ?_
  refine Go.past (pc := 1217) h rfl rfl rfl rfl ?_
  refine Go.known (pc := 1218) (o := 1952) (z := 0) h rfl rfl rfl rfl (by decide) (by decide) hh.2.2.2.2.2 ?_
  refine Go.known4 (pc := 1219) (o := 1936) (z0 := 2147483648) (z1 := 0) (z2 := 2) (z3 := 2147483648) h rfl rfl rfl rfl (by decide) (by decide) hh.2.1 hh.2.2.1 hh.2.2.2.1 hh.2.2.2.2.1 ?_
  refine Go.known (pc := 1220) (o := 1932) (z := 2) h rfl rfl rfl rfl (by decide) (by decide) hh.1 ?_
  refine Go.alu (pc := 1221) (ns := [2, 1]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1222) (ns := [(bits (a v) 0 32), 2147483648]) (w := ((bits (a v) 0 32) / 2)) h rfl rfl rfl rfl rfl (half (by omega)) ?_
  refine Go.alu (pc := 1223) (ns := [((bits (a v) 0 32) / 2), 0]) (w := ((bits (a v) 0 32) / 2)) h rfl rfl rfl rfl rfl ((a_shr_div (P := 1) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1224) (ns := [(bits (a v) 0 32), ((bits (a v) 0 32) / 2), 0]) (w := ((bits (a v) 0 32) / 2)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1225) (ns := [2, 1]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1226) (ns := [(bits (a v) 32 16), 2147483648]) (w := ((bits (a v) 32 16) / 2)) h rfl rfl rfl rfl rfl (half (by omega)) ?_
  refine Go.alu (pc := 1227) (ns := [((bits (a v) 32 16) / 2), 0]) (w := ((bits (a v) 32 16) / 2)) h rfl rfl rfl rfl rfl ((a_shr_div (P := 1) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1228) (ns := [(bits (a v) 32 16), ((bits (a v) 32 16) / 2), 0]) (w := ((bits (a v) 32 16) / 2)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1229) (ns := [((bits (a v) 32 16) / 2), ((bits (a v) 0 32) / 2)]) (w := (ofInt 32 (((bits (a v) 32 16) / 2 : Nat) - ((bits (a v) 0 32) / 2 : Nat) : Int))) h rfl rfl rfl rfl rfl (a_sub ..) ?_
  refine Go.alu (pc := 1230) (ns := [(ofInt 32 (((bits (a v) 32 16) / 2 : Nat) - ((bits (a v) 0 32) / 2 : Nat) : Int)), 2, (bits (a v) 0 32)]) (w := ((2 * ((bits (a v) 32 16) / 2) + (bits (a v) 0 32) % 2))) h rfl rfl rfl rfl rfl (turnd rfl (by omega)) ?_
  refine Go.alu (pc := 1231) (ns := [((bits (a v) 0 32) / 2), ((bits (a v) 32 16) / 2)]) (w := (ofInt 32 (((bits (a v) 0 32) / 2 : Nat) - ((bits (a v) 32 16) / 2 : Nat) : Int))) h rfl rfl rfl rfl rfl (a_sub ..) ?_
  refine Go.alu (pc := 1232) (ns := [(ofInt 32 (((bits (a v) 0 32) / 2 : Nat) - ((bits (a v) 32 16) / 2 : Nat) : Int)), 2, (bits (a v) 32 16)]) (w := ((2 * ((bits (a v) 0 32) / 2) + (bits (a v) 32 16) % 2))) h rfl rfl rfl rfl rfl (turnd rfl (by omega)) ?_
  refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (193, (down2 k t.1 a v)), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (240, (across2 k t.1 a v)), (241, (slice k t.1 a v)), (242, 0), (300, (field k 1968 4)), (934, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (937, l), (938, l), (939, (((p + l / 32 * 2097152) % 4294967296))), (944, (adr (rk k t.1) (4 * l))), (949, 4398046774912), (950, (v % 4)), (952, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (957, (v / 4 % 2)), (958, (v % 2)), (959, (v / 2 % 2)), (970, (ind (more (a v) = true))), (971, ((2 * ((bits (a v) 32 16) / 2) + (bits (a v) 0 32) % 2))), (972, ((2 * ((bits (a v) 0 32) / 2) + (bits (a v) 32 16) % 2))), (973, (bits (a v) 48 16))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem sto_read10 (h : Setup k d) {v l p : Nat} (hl : l < 128) (ht : turned k) (hy : ¬more (a v) = true)
    (cont : Go k d t a n 1233 m 2 q [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (193, (down2 k t.1 a v)), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (240, (across2 k t.1 a v)), (241, (slice k t.1 a v)), (242, 0), (300, (field k 1968 4)), (934, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (937, l), (938, l), (939, (((p + l / 32 * 2097152) % 4294967296))), (944, (adr (rk k t.1) (4 * l))), (949, 4398046774912), (950, (v % 4)), (952, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (957, (v / 4 % 2)), (958, (v % 2)), (959, (v / 2 % 2)), (970, (ind (more (a v) = true))), (971, 0), (972, 0), (973, 0)] F) :
    Go k d t a (n + 42) 1139 m 2 q [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (193, (down2 k t.1 a v)), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (240, (across2 k t.1 a v)), (241, (slice k t.1 a v)), (242, 0), (300, (field k 1968 4)), (934, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (937, l), (938, l), (939, (((p + l / 32 * 2097152) % 4294967296))), (944, (adr (rk k t.1) (4 * l))), (949, 4398046774912), (950, (v % 4)), (952, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (957, (v / 4 % 2)), (958, (v % 2)), (959, (v / 2 % 2))] (⟨(v + 1), 0, 1144, m, .wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta, false⟩ :: ⟨(v + 1), 0, 1147, m, .answer (v % 2) v, false⟩ :: ⟨(v + 1), 0, 1156, m, .fence (.proxy (.sp .shared)), false⟩ :: ⟨(v + 1), 0, 1157, m, .fence (.restricted (.sharedCta true)), false⟩ :: ⟨(v + 1), 0, 1161, m, .arrive 0 (backAt (v % 2)) 0 .relaxed .cluster, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ho : field k 1968 4 = 1 := by rw [h.host.order]; simp [ht]
  have hh := h.half
  have hx1 : (bits (a v) 0 32) < 4294967296 := bits_lt; have hx2 : (bits (a v) 32 16) < 65536 := bits_lt
  refine Go.alu (pc := 1139) (ns := [(v % 2), 3]) (w := (8 * (v % 2))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1140) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 1141) (ns := [(adr (rk k t.1) 0), (8 * (v % 2))]) (w := (adr (rk k t.1) (8 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1142) (ns := [(adr (rk k t.1) (8 * (v % 2))), 208]) (w := (adr (rk k t.1) (8 * (v % 2) + 208))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1143) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 1144) (r := (rk k t.1)) (o := (8 * (v % 2) + 208)) (u := (v / 2 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 1145) (ns := [(adr (rk k t.1) (8 * (v % 2))), (8 * (v % 2))]) (w := (adr (rk k t.1) (16 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1146) (ns := [(adr (rk k t.1) (16 * (v % 2))), 352]) (w := (adr (rk k t.1) (16 * (v % 2) + 352))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.answer (pc := 1147) (s := (v % 2)) (c := v) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) (by unfold respAt; omega)) (by omega) ?_
  refine Go.yes (pc := 1148) h rfl rfl rfl ?_
  refine Go.alu (pc := 1149) (ns := [1, 0, (ind (more (a v) = true))]) (w := (ind (more (a v) = true))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.movNot (pc := 1150) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.movNot (pc := 1151) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.movNot (pc := 1152) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.past (pc := 1153) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.past (pc := 1154) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.past (pc := 1155) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.fence (pc := 1156) h rfl rfl rfl (by omega) nofun ?_
  refine Go.fence (pc := 1157) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 1158) (ns := [(adr (rk k t.1) (8 * (v % 2))), 224]) (w := (adr (rk k t.1) (8 * (v % 2) + 224))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1159) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 1160) (r := (rk k t.1)) (o := (8 * (v % 2) + 224)) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 1161) (r := 0) (o := (8 * (v % 2) + 224)) (tx := 0) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v977 =>  ?_
  refine Go.alu (pc := 1162) (ns := [0, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (193, (down2 k t.1 a v)), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (240, (across2 k t.1 a v)), (241, (slice k t.1 a v)), (242, 0), (300, (field k 1968 4)), (934, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (937, l), (938, l), (939, (((p + l / 32 * 2097152) % 4294967296))), (944, (adr (rk k t.1) (4 * l))), (949, 4398046774912), (950, (v % 4)), (952, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (957, (v / 4 % 2)), (958, (v % 2)), (959, (v / 2 % 2)), (970, (ind (more (a v) = true))), (971, 0), (972, 0), (973, 0), (978, 1)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.taken (pc := 1163) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1216) (ns := [(field k 1968 4), 1]) (w := 0) h rfl rfl rfl rfl rfl (by rw [ho]; rfl) ?_
  refine Go.past (pc := 1217) h rfl rfl rfl rfl ?_
  refine Go.known (pc := 1218) (o := 1952) (z := 0) h rfl rfl rfl rfl (by decide) (by decide) hh.2.2.2.2.2 ?_
  refine Go.known4 (pc := 1219) (o := 1936) (z0 := 2147483648) (z1 := 0) (z2 := 2) (z3 := 2147483648) h rfl rfl rfl rfl (by decide) (by decide) hh.2.1 hh.2.2.1 hh.2.2.2.1 hh.2.2.2.2.1 ?_
  refine Go.known (pc := 1220) (o := 1932) (z := 2) h rfl rfl rfl rfl (by decide) (by decide) hh.1 ?_
  refine Go.alu (pc := 1221) (ns := [2, 1]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1222) (ns := [0, 2147483648]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1223) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1224) (ns := [0, 0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1225) (ns := [2, 1]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1226) (ns := [0, 2147483648]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1227) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1228) (ns := [0, 0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1229) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1230) (ns := [0, 2, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1231) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1232) (ns := [0, 2, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (193, (down2 k t.1 a v)), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (240, (across2 k t.1 a v)), (241, (slice k t.1 a v)), (242, 0), (300, (field k 1968 4)), (934, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (937, l), (938, l), (939, (((p + l / 32 * 2097152) % 4294967296))), (944, (adr (rk k t.1) (4 * l))), (949, 4398046774912), (950, (v % 4)), (952, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (957, (v / 4 % 2)), (958, (v % 2)), (959, (v / 2 % 2)), (970, (ind (more (a v) = true))), (971, 0), (972, 0), (973, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem sto_read01 (h : Setup k d) {v l p : Nat} (hl : l < 128) (ht : ¬turned k) (hy : more (a v) = true)
    (cont : Go k d t a n 1233 m 2 q [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (193, (down2 k t.1 a v)), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (240, (across2 k t.1 a v)), (241, (slice k t.1 a v)), (242, 0), (300, (field k 1968 4)), (934, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (937, l), (938, l), (939, (((p + l / 32 * 2097152) % 4294967296))), (944, (adr (rk k t.1) (4 * l))), (949, 4398046774912), (950, (v % 4)), (952, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (957, (v / 4 % 2)), (958, (v % 2)), (959, (v / 2 % 2)), (970, (ind (more (a v) = true))), (971, (bits (a v) 0 32)), (972, (bits (a v) 32 16)), (973, (bits (a v) 48 16))] F) :
    Go k d t a (n + 27) 1139 m 2 q [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (193, (down2 k t.1 a v)), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (240, (across2 k t.1 a v)), (241, (slice k t.1 a v)), (242, 0), (300, (field k 1968 4)), (934, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (937, l), (938, l), (939, (((p + l / 32 * 2097152) % 4294967296))), (944, (adr (rk k t.1) (4 * l))), (949, 4398046774912), (950, (v % 4)), (952, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (957, (v / 4 % 2)), (958, (v % 2)), (959, (v / 2 % 2))] (⟨(v + 1), 0, 1144, m, .wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta, false⟩ :: ⟨(v + 1), 0, 1147, m, .answer (v % 2) v, false⟩ :: ⟨(v + 1), 0, 1156, m, .fence (.proxy (.sp .shared)), false⟩ :: ⟨(v + 1), 0, 1157, m, .fence (.restricted (.sharedCta true)), false⟩ :: ⟨(v + 1), 0, 1161, m, .arrive 0 (backAt (v % 2)) 0 .relaxed .cluster, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ho : field k 1968 4 = 0 := by rw [h.host.order]; simp [ht]
  have hh := h.half
  have hx1 : (bits (a v) 0 32) < 4294967296 := bits_lt; have hx2 : (bits (a v) 32 16) < 65536 := bits_lt
  refine Go.alu (pc := 1139) (ns := [(v % 2), 3]) (w := (8 * (v % 2))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1140) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 1141) (ns := [(adr (rk k t.1) 0), (8 * (v % 2))]) (w := (adr (rk k t.1) (8 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1142) (ns := [(adr (rk k t.1) (8 * (v % 2))), 208]) (w := (adr (rk k t.1) (8 * (v % 2) + 208))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1143) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 1144) (r := (rk k t.1)) (o := (8 * (v % 2) + 208)) (u := (v / 2 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 1145) (ns := [(adr (rk k t.1) (8 * (v % 2))), (8 * (v % 2))]) (w := (adr (rk k t.1) (16 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1146) (ns := [(adr (rk k t.1) (16 * (v % 2))), 352]) (w := (adr (rk k t.1) (16 * (v % 2) + 352))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.answer (pc := 1147) (s := (v % 2)) (c := v) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) (by unfold respAt; omega)) (by omega) ?_
  refine Go.yes (pc := 1148) h rfl rfl rfl ?_
  refine Go.alu (pc := 1149) (ns := [1, 0, (ind (more (a v) = true))]) (w := (ind (more (a v) = true))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.overNot (pc := 1150) h rfl rfl rfl (ind_ne.2 hy) ?_
  refine Go.overNot (pc := 1151) h rfl rfl rfl (ind_ne.2 hy) ?_
  refine Go.overNot (pc := 1152) h rfl rfl rfl (ind_ne.2 hy) ?_
  refine Go.field (pc := 1153) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
  refine Go.field (pc := 1154) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
  refine Go.field (pc := 1155) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
  refine Go.fence (pc := 1156) h rfl rfl rfl (by omega) nofun ?_
  refine Go.fence (pc := 1157) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 1158) (ns := [(adr (rk k t.1) (8 * (v % 2))), 224]) (w := (adr (rk k t.1) (8 * (v % 2) + 224))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1159) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 1160) (r := (rk k t.1)) (o := (8 * (v % 2) + 224)) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 1161) (r := 0) (o := (8 * (v % 2) + 224)) (tx := 0) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v977 =>  ?_
  refine Go.alu (pc := 1162) (ns := [0, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (193, (down2 k t.1 a v)), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (240, (across2 k t.1 a v)), (241, (slice k t.1 a v)), (242, 0), (300, (field k 1968 4)), (934, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (937, l), (938, l), (939, (((p + l / 32 * 2097152) % 4294967296))), (944, (adr (rk k t.1) (4 * l))), (949, 4398046774912), (950, (v % 4)), (952, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (957, (v / 4 % 2)), (958, (v % 2)), (959, (v / 2 % 2)), (970, (ind (more (a v) = true))), (971, (bits (a v) 0 32)), (972, (bits (a v) 32 16)), (973, (bits (a v) 48 16)), (978, 1)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.taken (pc := 1163) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1216) (ns := [(field k 1968 4), 1]) (w := 1) h rfl rfl rfl rfl rfl (by rw [ho]; rfl) ?_
  refine Go.taken (pc := 1217) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (193, (down2 k t.1 a v)), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (240, (across2 k t.1 a v)), (241, (slice k t.1 a v)), (242, 0), (300, (field k 1968 4)), (934, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (937, l), (938, l), (939, (((p + l / 32 * 2097152) % 4294967296))), (944, (adr (rk k t.1) (4 * l))), (949, 4398046774912), (950, (v % 4)), (952, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (957, (v / 4 % 2)), (958, (v % 2)), (959, (v / 2 % 2)), (970, (ind (more (a v) = true))), (971, (bits (a v) 0 32)), (972, (bits (a v) 32 16)), (973, (bits (a v) 48 16))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem sto_read00 (h : Setup k d) {v l p : Nat} (hl : l < 128) (ht : ¬turned k) (hy : ¬more (a v) = true)
    (cont : Go k d t a n 1233 m 2 q [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (193, (down2 k t.1 a v)), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (240, (across2 k t.1 a v)), (241, (slice k t.1 a v)), (242, 0), (300, (field k 1968 4)), (934, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (937, l), (938, l), (939, (((p + l / 32 * 2097152) % 4294967296))), (944, (adr (rk k t.1) (4 * l))), (949, 4398046774912), (950, (v % 4)), (952, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (957, (v / 4 % 2)), (958, (v % 2)), (959, (v / 2 % 2)), (970, (ind (more (a v) = true))), (971, 0), (972, 0), (973, 0)] F) :
    Go k d t a (n + 27) 1139 m 2 q [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (193, (down2 k t.1 a v)), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (240, (across2 k t.1 a v)), (241, (slice k t.1 a v)), (242, 0), (300, (field k 1968 4)), (934, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (937, l), (938, l), (939, (((p + l / 32 * 2097152) % 4294967296))), (944, (adr (rk k t.1) (4 * l))), (949, 4398046774912), (950, (v % 4)), (952, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (957, (v / 4 % 2)), (958, (v % 2)), (959, (v / 2 % 2))] (⟨(v + 1), 0, 1144, m, .wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta, false⟩ :: ⟨(v + 1), 0, 1147, m, .answer (v % 2) v, false⟩ :: ⟨(v + 1), 0, 1156, m, .fence (.proxy (.sp .shared)), false⟩ :: ⟨(v + 1), 0, 1157, m, .fence (.restricted (.sharedCta true)), false⟩ :: ⟨(v + 1), 0, 1161, m, .arrive 0 (backAt (v % 2)) 0 .relaxed .cluster, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ho : field k 1968 4 = 0 := by rw [h.host.order]; simp [ht]
  have hh := h.half
  have hx1 : (bits (a v) 0 32) < 4294967296 := bits_lt; have hx2 : (bits (a v) 32 16) < 65536 := bits_lt
  refine Go.alu (pc := 1139) (ns := [(v % 2), 3]) (w := (8 * (v % 2))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1140) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 1141) (ns := [(adr (rk k t.1) 0), (8 * (v % 2))]) (w := (adr (rk k t.1) (8 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1142) (ns := [(adr (rk k t.1) (8 * (v % 2))), 208]) (w := (adr (rk k t.1) (8 * (v % 2) + 208))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1143) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 1144) (r := (rk k t.1)) (o := (8 * (v % 2) + 208)) (u := (v / 2 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 1145) (ns := [(adr (rk k t.1) (8 * (v % 2))), (8 * (v % 2))]) (w := (adr (rk k t.1) (16 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1146) (ns := [(adr (rk k t.1) (16 * (v % 2))), 352]) (w := (adr (rk k t.1) (16 * (v % 2) + 352))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.answer (pc := 1147) (s := (v % 2)) (c := v) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) (by unfold respAt; omega)) (by omega) ?_
  refine Go.yes (pc := 1148) h rfl rfl rfl ?_
  refine Go.alu (pc := 1149) (ns := [1, 0, (ind (more (a v) = true))]) (w := (ind (more (a v) = true))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.movNot (pc := 1150) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.movNot (pc := 1151) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.movNot (pc := 1152) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.past (pc := 1153) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.past (pc := 1154) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.past (pc := 1155) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.fence (pc := 1156) h rfl rfl rfl (by omega) nofun ?_
  refine Go.fence (pc := 1157) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 1158) (ns := [(adr (rk k t.1) (8 * (v % 2))), 224]) (w := (adr (rk k t.1) (8 * (v % 2) + 224))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1159) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 1160) (r := (rk k t.1)) (o := (8 * (v % 2) + 224)) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 1161) (r := 0) (o := (8 * (v % 2) + 224)) (tx := 0) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v977 =>  ?_
  refine Go.alu (pc := 1162) (ns := [0, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (193, (down2 k t.1 a v)), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (240, (across2 k t.1 a v)), (241, (slice k t.1 a v)), (242, 0), (300, (field k 1968 4)), (934, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (937, l), (938, l), (939, (((p + l / 32 * 2097152) % 4294967296))), (944, (adr (rk k t.1) (4 * l))), (949, 4398046774912), (950, (v % 4)), (952, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (957, (v / 4 % 2)), (958, (v % 2)), (959, (v / 2 % 2)), (970, (ind (more (a v) = true))), (971, 0), (972, 0), (973, 0), (978, 1)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.taken (pc := 1163) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1216) (ns := [(field k 1968 4), 1]) (w := 1) h rfl rfl rfl rfl rfl (by rw [ho]; rfl) ?_
  refine Go.taken (pc := 1217) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (193, (down2 k t.1 a v)), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (240, (across2 k t.1 a v)), (241, (slice k t.1 a v)), (242, 0), (300, (field k 1968 4)), (934, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (937, l), (938, l), (939, (((p + l / 32 * 2097152) % 4294967296))), (944, (adr (rk k t.1) (4 * l))), (949, 4398046774912), (950, (v % 4)), (952, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (957, (v / 4 % 2)), (958, (v % 2)), (959, (v / 2 % 2)), (970, (ind (more (a v) = true))), (971, 0), (972, 0), (973, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem sto_row_one (h : Setup k d) {v l p dn dc sl : Nat} (hl : l < 128) (h1 : field k 1288 1 = 0) (hR : Real k a v → (firstCol k t.1 a v) < 2 ^ 31 ∧ (ownRow k t.1 a v) < 2 ^ 31)
    (cont : ∀ (q1 : St) (r u : Nat), q1.ptr = q.ptr → (isRow k t.1 a v l = true → r = q1.row) → (((firstCol k t.1 a v) < 2 ^ 31 → u = (Arr.weightScale.addr k + 4 * ((firstCol k t.1 a v) + l)) % 2 ^ 64) ∧ u < 2 ^ 64) → Go k d t a n 1355 m 2 q1 [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (241, (slice k t.1 a v)), (242, 0), (300, (field k 1968 4)), (934, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (937, l), (938, l), (939, (((p + l / 32 * 2097152) % 4294967296))), (944, (adr (rk k t.1) (4 * l))), (949, 4398046774912), (950, (v % 4)), (952, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (957, (v / 4 % 2)), (959, (v / 2 % 2)), (970, (ind (more (a v) = true))), (971, dn), (972, dc), (973, sl), (1052, ((v % 2) + 1)), (1053, (ownRow k t.1 a v)), (1054, (firstCol k t.1 a v)), (1063, u), (1064, r)] F) :
    Go k d t a (n + 17) 1233 m 2 q [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (193, (down2 k t.1 a v)), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (240, (across2 k t.1 a v)), (241, (slice k t.1 a v)), (242, 0), (300, (field k 1968 4)), (934, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (937, l), (938, l), (939, (((p + l / 32 * 2097152) % 4294967296))), (944, (adr (rk k t.1) (4 * l))), (949, 4398046774912), (950, (v % 4)), (952, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (957, (v / 4 % 2)), (958, (v % 2)), (959, (v / 2 % 2)), (970, (ind (more (a v) = true))), (971, dn), (972, dc), (973, sl)] (⟨(v + 1), 0, 1248, m, .row 0, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hfr : (ownRow k t.1 a v) % 128 = 0 ∧ (ownRow k t.1 a v) < 4294967296 := own_row
  have hfc : (firstCol k t.1 a v) % 128 = 0 ∧ (firstCol k t.1 a v) < 4294967296 := first_col
  have hz := h.sizes
  refine Go.alu (pc := 1233) (ns := [(field k 1288 1), 0]) (w := 0) h rfl rfl rfl rfl rfl (by rw [h1]; rfl) ?_
  refine Go.alu (pc := 1234) (ns := [l]) (w := l) h rfl rfl rfl rfl rfl ((a_cvt ..).trans (by omega)) ?_
  refine Go.alu (pc := 1235) (ns := [(v % 2), 1]) (w := ((v % 2) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1236) (ns := [(down2 k t.1 a v), 7]) (w := (ownRow k t.1 a v)) h rfl rfl rfl rfl rfl ((a_shl (P := 128) (by decide)).trans rfl) ?_
  refine Go.alu (pc := 1237) (ns := [(across2 k t.1 a v), 7]) (w := (firstCol k t.1 a v)) h rfl rfl rfl rfl rfl ((a_shl (P := 128) (by decide)).trans rfl) ?_
  refine Go.any (pc := 1238) (ns := [(ownRow k t.1 a v)]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v1055 e1055 =>  ?_
  refine Go.any (pc := 1239) (ns := [v1055, l]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v1056 e1056 =>  ?_
  refine Go.any (pc := 1240) (ns := [v1056, 2]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v1057 e1057 =>  ?_
  refine Go.any (pc := 1241) (ns := [(Arr.tokenScale.addr k), v1057]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v1058 e1058 =>  ?_
  refine Go.alu (pc := 1242) (ns := [(ownRow k t.1 a v), l]) (w := ((ownRow k t.1 a v) + l)) h rfl rfl rfl rfl rfl (below (j := 7) (by omega) hl rfl (by omega)) ?_
  refine Go.any (pc := 1243) (ns := [(firstCol k t.1 a v)]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v1060 e1060 =>  ?_
  refine Go.any (pc := 1244) (ns := [v1060, l]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v1061 e1061 =>  ?_
  refine Go.any (pc := 1245) (ns := [v1061, 2]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v1062 e1062 =>  ?_
  refine Go.any (pc := 1246) (ns := [(Arr.weightScale.addr k), v1062]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v1063 e1063 =>  ?_
  refine Go.past (pc := 1247) h rfl rfl rfl rfl ?_
  refine Go.row (pc := 1248) h rfl rfl rfl (by omega) (dV rfl h.scaleTop.1 rfl) (.inl (oneRow h1)) fun e1248 =>  ?_
  refine Go.jump (pc := 1249) h rfl rfl ?_
  refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (241, (slice k t.1 a v)), (242, 0), (300, (field k 1968 4)), (934, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (937, l), (938, l), (939, (((p + l / 32 * 2097152) % 4294967296))), (944, (adr (rk k t.1) (4 * l))), (949, 4398046774912), (950, (v % 4)), (952, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (957, (v / 4 % 2)), (959, (v / 2 % 2)), (970, (ind (more (a v) = true))), (971, dn), (972, dc), (973, sl), (1052, ((v % 2) + 1)), (1053, (ownRow k t.1 a v)), (1054, (firstCol k t.1 a v)), (1063, v1063), (1064, e1248)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont { q with row := e1248 } e1248 _ rfl (fun _ => rfl) ⟨scaleAddr e1060 e1061 e1062 e1063 (by omega) hl, add64_lt e1063⟩

theorem sto_row_low (h : Setup k d) {v l p dn dc sl : Nat} (hl : l < 128) (h1 : field k 1288 1 = 1) (hL : Low ((ownRow k t.1 a v) + l) (M k)) (hR : Real k a v → (firstCol k t.1 a v) < 2 ^ 31 ∧ (ownRow k t.1 a v) < 2 ^ 31)
    (cont : ∀ (q1 : St) (r u : Nat), q1.ptr = q.ptr → (isRow k t.1 a v l = true → r = q1.row) → (((firstCol k t.1 a v) < 2 ^ 31 → u = (Arr.weightScale.addr k + 4 * ((firstCol k t.1 a v) + l)) % 2 ^ 64) ∧ u < 2 ^ 64) → Go k d t a n 1355 m 2 q1 [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (241, (slice k t.1 a v)), (242, 0), (300, (field k 1968 4)), (934, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (937, l), (938, l), (939, (((p + l / 32 * 2097152) % 4294967296))), (944, (adr (rk k t.1) (4 * l))), (949, 4398046774912), (950, (v % 4)), (952, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (957, (v / 4 % 2)), (959, (v / 2 % 2)), (970, (ind (more (a v) = true))), (971, dn), (972, dc), (973, sl), (1052, ((v % 2) + 1)), (1053, (ownRow k t.1 a v)), (1054, (firstCol k t.1 a v)), (1063, u), (1064, r)] F) :
    Go k d t a (n + 120) 1233 m 2 q [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (193, (down2 k t.1 a v)), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (240, (across2 k t.1 a v)), (241, (slice k t.1 a v)), (242, 0), (300, (field k 1968 4)), (934, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (937, l), (938, l), (939, (((p + l / 32 * 2097152) % 4294967296))), (944, (adr (rk k t.1) (4 * l))), (949, 4398046774912), (950, (v % 4)), (952, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (957, (v / 4 % 2)), (958, (v % 2)), (959, (v / 2 % 2)), (970, (ind (more (a v) = true))), (971, dn), (972, dc), (973, sl)] (⟨(v + 1), 0, 1354, m, .row ((ownRow k t.1 a v) + l), false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hfr : (ownRow k t.1 a v) % 128 = 0 ∧ (ownRow k t.1 a v) < 4294967296 := own_row
  have hfc : (firstCol k t.1 a v) % 128 = 0 ∧ (firstCol k t.1 a v) < 4294967296 := first_col
  have hz := h.sizes
  refine Go.alu (pc := 1233) (ns := [(field k 1288 1), 0]) (w := 1) h rfl rfl rfl rfl rfl (by rw [h1]; rfl) ?_
  refine Go.alu (pc := 1234) (ns := [l]) (w := l) h rfl rfl rfl rfl rfl ((a_cvt ..).trans (by omega)) ?_
  refine Go.alu (pc := 1235) (ns := [(v % 2), 1]) (w := ((v % 2) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1236) (ns := [(down2 k t.1 a v), 7]) (w := (ownRow k t.1 a v)) h rfl rfl rfl rfl rfl ((a_shl (P := 128) (by decide)).trans rfl) ?_
  refine Go.alu (pc := 1237) (ns := [(across2 k t.1 a v), 7]) (w := (firstCol k t.1 a v)) h rfl rfl rfl rfl rfl ((a_shl (P := 128) (by decide)).trans rfl) ?_
  refine Go.any (pc := 1238) (ns := [(ownRow k t.1 a v)]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v1055 e1055 =>  ?_
  refine Go.any (pc := 1239) (ns := [v1055, l]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v1056 e1056 =>  ?_
  refine Go.any (pc := 1240) (ns := [v1056, 2]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v1057 e1057 =>  ?_
  refine Go.any (pc := 1241) (ns := [(Arr.tokenScale.addr k), v1057]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v1058 e1058 =>  ?_
  refine Go.alu (pc := 1242) (ns := [(ownRow k t.1 a v), l]) (w := ((ownRow k t.1 a v) + l)) h rfl rfl rfl rfl rfl (below (j := 7) (by omega) hl rfl (by omega)) ?_
  refine Go.any (pc := 1243) (ns := [(firstCol k t.1 a v)]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v1060 e1060 =>  ?_
  refine Go.any (pc := 1244) (ns := [v1060, l]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v1061 e1061 =>  ?_
  refine Go.any (pc := 1245) (ns := [v1061, 2]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v1062 e1062 =>  ?_
  refine Go.any (pc := 1246) (ns := [(Arr.weightScale.addr k), v1062]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v1063 e1063 =>  ?_
  refine Go.taken (pc := 1247) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1250) (ns := [((ownRow k t.1 a v) + l), (M k)]) (w := (ind (¬Low ((ownRow k t.1 a v) + l) (M k)))) h rfl rfl rfl rfl rfl (geLow (by omega) (by omega)) ?_
  refine Go.alu (pc := 1251) (ns := [((ownRow k t.1 a v) + l), (M k)]) (w := (ind (Low ((ownRow k t.1 a v) + l) (M k)))) h rfl rfl rfl rfl rfl (ltLow (by omega) (by omega)) ?_
  refine Go.alu (pc := 1252) (ns := [65534, 0, (ind (Low ((ownRow k t.1 a v) + l) (M k)))]) (w := 65534) h rfl rfl rfl rfl rfl (selInd (ite_eq_left hL).symm) ?_
  refine Go.alu (pc := 1253) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1254) h rfl rfl rfl (ind_zero (not_not_intro hL)) ?_
  refine Go.scale (pc := 1255) h rfl rfl (dV rfl (add64_lt e1058) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1055 e1056 e1057 e1058 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1255 =>  ?_
  refine Go.alu (pc := 1256) (ns := [65534, 2]) (w := 2) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1257) (ns := [2, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1258) h rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (241, (slice k t.1 a v)), (242, 0), (300, (field k 1968 4)), (934, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (937, l), (938, l), (939, (((p + l / 32 * 2097152) % 4294967296))), (944, (adr (rk k t.1) (4 * l))), (949, 4398046774912), (950, (v % 4)), (952, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (957, (v / 4 % 2)), (959, (v / 2 % 2)), (970, (ind (more (a v) = true))), (971, dn), (972, dc), (973, sl), (1052, ((v % 2) + 1)), (1053, (ownRow k t.1 a v)), (1054, (firstCol k t.1 a v)), (1058, v1058), (1059, ((ownRow k t.1 a v) + l)), (1063, v1063), (1067, 65534), (1068, 2)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.scale (pc := 1259) h rfl rfl (dV rfl (add64_lt e1058) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1055 e1056 e1057 e1058 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1259 =>  ?_
  refine Go.alu (pc := 1260) (ns := [65534, 4]) (w := 4) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1261) (ns := [4, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1262) h rfl rfl rfl rfl ?_
  refine Go.scale (pc := 1263) h rfl rfl (dV rfl (add64_lt e1058) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1055 e1056 e1057 e1058 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1263 =>  ?_
  refine Go.alu (pc := 1264) (ns := [65534, 8]) (w := 8) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1265) (ns := [8, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1266) h rfl rfl rfl rfl ?_
  refine Go.scale (pc := 1267) h rfl rfl (dV rfl (add64_lt e1058) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1055 e1056 e1057 e1058 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1267 =>  ?_
  refine Go.alu (pc := 1268) (ns := [65534, 16]) (w := 16) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1269) (ns := [16, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1270) h rfl rfl rfl rfl ?_
  refine Go.scale (pc := 1271) h rfl rfl (dV rfl (add64_lt e1058) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1055 e1056 e1057 e1058 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1271 =>  ?_
  refine Go.alu (pc := 1272) (ns := [65534, 32]) (w := 32) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1273) (ns := [32, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1274) h rfl rfl rfl rfl ?_
  refine Go.scale (pc := 1275) h rfl rfl (dV rfl (add64_lt e1058) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1055 e1056 e1057 e1058 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1275 =>  ?_
  refine Go.alu (pc := 1276) (ns := [65534, 64]) (w := 64) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1277) (ns := [64, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1278) h rfl rfl rfl rfl ?_
  refine Go.scale (pc := 1279) h rfl rfl (dV rfl (add64_lt e1058) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1055 e1056 e1057 e1058 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1279 =>  ?_
  refine Go.alu (pc := 1280) (ns := [((ownRow k t.1 a v) + l), (M k)]) (w := (ind (¬Low ((ownRow k t.1 a v) + l) (M k)))) h rfl rfl rfl rfl rfl (geLow (by omega) (by omega)) ?_
  refine Go.past (pc := 1281) h rfl rfl rfl (ind_zero (not_not_intro hL)) ?_
  refine Go.scale (pc := 1282) h rfl rfl (dV rfl (add64_lt e1058) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1055 e1056 e1057 e1058 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1282 =>  ?_
  refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (241, (slice k t.1 a v)), (242, 0), (300, (field k 1968 4)), (934, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (937, l), (938, l), (939, (((p + l / 32 * 2097152) % 4294967296))), (944, (adr (rk k t.1) (4 * l))), (949, 4398046774912), (950, (v % 4)), (952, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (957, (v / 4 % 2)), (959, (v / 2 % 2)), (970, (ind (more (a v) = true))), (971, dn), (972, dc), (973, sl), (1052, ((v % 2) + 1)), (1053, (ownRow k t.1 a v)), (1054, (firstCol k t.1 a v)), (1058, v1058), (1059, ((ownRow k t.1 a v) + l)), (1063, v1063), (1064, e1282), (1068, 2), (1070, 4), (1072, 8), (1074, 16), (1076, 32), (1078, 64)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 1283) (ns := [((ownRow k t.1 a v) + l), (M k)]) (w := (ind (¬Low ((ownRow k t.1 a v) + l) (M k)))) h rfl rfl rfl rfl rfl (geLow (by omega) (by omega)) ?_
  refine Go.past (pc := 1284) h rfl rfl rfl (ind_zero (not_not_intro hL)) ?_
  refine Go.scale (pc := 1285) h rfl rfl (dV rfl (add64_lt e1058) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1055 e1056 e1057 e1058 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1285 =>  ?_
  refine Go.alu (pc := 1286) (ns := [2, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1287) h rfl rfl rfl rfl ?_
  refine Go.scale (pc := 1288) h rfl rfl (dV rfl (add64_lt e1058) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1055 e1056 e1057 e1058 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1288 =>  ?_
  refine Go.alu (pc := 1289) (ns := [4, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1290) h rfl rfl rfl rfl ?_
  refine Go.scale (pc := 1291) h rfl rfl (dV rfl (add64_lt e1058) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1055 e1056 e1057 e1058 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1291 =>  ?_
  refine Go.alu (pc := 1292) (ns := [8, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1293) h rfl rfl rfl rfl ?_
  refine Go.scale (pc := 1294) h rfl rfl (dV rfl (add64_lt e1058) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1055 e1056 e1057 e1058 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1294 =>  ?_
  refine Go.alu (pc := 1295) (ns := [16, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1296) h rfl rfl rfl rfl ?_
  refine Go.scale (pc := 1297) h rfl rfl (dV rfl (add64_lt e1058) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1055 e1056 e1057 e1058 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1297 =>  ?_
  refine Go.alu (pc := 1298) (ns := [32, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1299) h rfl rfl rfl rfl ?_
  refine Go.scale (pc := 1300) h rfl rfl (dV rfl (add64_lt e1058) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1055 e1056 e1057 e1058 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1300 =>  ?_
  refine Go.alu (pc := 1301) (ns := [64, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1302) h rfl rfl rfl rfl ?_
  refine Go.scale (pc := 1303) h rfl rfl (dV rfl (add64_lt e1058) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1055 e1056 e1057 e1058 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1303 =>  ?_
  refine Go.alu (pc := 1304) (ns := [((ownRow k t.1 a v) + l), (M k)]) (w := (ind (¬Low ((ownRow k t.1 a v) + l) (M k)))) h rfl rfl rfl rfl rfl (geLow (by omega) (by omega)) ?_
  refine Go.past (pc := 1305) h rfl rfl rfl (ind_zero (not_not_intro hL)) ?_
  refine Go.scale (pc := 1306) h rfl rfl (dV rfl (add64_lt e1058) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1055 e1056 e1057 e1058 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1306 =>  ?_
  refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (241, (slice k t.1 a v)), (242, 0), (300, (field k 1968 4)), (934, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (937, l), (938, l), (939, (((p + l / 32 * 2097152) % 4294967296))), (944, (adr (rk k t.1) (4 * l))), (949, 4398046774912), (950, (v % 4)), (952, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (957, (v / 4 % 2)), (959, (v / 2 % 2)), (970, (ind (more (a v) = true))), (971, dn), (972, dc), (973, sl), (1052, ((v % 2) + 1)), (1053, (ownRow k t.1 a v)), (1054, (firstCol k t.1 a v)), (1058, v1058), (1059, ((ownRow k t.1 a v) + l)), (1063, v1063), (1064, e1306), (1068, 2), (1070, 4), (1072, 8), (1074, 16), (1076, 32), (1078, 64)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 1307) (ns := [((ownRow k t.1 a v) + l), (M k)]) (w := (ind (¬Low ((ownRow k t.1 a v) + l) (M k)))) h rfl rfl rfl rfl rfl (geLow (by omega) (by omega)) ?_
  refine Go.past (pc := 1308) h rfl rfl rfl (ind_zero (not_not_intro hL)) ?_
  refine Go.scale (pc := 1309) h rfl rfl (dV rfl (add64_lt e1058) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1055 e1056 e1057 e1058 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1309 =>  ?_
  refine Go.alu (pc := 1310) (ns := [2, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1311) h rfl rfl rfl rfl ?_
  refine Go.scale (pc := 1312) h rfl rfl (dV rfl (add64_lt e1058) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1055 e1056 e1057 e1058 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1312 =>  ?_
  refine Go.alu (pc := 1313) (ns := [4, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1314) h rfl rfl rfl rfl ?_
  refine Go.scale (pc := 1315) h rfl rfl (dV rfl (add64_lt e1058) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1055 e1056 e1057 e1058 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1315 =>  ?_
  refine Go.alu (pc := 1316) (ns := [8, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1317) h rfl rfl rfl rfl ?_
  refine Go.scale (pc := 1318) h rfl rfl (dV rfl (add64_lt e1058) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1055 e1056 e1057 e1058 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1318 =>  ?_
  refine Go.alu (pc := 1319) (ns := [16, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1320) h rfl rfl rfl rfl ?_
  refine Go.scale (pc := 1321) h rfl rfl (dV rfl (add64_lt e1058) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1055 e1056 e1057 e1058 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1321 =>  ?_
  refine Go.alu (pc := 1322) (ns := [32, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1323) h rfl rfl rfl rfl ?_
  refine Go.scale (pc := 1324) h rfl rfl (dV rfl (add64_lt e1058) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1055 e1056 e1057 e1058 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1324 =>  ?_
  refine Go.alu (pc := 1325) (ns := [64, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1326) h rfl rfl rfl rfl ?_
  refine Go.scale (pc := 1327) h rfl rfl (dV rfl (add64_lt e1058) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1055 e1056 e1057 e1058 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1327 =>  ?_
  refine Go.alu (pc := 1328) (ns := [((ownRow k t.1 a v) + l), (M k)]) (w := (ind (¬Low ((ownRow k t.1 a v) + l) (M k)))) h rfl rfl rfl rfl rfl (geLow (by omega) (by omega)) ?_
  refine Go.past (pc := 1329) h rfl rfl rfl (ind_zero (not_not_intro hL)) ?_
  refine Go.scale (pc := 1330) h rfl rfl (dV rfl (add64_lt e1058) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1055 e1056 e1057 e1058 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1330 =>  ?_
  refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (241, (slice k t.1 a v)), (242, 0), (300, (field k 1968 4)), (934, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (937, l), (938, l), (939, (((p + l / 32 * 2097152) % 4294967296))), (944, (adr (rk k t.1) (4 * l))), (949, 4398046774912), (950, (v % 4)), (952, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (957, (v / 4 % 2)), (959, (v / 2 % 2)), (970, (ind (more (a v) = true))), (971, dn), (972, dc), (973, sl), (1052, ((v % 2) + 1)), (1053, (ownRow k t.1 a v)), (1054, (firstCol k t.1 a v)), (1058, v1058), (1059, ((ownRow k t.1 a v) + l)), (1063, v1063), (1064, e1330), (1068, 2), (1070, 4), (1072, 8), (1074, 16), (1076, 32), (1078, 64)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 1331) (ns := [((ownRow k t.1 a v) + l), (M k)]) (w := (ind (¬Low ((ownRow k t.1 a v) + l) (M k)))) h rfl rfl rfl rfl rfl (geLow (by omega) (by omega)) ?_
  refine Go.past (pc := 1332) h rfl rfl rfl (ind_zero (not_not_intro hL)) ?_
  refine Go.scale (pc := 1333) h rfl rfl (dV rfl (add64_lt e1058) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1055 e1056 e1057 e1058 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1333 =>  ?_
  refine Go.alu (pc := 1334) (ns := [2, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1335) h rfl rfl rfl rfl ?_
  refine Go.scale (pc := 1336) h rfl rfl (dV rfl (add64_lt e1058) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1055 e1056 e1057 e1058 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1336 =>  ?_
  refine Go.alu (pc := 1337) (ns := [4, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1338) h rfl rfl rfl rfl ?_
  refine Go.scale (pc := 1339) h rfl rfl (dV rfl (add64_lt e1058) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1055 e1056 e1057 e1058 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1339 =>  ?_
  refine Go.alu (pc := 1340) (ns := [8, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1341) h rfl rfl rfl rfl ?_
  refine Go.scale (pc := 1342) h rfl rfl (dV rfl (add64_lt e1058) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1055 e1056 e1057 e1058 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1342 =>  ?_
  refine Go.alu (pc := 1343) (ns := [16, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1344) h rfl rfl rfl rfl ?_
  refine Go.scale (pc := 1345) h rfl rfl (dV rfl (add64_lt e1058) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1055 e1056 e1057 e1058 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1345 =>  ?_
  refine Go.alu (pc := 1346) (ns := [32, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1347) h rfl rfl rfl rfl ?_
  refine Go.scale (pc := 1348) h rfl rfl (dV rfl (add64_lt e1058) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1055 e1056 e1057 e1058 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1348 =>  ?_
  refine Go.alu (pc := 1349) (ns := [64, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1350) h rfl rfl rfl rfl ?_
  refine Go.scale (pc := 1351) h rfl rfl (dV rfl (add64_lt e1058) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1055 e1056 e1057 e1058 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1351 =>  ?_
  refine Go.alu (pc := 1352) (ns := [((ownRow k t.1 a v) + l), (M k)]) (w := (ind (¬Low ((ownRow k t.1 a v) + l) (M k)))) h rfl rfl rfl rfl rfl (geLow (by omega) (by omega)) ?_
  refine Go.past (pc := 1353) h rfl rfl rfl (ind_zero (not_not_intro hL)) ?_
  refine Go.row (pc := 1354) h rfl rfl rfl (by omega) (dV rfl (add64_lt e1058) rfl) (eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1055 e1056 e1057 e1058 (by omega) hl) hL) fun e1354 =>  ?_
  refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (241, (slice k t.1 a v)), (242, 0), (300, (field k 1968 4)), (934, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (937, l), (938, l), (939, (((p + l / 32 * 2097152) % 4294967296))), (944, (adr (rk k t.1) (4 * l))), (949, 4398046774912), (950, (v % 4)), (952, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (957, (v / 4 % 2)), (959, (v / 2 % 2)), (970, (ind (more (a v) = true))), (971, dn), (972, dc), (973, sl), (1052, ((v % 2) + 1)), (1053, (ownRow k t.1 a v)), (1054, (firstCol k t.1 a v)), (1063, v1063), (1064, e1354)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (241, (slice k t.1 a v)), (242, 0), (300, (field k 1968 4)), (934, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (937, l), (938, l), (939, (((p + l / 32 * 2097152) % 4294967296))), (944, (adr (rk k t.1) (4 * l))), (949, 4398046774912), (950, (v % 4)), (952, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (957, (v / 4 % 2)), (959, (v / 2 % 2)), (970, (ind (more (a v) = true))), (971, dn), (972, dc), (973, sl), (1052, ((v % 2) + 1)), (1053, (ownRow k t.1 a v)), (1054, (firstCol k t.1 a v)), (1063, v1063), (1064, e1354)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont { q with row := e1354 } e1354 _ rfl (fun _ => rfl) ⟨scaleAddr e1060 e1061 e1062 e1063 (by omega) hl, add64_lt e1063⟩

theorem sto_row_high (h : Setup k d) {v l p dn dc sl : Nat} (hl : l < 128) (h1 : field k 1288 1 = 1) (hL : ¬Low ((ownRow k t.1 a v) + l) (M k)) (hR : Real k a v → (firstCol k t.1 a v) < 2 ^ 31 ∧ (ownRow k t.1 a v) < 2 ^ 31)
    (cont : ∀ (q1 : St) (r u : Nat), q1.ptr = q.ptr → (isRow k t.1 a v l = true → r = q1.row) → (((firstCol k t.1 a v) < 2 ^ 31 → u = (Arr.weightScale.addr k + 4 * ((firstCol k t.1 a v) + l)) % 2 ^ 64) ∧ u < 2 ^ 64) → Go k d t a n 1355 m 2 q1 [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (241, (slice k t.1 a v)), (242, 0), (300, (field k 1968 4)), (934, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (937, l), (938, l), (939, (((p + l / 32 * 2097152) % 4294967296))), (944, (adr (rk k t.1) (4 * l))), (949, 4398046774912), (950, (v % 4)), (952, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (957, (v / 4 % 2)), (959, (v / 2 % 2)), (970, (ind (more (a v) = true))), (971, dn), (972, dc), (973, sl), (1052, ((v % 2) + 1)), (1053, (ownRow k t.1 a v)), (1054, (firstCol k t.1 a v)), (1063, u), (1064, r)] F) :
    Go k d t a (n + 88) 1233 m 2 q [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (193, (down2 k t.1 a v)), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (240, (across2 k t.1 a v)), (241, (slice k t.1 a v)), (242, 0), (300, (field k 1968 4)), (934, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (937, l), (938, l), (939, (((p + l / 32 * 2097152) % 4294967296))), (944, (adr (rk k t.1) (4 * l))), (949, 4398046774912), (950, (v % 4)), (952, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (957, (v / 4 % 2)), (958, (v % 2)), (959, (v / 2 % 2)), (970, (ind (more (a v) = true))), (971, dn), (972, dc), (973, sl)] F := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hfr : (ownRow k t.1 a v) % 128 = 0 ∧ (ownRow k t.1 a v) < 4294967296 := own_row
  have hfc : (firstCol k t.1 a v) % 128 = 0 ∧ (firstCol k t.1 a v) < 4294967296 := first_col
  have hz := h.sizes
  refine Go.alu (pc := 1233) (ns := [(field k 1288 1), 0]) (w := 1) h rfl rfl rfl rfl rfl (by rw [h1]; rfl) ?_
  refine Go.alu (pc := 1234) (ns := [l]) (w := l) h rfl rfl rfl rfl rfl ((a_cvt ..).trans (by omega)) ?_
  refine Go.alu (pc := 1235) (ns := [(v % 2), 1]) (w := ((v % 2) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1236) (ns := [(down2 k t.1 a v), 7]) (w := (ownRow k t.1 a v)) h rfl rfl rfl rfl rfl ((a_shl (P := 128) (by decide)).trans rfl) ?_
  refine Go.alu (pc := 1237) (ns := [(across2 k t.1 a v), 7]) (w := (firstCol k t.1 a v)) h rfl rfl rfl rfl rfl ((a_shl (P := 128) (by decide)).trans rfl) ?_
  refine Go.any (pc := 1238) (ns := [(ownRow k t.1 a v)]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v1055 e1055 =>  ?_
  refine Go.any (pc := 1239) (ns := [v1055, l]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v1056 e1056 =>  ?_
  refine Go.any (pc := 1240) (ns := [v1056, 2]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v1057 e1057 =>  ?_
  refine Go.any (pc := 1241) (ns := [(Arr.tokenScale.addr k), v1057]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v1058 e1058 =>  ?_
  refine Go.alu (pc := 1242) (ns := [(ownRow k t.1 a v), l]) (w := ((ownRow k t.1 a v) + l)) h rfl rfl rfl rfl rfl (below (j := 7) (by omega) hl rfl (by omega)) ?_
  refine Go.any (pc := 1243) (ns := [(firstCol k t.1 a v)]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v1060 e1060 =>  ?_
  refine Go.any (pc := 1244) (ns := [v1060, l]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v1061 e1061 =>  ?_
  refine Go.any (pc := 1245) (ns := [v1061, 2]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v1062 e1062 =>  ?_
  refine Go.any (pc := 1246) (ns := [(Arr.weightScale.addr k), v1062]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v1063 e1063 =>  ?_
  refine Go.taken (pc := 1247) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1250) (ns := [((ownRow k t.1 a v) + l), (M k)]) (w := (ind (¬Low ((ownRow k t.1 a v) + l) (M k)))) h rfl rfl rfl rfl rfl (geLow (by omega) (by omega)) ?_
  refine Go.alu (pc := 1251) (ns := [((ownRow k t.1 a v) + l), (M k)]) (w := (ind (Low ((ownRow k t.1 a v) + l) (M k)))) h rfl rfl rfl rfl rfl (ltLow (by omega) (by omega)) ?_
  refine Go.alu (pc := 1252) (ns := [65534, 0, (ind (Low ((ownRow k t.1 a v) + l) (M k)))]) (w := 0) h rfl rfl rfl rfl rfl (selInd (ite_eq_right hL).symm) ?_
  refine Go.alu (pc := 1253) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1254) h rfl rfl rfl (ind_ne.2 hL) ?_
  refine Go.alu (pc := 1256) (ns := [0, 2]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1257) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1258) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1260) (ns := [0, 4]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (241, (slice k t.1 a v)), (242, 0), (300, (field k 1968 4)), (934, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (937, l), (938, l), (939, (((p + l / 32 * 2097152) % 4294967296))), (944, (adr (rk k t.1) (4 * l))), (949, 4398046774912), (950, (v % 4)), (952, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (957, (v / 4 % 2)), (959, (v / 2 % 2)), (970, (ind (more (a v) = true))), (971, dn), (972, dc), (973, sl), (1052, ((v % 2) + 1)), (1053, (ownRow k t.1 a v)), (1054, (firstCol k t.1 a v)), (1058, v1058), (1059, ((ownRow k t.1 a v) + l)), (1063, v1063), (1064, 0), (1067, 0), (1068, 0), (1070, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 1261) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1262) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1264) (ns := [0, 8]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1265) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1266) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1268) (ns := [0, 16]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1269) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1270) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1272) (ns := [0, 32]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1273) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1274) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1276) (ns := [0, 64]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1277) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1278) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1280) (ns := [((ownRow k t.1 a v) + l), (M k)]) (w := (ind (¬Low ((ownRow k t.1 a v) + l) (M k)))) h rfl rfl rfl rfl rfl (geLow (by omega) (by omega)) ?_
  refine Go.taken (pc := 1281) h rfl rfl rfl (ind_ne.2 hL) ?_
  refine Go.alu (pc := 1283) (ns := [((ownRow k t.1 a v) + l), (M k)]) (w := (ind (¬Low ((ownRow k t.1 a v) + l) (M k)))) h rfl rfl rfl rfl rfl (geLow (by omega) (by omega)) ?_
  refine Go.taken (pc := 1284) h rfl rfl rfl (ind_ne.2 hL) ?_
  refine Go.alu (pc := 1286) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1287) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1289) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1290) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1292) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1293) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (241, (slice k t.1 a v)), (242, 0), (300, (field k 1968 4)), (934, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (937, l), (938, l), (939, (((p + l / 32 * 2097152) % 4294967296))), (944, (adr (rk k t.1) (4 * l))), (949, 4398046774912), (950, (v % 4)), (952, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (957, (v / 4 % 2)), (959, (v / 2 % 2)), (970, (ind (more (a v) = true))), (971, dn), (972, dc), (973, sl), (1052, ((v % 2) + 1)), (1053, (ownRow k t.1 a v)), (1054, (firstCol k t.1 a v)), (1058, v1058), (1059, ((ownRow k t.1 a v) + l)), (1063, v1063), (1064, 0), (1068, 0), (1070, 0), (1072, 0), (1074, 0), (1076, 0), (1078, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 1295) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1296) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1298) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1299) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1301) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1302) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1304) (ns := [((ownRow k t.1 a v) + l), (M k)]) (w := (ind (¬Low ((ownRow k t.1 a v) + l) (M k)))) h rfl rfl rfl rfl rfl (geLow (by omega) (by omega)) ?_
  refine Go.taken (pc := 1305) h rfl rfl rfl (ind_ne.2 hL) ?_
  refine Go.alu (pc := 1307) (ns := [((ownRow k t.1 a v) + l), (M k)]) (w := (ind (¬Low ((ownRow k t.1 a v) + l) (M k)))) h rfl rfl rfl rfl rfl (geLow (by omega) (by omega)) ?_
  refine Go.taken (pc := 1308) h rfl rfl rfl (ind_ne.2 hL) ?_
  refine Go.alu (pc := 1310) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1311) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1313) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1314) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1316) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1317) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1319) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1320) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1322) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1323) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1325) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1326) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1328) (ns := [((ownRow k t.1 a v) + l), (M k)]) (w := (ind (¬Low ((ownRow k t.1 a v) + l) (M k)))) h rfl rfl rfl rfl rfl (geLow (by omega) (by omega)) ?_
  refine Go.taken (pc := 1329) h rfl rfl rfl (ind_ne.2 hL) ?_
  refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (241, (slice k t.1 a v)), (242, 0), (300, (field k 1968 4)), (934, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (937, l), (938, l), (939, (((p + l / 32 * 2097152) % 4294967296))), (944, (adr (rk k t.1) (4 * l))), (949, 4398046774912), (950, (v % 4)), (952, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (957, (v / 4 % 2)), (959, (v / 2 % 2)), (970, (ind (more (a v) = true))), (971, dn), (972, dc), (973, sl), (1052, ((v % 2) + 1)), (1053, (ownRow k t.1 a v)), (1054, (firstCol k t.1 a v)), (1058, v1058), (1059, ((ownRow k t.1 a v) + l)), (1063, v1063), (1064, 0), (1068, 0), (1070, 0), (1072, 0), (1074, 0), (1076, 0), (1078, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 1331) (ns := [((ownRow k t.1 a v) + l), (M k)]) (w := (ind (¬Low ((ownRow k t.1 a v) + l) (M k)))) h rfl rfl rfl rfl rfl (geLow (by omega) (by omega)) ?_
  refine Go.taken (pc := 1332) h rfl rfl rfl (ind_ne.2 hL) ?_
  refine Go.alu (pc := 1334) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1335) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1337) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1338) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1340) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1341) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1343) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1344) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1346) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1347) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1349) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1350) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1352) (ns := [((ownRow k t.1 a v) + l), (M k)]) (w := (ind (¬Low ((ownRow k t.1 a v) + l) (M k)))) h rfl rfl rfl rfl rfl (geLow (by omega) (by omega)) ?_
  refine Go.taken (pc := 1353) h rfl rfl rfl (ind_ne.2 hL) ?_
  refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (241, (slice k t.1 a v)), (242, 0), (300, (field k 1968 4)), (934, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (937, l), (938, l), (939, (((p + l / 32 * 2097152) % 4294967296))), (944, (adr (rk k t.1) (4 * l))), (949, 4398046774912), (950, (v % 4)), (952, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (957, (v / 4 % 2)), (959, (v / 2 % 2)), (970, (ind (more (a v) = true))), (971, dn), (972, dc), (973, sl), (1052, ((v % 2) + 1)), (1053, (ownRow k t.1 a v)), (1054, (firstCol k t.1 a v)), (1063, v1063), (1064, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont q 0 _ rfl (fun h2 => absurd (of_decide_eq_true h2 h1) hL) ⟨scaleAddr e1060 e1061 e1062 e1063 (by omega) hl, add64_lt e1063⟩

theorem sto_col_one (h : Setup k d) {v l p dn dc sl r u : Nat} (hl : l < 128) (h1 : field k 1304 1 = 0) (hR : Real k a v → (firstCol k t.1 a v) < 2 ^ 31 ∧ (ownRow k t.1 a v) < 2 ^ 31) (hu : ((firstCol k t.1 a v) < 2 ^ 31 → u = (Arr.weightScale.addr k + 4 * ((firstCol k t.1 a v) + l)) % 2 ^ 64) ∧ u < 2 ^ 64)
    (cont : ∀ q1 : St, q1.ptr = q.ptr → q1.row = q.row → Go k d t a n 1415 m 2 q1 [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (241, (slice k t.1 a v)), (242, 0), (300, (field k 1968 4)), (934, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (937, l), (938, l), (939, (((p + l / 32 * 2097152) % 4294967296))), (944, (adr (rk k t.1) (4 * l))), (949, 4398046774912), (950, (v % 4)), (952, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (957, (v / 4 % 2)), (959, (v / 2 % 2)), (970, (ind (more (a v) = true))), (971, dn), (972, dc), (973, sl), (1052, ((v % 2) + 1)), (1053, (ownRow k t.1 a v)), (1054, (firstCol k t.1 a v)), (1064, r), (1106, (q1.col 31)), (1117, (((p + l / 32 * 2097152 + 128 * (v % 4)) % 4294967296))), (1118, (q1.col 30)), (1119, (q1.col 29)), (1120, (q1.col 28)), (1121, (q1.col 27)), (1122, (q1.col 26)), (1123, (q1.col 25)), (1124, (q1.col 24)), (1125, (q1.col 23)), (1126, (q1.col 22)), (1127, (q1.col 21)), (1128, (q1.col 20)), (1129, (q1.col 19)), (1130, (q1.col 18)), (1131, (q1.col 17)), (1132, (q1.col 16)), (1133, (q1.col 15)), (1134, (q1.col 14)), (1135, (q1.col 13)), (1136, (q1.col 12)), (1137, (q1.col 11)), (1138, (q1.col 10)), (1139, (q1.col 9)), (1140, (q1.col 8)), (1141, (q1.col 7)), (1142, (q1.col 6)), (1143, (q1.col 5)), (1144, (q1.col 4)), (1145, (q1.col 3)), (1146, (q1.col 2)), (1147, (q1.col 1)), (1148, (q1.col 0))] F) :
    Go k d t a (n + 39) 1355 m 2 q [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (241, (slice k t.1 a v)), (242, 0), (300, (field k 1968 4)), (934, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (937, l), (938, l), (939, (((p + l / 32 * 2097152) % 4294967296))), (944, (adr (rk k t.1) (4 * l))), (949, 4398046774912), (950, (v % 4)), (952, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (957, (v / 4 % 2)), (959, (v / 2 % 2)), (970, (ind (more (a v) = true))), (971, dn), (972, dc), (973, sl), (1052, ((v % 2) + 1)), (1053, (ownRow k t.1 a v)), (1054, (firstCol k t.1 a v)), (1063, u), (1064, r)] (⟨(v + 1), 0, 1357, m, .colOne 0, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hfr : (ownRow k t.1 a v) % 128 = 0 ∧ (ownRow k t.1 a v) < 4294967296 := own_row
  have hfc : (firstCol k t.1 a v) % 128 = 0 ∧ (firstCol k t.1 a v) < 4294967296 := first_col
  have hz := h.sizes
  refine Go.alu (pc := 1355) (ns := [(field k 1304 1), 0]) (w := 0) h rfl rfl rfl rfl rfl (by rw [h1]; rfl) ?_
  refine Go.past (pc := 1356) h rfl rfl rfl rfl ?_
  refine Go.colOne (pc := 1357) h rfl rfl rfl (by omega) (dV rfl h.scaleTop.2 rfl) (.inl (oneCol h1)) fun e1357 =>  ?_
  refine Go.jump (pc := 1358) h rfl rfl ?_
  refine Go.alu (pc := 1372) (ns := [(field k 1304 1), 0]) (w := 1) h rfl rfl rfl rfl rfl (by rw [h1]; rfl) ?_
  refine Go.alu (pc := 1373) (ns := [(v % 4), 7]) (w := (128 * (v % 4))) h rfl rfl rfl rfl rfl ((a_shl (P := 128) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1374) (ns := [(((p + l / 32 * 2097152) % 4294967296)), (128 * (v % 4))]) (w := (((p + l / 32 * 2097152 + 128 * (v % 4)) % 4294967296))) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1375) (ns := [e1357]) (w := e1357) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1376) (ns := [e1357]) (w := e1357) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1377) (ns := [e1357]) (w := e1357) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1378) (ns := [e1357]) (w := e1357) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1379) (ns := [e1357]) (w := e1357) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1380) (ns := [e1357]) (w := e1357) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1381) (ns := [e1357]) (w := e1357) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1382) (ns := [e1357]) (w := e1357) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1383) (ns := [e1357]) (w := e1357) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1384) (ns := [e1357]) (w := e1357) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1385) (ns := [e1357]) (w := e1357) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1386) (ns := [e1357]) (w := e1357) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1387) (ns := [e1357]) (w := e1357) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1388) (ns := [e1357]) (w := e1357) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1389) (ns := [e1357]) (w := e1357) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1390) (ns := [e1357]) (w := e1357) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1391) (ns := [e1357]) (w := e1357) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (241, (slice k t.1 a v)), (242, 0), (300, (field k 1968 4)), (934, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (937, l), (938, l), (939, (((p + l / 32 * 2097152) % 4294967296))), (944, (adr (rk k t.1) (4 * l))), (949, 4398046774912), (950, (v % 4)), (952, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (957, (v / 4 % 2)), (959, (v / 2 % 2)), (970, (ind (more (a v) = true))), (971, dn), (972, dc), (973, sl), (1052, ((v % 2) + 1)), (1053, (ownRow k t.1 a v)), (1054, (firstCol k t.1 a v)), (1064, r), (1106, e1357), (1115, 1), (1117, (((p + l / 32 * 2097152 + 128 * (v % 4)) % 4294967296))), (1118, e1357), (1119, e1357), (1120, e1357), (1121, e1357), (1122, e1357), (1123, e1357), (1124, e1357), (1125, e1357), (1126, e1357), (1127, e1357), (1128, e1357), (1129, e1357), (1130, e1357), (1131, e1357), (1132, e1357), (1133, e1357), (1134, e1357)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 1392) (ns := [e1357]) (w := e1357) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1393) (ns := [e1357]) (w := e1357) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1394) (ns := [e1357]) (w := e1357) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1395) (ns := [e1357]) (w := e1357) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1396) (ns := [e1357]) (w := e1357) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1397) (ns := [e1357]) (w := e1357) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1398) (ns := [e1357]) (w := e1357) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1399) (ns := [e1357]) (w := e1357) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1400) (ns := [e1357]) (w := e1357) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1401) (ns := [e1357]) (w := e1357) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1402) (ns := [e1357]) (w := e1357) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1403) (ns := [e1357]) (w := e1357) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1404) (ns := [e1357]) (w := e1357) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1405) (ns := [e1357]) (w := e1357) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1406) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (241, (slice k t.1 a v)), (242, 0), (300, (field k 1968 4)), (934, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (937, l), (938, l), (939, (((p + l / 32 * 2097152) % 4294967296))), (944, (adr (rk k t.1) (4 * l))), (949, 4398046774912), (950, (v % 4)), (952, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (957, (v / 4 % 2)), (959, (v / 2 % 2)), (970, (ind (more (a v) = true))), (971, dn), (972, dc), (973, sl), (1052, ((v % 2) + 1)), (1053, (ownRow k t.1 a v)), (1054, (firstCol k t.1 a v)), (1064, r), (1106, e1357), (1117, (((p + l / 32 * 2097152 + 128 * (v % 4)) % 4294967296))), (1118, e1357), (1119, e1357), (1120, e1357), (1121, e1357), (1122, e1357), (1123, e1357), (1124, e1357), (1125, e1357), (1126, e1357), (1127, e1357), (1128, e1357), (1129, e1357), (1130, e1357), (1131, e1357), (1132, e1357), (1133, e1357), (1134, e1357), (1135, e1357), (1136, e1357), (1137, e1357), (1138, e1357), (1139, e1357), (1140, e1357), (1141, e1357), (1142, e1357), (1143, e1357), (1144, e1357), (1145, e1357), (1146, e1357), (1147, e1357), (1148, e1357)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine cont _ ?_ ?_ <;> rfl

theorem sto_col_in (h : Setup k d) {v l p dn dc sl r u : Nat} (hl : l < 128) (h1 : field k 1304 1 = 1) (hL : (Low (ownRow k t.1 a v) (M k) ∧ Low2 l ((N k + (2 ^ 32 - (firstCol k t.1 a v))) % 2 ^ 32))) (hR : Real k a v → (firstCol k t.1 a v) < 2 ^ 31 ∧ (ownRow k t.1 a v) < 2 ^ 31) (hu : ((firstCol k t.1 a v) < 2 ^ 31 → u = (Arr.weightScale.addr k + 4 * ((firstCol k t.1 a v) + l)) % 2 ^ 64) ∧ u < 2 ^ 64)
    (cont : ∀ q1 : St, q1.ptr = q.ptr → q1.row = q.row → Go k d t a n 1415 (m + 1) 2 q1 [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (241, (slice k t.1 a v)), (242, 0), (300, (field k 1968 4)), (934, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (937, l), (938, l), (939, (((p + l / 32 * 2097152) % 4294967296))), (944, (adr (rk k t.1) (4 * l))), (949, 4398046774912), (950, (v % 4)), (952, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (957, (v / 4 % 2)), (959, (v / 2 % 2)), (970, (ind (more (a v) = true))), (971, dn), (972, dc), (973, sl), (1052, ((v % 2) + 1)), (1053, (ownRow k t.1 a v)), (1054, (firstCol k t.1 a v)), (1064, r), (1106, (q1.col 31)), (1117, (((p + l / 32 * 2097152 + 128 * (v % 4)) % 4294967296))), (1118, (q1.col 30)), (1119, (q1.col 29)), (1120, (q1.col 28)), (1121, (q1.col 27)), (1122, (q1.col 26)), (1123, (q1.col 25)), (1124, (q1.col 24)), (1125, (q1.col 23)), (1126, (q1.col 22)), (1127, (q1.col 21)), (1128, (q1.col 20)), (1129, (q1.col 19)), (1130, (q1.col 18)), (1131, (q1.col 17)), (1132, (q1.col 16)), (1133, (q1.col 15)), (1134, (q1.col 14)), (1135, (q1.col 13)), (1136, (q1.col 12)), (1137, (q1.col 11)), (1138, (q1.col 10)), (1139, (q1.col 9)), (1140, (q1.col 8)), (1141, (q1.col 7)), (1142, (q1.col 6)), (1143, (q1.col 5)), (1144, (q1.col 4)), (1145, (q1.col 3)), (1146, (q1.col 2)), (1147, (q1.col 1)), (1148, (q1.col 0))] F) :
    Go k d t a (n + 59) 1355 m 2 q [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (241, (slice k t.1 a v)), (242, 0), (300, (field k 1968 4)), (934, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (937, l), (938, l), (939, (((p + l / 32 * 2097152) % 4294967296))), (944, (adr (rk k t.1) (4 * l))), (949, 4398046774912), (950, (v % 4)), (952, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (957, (v / 4 % 2)), (959, (v / 2 % 2)), (970, (ind (more (a v) = true))), (971, dn), (972, dc), (973, sl), (1052, ((v % 2) + 1)), (1053, (ownRow k t.1 a v)), (1054, (firstCol k t.1 a v)), (1063, u), (1064, r)] (⟨(v + 1), 0, 1366, m, .colOne ((firstCol k t.1 a v) + l), false⟩ :: ⟨(v + 1), 0, 1367, m, .stage l true, false⟩ :: ⟨(v + 1), 0, 1370, m, .barSync 1 128, false⟩ :: ⟨(v + 1), 0, 1407, (m + 1), .cols 0, false⟩ :: ⟨(v + 1), 0, 1408, (m + 1), .cols 1, false⟩ :: ⟨(v + 1), 0, 1409, (m + 1), .cols 2, false⟩ :: ⟨(v + 1), 0, 1410, (m + 1), .cols 3, false⟩ :: ⟨(v + 1), 0, 1411, (m + 1), .cols 4, false⟩ :: ⟨(v + 1), 0, 1412, (m + 1), .cols 5, false⟩ :: ⟨(v + 1), 0, 1413, (m + 1), .cols 6, false⟩ :: ⟨(v + 1), 0, 1414, (m + 1), .cols 7, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hfr : (ownRow k t.1 a v) % 128 = 0 ∧ (ownRow k t.1 a v) < 4294967296 := own_row
  have hfc : (firstCol k t.1 a v) % 128 = 0 ∧ (firstCol k t.1 a v) < 4294967296 := first_col
  have hz := h.sizes
  refine Go.alu (pc := 1355) (ns := [(field k 1304 1), 0]) (w := 1) h rfl rfl rfl rfl rfl (by rw [h1]; rfl) ?_
  refine Go.taken (pc := 1356) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1359) (ns := [l]) (w := l) h rfl rfl rfl rfl rfl ((a_cvt ..).trans (by omega)) ?_
  refine Go.alu (pc := 1360) (ns := [(M k), (ownRow k t.1 a v)]) (w := (ind (¬Low (ownRow k t.1 a v) (M k)))) h rfl rfl rfl rfl rfl (leLow (by omega) (by omega)) ?_
  refine Go.alu (pc := 1361) (ns := [(N k), (firstCol k t.1 a v)]) (w := ((N k + (2 ^ 32 - (firstCol k t.1 a v))) % 2 ^ 32)) h rfl rfl rfl rfl rfl ((a_sub ..).trans (subWrap (by omega) (by omega))) ?_
  refine Go.alu (pc := 1362) (ns := [l, ((N k + (2 ^ 32 - (firstCol k t.1 a v))) % 2 ^ 32)]) (w := (ind (¬Low2 l ((N k + (2 ^ 32 - (firstCol k t.1 a v))) % 2 ^ 32)))) h rfl rfl rfl rfl rfl (geLow2 hl (by omega)) ?_
  refine Go.alu (pc := 1363) (ns := [(ind (¬Low (ownRow k t.1 a v) (M k))), (ind (¬Low2 l ((N k + (2 ^ 32 - (firstCol k t.1 a v))) % 2 ^ 32)))]) (w := (ind (¬(Low (ownRow k t.1 a v) (M k) ∧ Low2 l ((N k + (2 ^ 32 - (firstCol k t.1 a v))) % 2 ^ 32))))) h rfl rfl rfl rfl rfl orNot ?_
  refine Go.alu (pc := 1364) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1365) h rfl rfl rfl (ind_zero (not_not_intro hL)) ?_
  refine Go.colOne (pc := 1366) h rfl rfl rfl (by omega) (dV rfl hu.2 rfl) (eachCol h h1 (fun hr => (hR hr).1) hu.1 hL.2) fun e1366 =>  ?_
  refine Go.stage (pc := 1367) (c := l) (e := e1366) h rfl rfl rfl (by omega) (dAt (c := 33280) rfl (by omega) (by omega) (by unfold scaleAt; omega)) rfl (fun _ => rfl) hl ?_
  refine Go.alu (pc := 1368) (ns := [1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1369) (ns := [128]) (w := 128) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.barSync (pc := 1370) (id := 1) (c := 128) h rfl rfl rfl (by omega) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1371) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1372) (ns := [(field k 1304 1), 0]) (w := 0) h rfl rfl rfl rfl rfl (by rw [h1]; rfl) ?_
  refine Go.alu (pc := 1373) (ns := [(v % 4), 7]) (w := (128 * (v % 4))) h rfl rfl rfl rfl rfl ((a_shl (P := 128) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1374) (ns := [(((p + l / 32 * 2097152) % 4294967296)), (128 * (v % 4))]) (w := (((p + l / 32 * 2097152 + 128 * (v % 4)) % 4294967296))) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1375) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1376) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1377) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1378) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1379) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1380) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (241, (slice k t.1 a v)), (242, 0), (300, (field k 1968 4)), (934, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (937, l), (938, l), (939, (((p + l / 32 * 2097152) % 4294967296))), (944, (adr (rk k t.1) (4 * l))), (949, 4398046774912), (950, (v % 4)), (952, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (957, (v / 4 % 2)), (959, (v / 2 % 2)), (970, (ind (more (a v) = true))), (971, dn), (972, dc), (973, sl), (1052, ((v % 2) + 1)), (1053, (ownRow k t.1 a v)), (1054, (firstCol k t.1 a v)), (1064, r), (1106, 0), (1115, 0), (1117, (((p + l / 32 * 2097152 + 128 * (v % 4)) % 4294967296))), (1118, 0), (1119, 0), (1120, 0), (1121, 0), (1122, 0), (1123, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 1381) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1382) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1383) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1384) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1385) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1386) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1387) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1388) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1389) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1390) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1391) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1392) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1393) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1394) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1395) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1396) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1397) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1398) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1399) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1400) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1401) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1402) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1403) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1404) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (241, (slice k t.1 a v)), (242, 0), (300, (field k 1968 4)), (934, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (937, l), (938, l), (939, (((p + l / 32 * 2097152) % 4294967296))), (944, (adr (rk k t.1) (4 * l))), (949, 4398046774912), (950, (v % 4)), (952, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (957, (v / 4 % 2)), (959, (v / 2 % 2)), (970, (ind (more (a v) = true))), (971, dn), (972, dc), (973, sl), (1052, ((v % 2) + 1)), (1053, (ownRow k t.1 a v)), (1054, (firstCol k t.1 a v)), (1064, r), (1106, 0), (1115, 0), (1117, (((p + l / 32 * 2097152 + 128 * (v % 4)) % 4294967296))), (1118, 0), (1119, 0), (1120, 0), (1121, 0), (1122, 0), (1123, 0), (1124, 0), (1125, 0), (1126, 0), (1127, 0), (1128, 0), (1129, 0), (1130, 0), (1131, 0), (1132, 0), (1133, 0), (1134, 0), (1135, 0), (1136, 0), (1137, 0), (1138, 0), (1139, 0), (1140, 0), (1141, 0), (1142, 0), (1143, 0), (1144, 0), (1145, 0), (1146, 0), (1147, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 1405) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1406) h rfl rfl rfl rfl ?_
  refine Go.cols4 (pc := 1407) (c := 0) (i' := 0) h rfl rfl rfl (by omega) (scaleOpd rfl) (by decide) rfl fun c14070 c14071 c14072 c14073 =>  ?_
  refine Go.cols4 (pc := 1408) (c := 1) (i' := 1) h rfl rfl rfl (by omega) (scaleOpd rfl) (by decide) rfl fun c14080 c14081 c14082 c14083 =>  ?_
  refine Go.cols4 (pc := 1409) (c := 2) (i' := 2) h rfl rfl rfl (by omega) (scaleOpd rfl) (by decide) rfl fun c14090 c14091 c14092 c14093 =>  ?_
  refine Go.cols4 (pc := 1410) (c := 3) (i' := 3) h rfl rfl rfl (by omega) (scaleOpd rfl) (by decide) rfl fun c14100 c14101 c14102 c14103 =>  ?_
  refine Go.cols4 (pc := 1411) (c := 4) (i' := 4) h rfl rfl rfl (by omega) (scaleOpd rfl) (by decide) rfl fun c14110 c14111 c14112 c14113 =>  ?_
  refine Go.cols4 (pc := 1412) (c := 5) (i' := 5) h rfl rfl rfl (by omega) (scaleOpd rfl) (by decide) rfl fun c14120 c14121 c14122 c14123 =>  ?_
  refine Go.cols4 (pc := 1413) (c := 6) (i' := 6) h rfl rfl rfl (by omega) (scaleOpd rfl) (by decide) rfl fun c14130 c14131 c14132 c14133 =>  ?_
  refine Go.cols4 (pc := 1414) (c := 7) (i' := 7) h rfl rfl rfl (by omega) (scaleOpd rfl) (by decide) rfl fun c14140 c14141 c14142 c14143 =>  ?_
  refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (241, (slice k t.1 a v)), (242, 0), (300, (field k 1968 4)), (934, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (937, l), (938, l), (939, (((p + l / 32 * 2097152) % 4294967296))), (944, (adr (rk k t.1) (4 * l))), (949, 4398046774912), (950, (v % 4)), (952, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (957, (v / 4 % 2)), (959, (v / 2 % 2)), (970, (ind (more (a v) = true))), (971, dn), (972, dc), (973, sl), (1052, ((v % 2) + 1)), (1053, (ownRow k t.1 a v)), (1054, (firstCol k t.1 a v)), (1064, r), (1106, c14143), (1117, (((p + l / 32 * 2097152 + 128 * (v % 4)) % 4294967296))), (1118, c14142), (1119, c14141), (1120, c14140), (1121, c14133), (1122, c14132), (1123, c14131), (1124, c14130), (1125, c14123), (1126, c14122), (1127, c14121), (1128, c14120), (1129, c14113), (1130, c14112), (1131, c14111), (1132, c14110), (1133, c14103), (1134, c14102), (1135, c14101), (1136, c14100), (1137, c14093), (1138, c14092), (1139, c14091), (1140, c14090), (1141, c14083), (1142, c14082), (1143, c14081), (1144, c14080), (1145, c14073), (1146, c14072), (1147, c14071), (1148, c14070)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine cont _ ?_ ?_ <;> rfl

theorem sto_col_out (h : Setup k d) {v l p dn dc sl r u : Nat} (hl : l < 128) (h1 : field k 1304 1 = 1) (hL : ¬(Low (ownRow k t.1 a v) (M k) ∧ Low2 l ((N k + (2 ^ 32 - (firstCol k t.1 a v))) % 2 ^ 32))) (hR : Real k a v → (firstCol k t.1 a v) < 2 ^ 31 ∧ (ownRow k t.1 a v) < 2 ^ 31) (hu : ((firstCol k t.1 a v) < 2 ^ 31 → u = (Arr.weightScale.addr k + 4 * ((firstCol k t.1 a v) + l)) % 2 ^ 64) ∧ u < 2 ^ 64)
    (cont : ∀ q1 : St, q1.ptr = q.ptr → q1.row = q.row → Go k d t a n 1415 (m + 1) 2 q1 [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (241, (slice k t.1 a v)), (242, 0), (300, (field k 1968 4)), (934, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (937, l), (938, l), (939, (((p + l / 32 * 2097152) % 4294967296))), (944, (adr (rk k t.1) (4 * l))), (949, 4398046774912), (950, (v % 4)), (952, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (957, (v / 4 % 2)), (959, (v / 2 % 2)), (970, (ind (more (a v) = true))), (971, dn), (972, dc), (973, sl), (1052, ((v % 2) + 1)), (1053, (ownRow k t.1 a v)), (1054, (firstCol k t.1 a v)), (1064, r), (1106, (q1.col 31)), (1117, (((p + l / 32 * 2097152 + 128 * (v % 4)) % 4294967296))), (1118, (q1.col 30)), (1119, (q1.col 29)), (1120, (q1.col 28)), (1121, (q1.col 27)), (1122, (q1.col 26)), (1123, (q1.col 25)), (1124, (q1.col 24)), (1125, (q1.col 23)), (1126, (q1.col 22)), (1127, (q1.col 21)), (1128, (q1.col 20)), (1129, (q1.col 19)), (1130, (q1.col 18)), (1131, (q1.col 17)), (1132, (q1.col 16)), (1133, (q1.col 15)), (1134, (q1.col 14)), (1135, (q1.col 13)), (1136, (q1.col 12)), (1137, (q1.col 11)), (1138, (q1.col 10)), (1139, (q1.col 9)), (1140, (q1.col 8)), (1141, (q1.col 7)), (1142, (q1.col 6)), (1143, (q1.col 5)), (1144, (q1.col 4)), (1145, (q1.col 3)), (1146, (q1.col 2)), (1147, (q1.col 1)), (1148, (q1.col 0))] F) :
    Go k d t a (n + 58) 1355 m 2 q [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (241, (slice k t.1 a v)), (242, 0), (300, (field k 1968 4)), (934, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (937, l), (938, l), (939, (((p + l / 32 * 2097152) % 4294967296))), (944, (adr (rk k t.1) (4 * l))), (949, 4398046774912), (950, (v % 4)), (952, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (957, (v / 4 % 2)), (959, (v / 2 % 2)), (970, (ind (more (a v) = true))), (971, dn), (972, dc), (973, sl), (1052, ((v % 2) + 1)), (1053, (ownRow k t.1 a v)), (1054, (firstCol k t.1 a v)), (1063, u), (1064, r)] (⟨(v + 1), 0, 1367, m, .stage l false, false⟩ :: ⟨(v + 1), 0, 1370, m, .barSync 1 128, false⟩ :: ⟨(v + 1), 0, 1407, (m + 1), .cols 0, false⟩ :: ⟨(v + 1), 0, 1408, (m + 1), .cols 1, false⟩ :: ⟨(v + 1), 0, 1409, (m + 1), .cols 2, false⟩ :: ⟨(v + 1), 0, 1410, (m + 1), .cols 3, false⟩ :: ⟨(v + 1), 0, 1411, (m + 1), .cols 4, false⟩ :: ⟨(v + 1), 0, 1412, (m + 1), .cols 5, false⟩ :: ⟨(v + 1), 0, 1413, (m + 1), .cols 6, false⟩ :: ⟨(v + 1), 0, 1414, (m + 1), .cols 7, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hfr : (ownRow k t.1 a v) % 128 = 0 ∧ (ownRow k t.1 a v) < 4294967296 := own_row
  have hfc : (firstCol k t.1 a v) % 128 = 0 ∧ (firstCol k t.1 a v) < 4294967296 := first_col
  have hz := h.sizes
  refine Go.alu (pc := 1355) (ns := [(field k 1304 1), 0]) (w := 1) h rfl rfl rfl rfl rfl (by rw [h1]; rfl) ?_
  refine Go.taken (pc := 1356) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1359) (ns := [l]) (w := l) h rfl rfl rfl rfl rfl ((a_cvt ..).trans (by omega)) ?_
  refine Go.alu (pc := 1360) (ns := [(M k), (ownRow k t.1 a v)]) (w := (ind (¬Low (ownRow k t.1 a v) (M k)))) h rfl rfl rfl rfl rfl (leLow (by omega) (by omega)) ?_
  refine Go.alu (pc := 1361) (ns := [(N k), (firstCol k t.1 a v)]) (w := ((N k + (2 ^ 32 - (firstCol k t.1 a v))) % 2 ^ 32)) h rfl rfl rfl rfl rfl ((a_sub ..).trans (subWrap (by omega) (by omega))) ?_
  refine Go.alu (pc := 1362) (ns := [l, ((N k + (2 ^ 32 - (firstCol k t.1 a v))) % 2 ^ 32)]) (w := (ind (¬Low2 l ((N k + (2 ^ 32 - (firstCol k t.1 a v))) % 2 ^ 32)))) h rfl rfl rfl rfl rfl (geLow2 hl (by omega)) ?_
  refine Go.alu (pc := 1363) (ns := [(ind (¬Low (ownRow k t.1 a v) (M k))), (ind (¬Low2 l ((N k + (2 ^ 32 - (firstCol k t.1 a v))) % 2 ^ 32)))]) (w := (ind (¬(Low (ownRow k t.1 a v) (M k) ∧ Low2 l ((N k + (2 ^ 32 - (firstCol k t.1 a v))) % 2 ^ 32))))) h rfl rfl rfl rfl rfl orNot ?_
  refine Go.alu (pc := 1364) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1365) h rfl rfl rfl (ind_ne.2 hL) ?_
  refine Go.stage (pc := 1367) (c := l) (e := 0) h rfl rfl rfl (by omega) (dAt (c := 33280) rfl (by omega) (by omega) (by unfold scaleAt; omega)) rfl nofun hl ?_
  refine Go.alu (pc := 1368) (ns := [1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1369) (ns := [128]) (w := 128) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.barSync (pc := 1370) (id := 1) (c := 128) h rfl rfl rfl (by omega) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1371) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1372) (ns := [(field k 1304 1), 0]) (w := 0) h rfl rfl rfl rfl rfl (by rw [h1]; rfl) ?_
  refine Go.alu (pc := 1373) (ns := [(v % 4), 7]) (w := (128 * (v % 4))) h rfl rfl rfl rfl rfl ((a_shl (P := 128) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1374) (ns := [(((p + l / 32 * 2097152) % 4294967296)), (128 * (v % 4))]) (w := (((p + l / 32 * 2097152 + 128 * (v % 4)) % 4294967296))) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1375) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1376) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1377) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1378) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1379) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1380) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1381) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (241, (slice k t.1 a v)), (242, 0), (300, (field k 1968 4)), (934, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (937, l), (938, l), (939, (((p + l / 32 * 2097152) % 4294967296))), (944, (adr (rk k t.1) (4 * l))), (949, 4398046774912), (950, (v % 4)), (952, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (957, (v / 4 % 2)), (959, (v / 2 % 2)), (970, (ind (more (a v) = true))), (971, dn), (972, dc), (973, sl), (1052, ((v % 2) + 1)), (1053, (ownRow k t.1 a v)), (1054, (firstCol k t.1 a v)), (1064, r), (1106, 0), (1115, 0), (1117, (((p + l / 32 * 2097152 + 128 * (v % 4)) % 4294967296))), (1118, 0), (1119, 0), (1120, 0), (1121, 0), (1122, 0), (1123, 0), (1124, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 1382) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1383) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1384) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1385) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1386) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1387) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1388) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1389) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1390) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1391) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1392) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1393) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1394) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1395) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1396) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1397) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1398) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1399) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1400) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1401) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1402) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1403) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1404) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1405) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (241, (slice k t.1 a v)), (242, 0), (300, (field k 1968 4)), (934, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (937, l), (938, l), (939, (((p + l / 32 * 2097152) % 4294967296))), (944, (adr (rk k t.1) (4 * l))), (949, 4398046774912), (950, (v % 4)), (952, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (957, (v / 4 % 2)), (959, (v / 2 % 2)), (970, (ind (more (a v) = true))), (971, dn), (972, dc), (973, sl), (1052, ((v % 2) + 1)), (1053, (ownRow k t.1 a v)), (1054, (firstCol k t.1 a v)), (1064, r), (1106, 0), (1115, 0), (1117, (((p + l / 32 * 2097152 + 128 * (v % 4)) % 4294967296))), (1118, 0), (1119, 0), (1120, 0), (1121, 0), (1122, 0), (1123, 0), (1124, 0), (1125, 0), (1126, 0), (1127, 0), (1128, 0), (1129, 0), (1130, 0), (1131, 0), (1132, 0), (1133, 0), (1134, 0), (1135, 0), (1136, 0), (1137, 0), (1138, 0), (1139, 0), (1140, 0), (1141, 0), (1142, 0), (1143, 0), (1144, 0), (1145, 0), (1146, 0), (1147, 0), (1148, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.past (pc := 1406) h rfl rfl rfl rfl ?_
  refine Go.cols4 (pc := 1407) (c := 0) (i' := 0) h rfl rfl rfl (by omega) (scaleOpd rfl) (by decide) rfl fun c14070 c14071 c14072 c14073 =>  ?_
  refine Go.cols4 (pc := 1408) (c := 1) (i' := 1) h rfl rfl rfl (by omega) (scaleOpd rfl) (by decide) rfl fun c14080 c14081 c14082 c14083 =>  ?_
  refine Go.cols4 (pc := 1409) (c := 2) (i' := 2) h rfl rfl rfl (by omega) (scaleOpd rfl) (by decide) rfl fun c14090 c14091 c14092 c14093 =>  ?_
  refine Go.cols4 (pc := 1410) (c := 3) (i' := 3) h rfl rfl rfl (by omega) (scaleOpd rfl) (by decide) rfl fun c14100 c14101 c14102 c14103 =>  ?_
  refine Go.cols4 (pc := 1411) (c := 4) (i' := 4) h rfl rfl rfl (by omega) (scaleOpd rfl) (by decide) rfl fun c14110 c14111 c14112 c14113 =>  ?_
  refine Go.cols4 (pc := 1412) (c := 5) (i' := 5) h rfl rfl rfl (by omega) (scaleOpd rfl) (by decide) rfl fun c14120 c14121 c14122 c14123 =>  ?_
  refine Go.cols4 (pc := 1413) (c := 6) (i' := 6) h rfl rfl rfl (by omega) (scaleOpd rfl) (by decide) rfl fun c14130 c14131 c14132 c14133 =>  ?_
  refine Go.cols4 (pc := 1414) (c := 7) (i' := 7) h rfl rfl rfl (by omega) (scaleOpd rfl) (by decide) rfl fun c14140 c14141 c14142 c14143 =>  ?_
  refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (241, (slice k t.1 a v)), (242, 0), (300, (field k 1968 4)), (934, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (937, l), (938, l), (939, (((p + l / 32 * 2097152) % 4294967296))), (944, (adr (rk k t.1) (4 * l))), (949, 4398046774912), (950, (v % 4)), (952, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (957, (v / 4 % 2)), (959, (v / 2 % 2)), (970, (ind (more (a v) = true))), (971, dn), (972, dc), (973, sl), (1052, ((v % 2) + 1)), (1053, (ownRow k t.1 a v)), (1054, (firstCol k t.1 a v)), (1064, r), (1106, c14143), (1117, (((p + l / 32 * 2097152 + 128 * (v % 4)) % 4294967296))), (1118, c14142), (1119, c14141), (1120, c14140), (1121, c14133), (1122, c14132), (1123, c14131), (1124, c14130), (1125, c14123), (1126, c14122), (1127, c14121), (1128, c14120), (1129, c14113), (1130, c14112), (1131, c14111), (1132, c14110), (1133, c14103), (1134, c14102), (1135, c14101), (1136, c14100), (1137, c14093), (1138, c14092), (1139, c14091), (1140, c14090), (1141, c14083), (1142, c14082), (1143, c14081), (1144, c14080), (1145, c14073), (1146, c14072), (1147, c14071), (1148, c14070)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine cont _ ?_ ?_ <;> rfl

end
end Lachesis.Gemm
