import Kernels.GemmListener.StoringBase

/-! # The storing warps: the answer read, the scales loaded

Written by `scripts/storing.py`. -/

namespace Lachesis.GemmListener
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {a : Nat → Nat} {n m : Nat} {q : St} {F : List Entry}

theorem sto_read11 (h : Setup k d) {v l p : Nat} (hl : l < 128) (ht : turned k) (hy : more (a v) = true)
    (cont : Go k d t a n 1232 m 2 q [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (220, (across2 k t.1 a v)), (221, (slice k t.1 a v)), (222, 0), (224, (down2 k t.1 a v)), (281, (field k 1968 4)), (936, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (939, l), (940, l), (941, (((p + l / 32 * 2097152) % 4294967296))), (946, (adr (rk k t.1) (4 * l))), (951, 4398046774912), (952, (v % 4)), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (958, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (959, (v / 4 % 2)), (960, (v % 2)), (961, (v / 2 % 2)), (972, (ind (more (a v) = true))), (973, ((2 * ((bits (a v) 32 16) / 2) + (bits (a v) 0 32) % 2))), (974, ((2 * ((bits (a v) 0 32) / 2) + (bits (a v) 32 16) % 2))), (975, (bits (a v) 48 16))] F) :
    Go k d t a (n + 42) 1138 m 2 q [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (220, (across2 k t.1 a v)), (221, (slice k t.1 a v)), (222, 0), (224, (down2 k t.1 a v)), (281, (field k 1968 4)), (936, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (939, l), (940, l), (941, (((p + l / 32 * 2097152) % 4294967296))), (946, (adr (rk k t.1) (4 * l))), (951, 4398046774912), (952, (v % 4)), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (958, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (959, (v / 4 % 2)), (960, (v % 2)), (961, (v / 2 % 2))] (⟨(v + 1), 0, 1143, m, .wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta, false⟩ :: ⟨(v + 1), 0, 1146, m, .answer (v % 2) v, false⟩ :: ⟨(v + 1), 0, 1155, m, .fence (.proxy (.sp .shared)), false⟩ :: ⟨(v + 1), 0, 1156, m, .fence (.restricted (.sharedCta true)), false⟩ :: ⟨(v + 1), 0, 1160, m, .arrive 0 (backAt (v % 2)) 0 .relaxed .cluster, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ho : field k 1968 4 = 1 := by rw [h.host.order]; simp [ht]
  have hh := h.half
  have hx1 : (bits (a v) 0 32) < 4294967296 := bits_lt; have hx2 : (bits (a v) 32 16) < 65536 := bits_lt
  refine Go.alu (pc := 1138) (ns := [(v % 2), 3]) (w := (8 * (v % 2))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1139) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 1140) (ns := [(adr (rk k t.1) 0), (8 * (v % 2))]) (w := (adr (rk k t.1) (8 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1141) (ns := [(adr (rk k t.1) (8 * (v % 2))), 208]) (w := (adr (rk k t.1) (8 * (v % 2) + 208))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1142) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 1143) (r := (rk k t.1)) (o := (8 * (v % 2) + 208)) (u := (v / 2 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 1144) (ns := [(adr (rk k t.1) (8 * (v % 2))), (8 * (v % 2))]) (w := (adr (rk k t.1) (16 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1145) (ns := [(adr (rk k t.1) (16 * (v % 2))), 352]) (w := (adr (rk k t.1) (16 * (v % 2) + 352))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.answer (pc := 1146) (s := (v % 2)) (c := v) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) (by unfold respAt; omega)) (by omega) ?_
  refine Go.yes (pc := 1147) h rfl rfl rfl ?_
  refine Go.alu (pc := 1148) (ns := [1, 0, (ind (more (a v) = true))]) (w := (ind (more (a v) = true))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.overNot (pc := 1149) h rfl rfl rfl (ind_ne.2 hy) ?_
  refine Go.overNot (pc := 1150) h rfl rfl rfl (ind_ne.2 hy) ?_
  refine Go.overNot (pc := 1151) h rfl rfl rfl (ind_ne.2 hy) ?_
  refine Go.field (pc := 1152) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
  refine Go.field (pc := 1153) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
  refine Go.field (pc := 1154) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
  refine Go.fence (pc := 1155) h rfl rfl rfl (by omega) nofun ?_
  refine Go.fence (pc := 1156) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 1157) (ns := [(adr (rk k t.1) (8 * (v % 2))), 224]) (w := (adr (rk k t.1) (8 * (v % 2) + 224))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1158) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 1159) (r := (rk k t.1)) (o := (8 * (v % 2) + 224)) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 1160) (r := 0) (o := (8 * (v % 2) + 224)) (tx := 0) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v979 =>  ?_
  refine Go.alu (pc := 1161) (ns := [0, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (220, (across2 k t.1 a v)), (221, (slice k t.1 a v)), (222, 0), (224, (down2 k t.1 a v)), (281, (field k 1968 4)), (936, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (939, l), (940, l), (941, (((p + l / 32 * 2097152) % 4294967296))), (946, (adr (rk k t.1) (4 * l))), (951, 4398046774912), (952, (v % 4)), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (958, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (959, (v / 4 % 2)), (960, (v % 2)), (961, (v / 2 % 2)), (972, (ind (more (a v) = true))), (973, (bits (a v) 0 32)), (974, (bits (a v) 32 16)), (975, (bits (a v) 48 16)), (980, 1)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.taken (pc := 1162) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1215) (ns := [(field k 1968 4), 1]) (w := 0) h rfl rfl rfl rfl rfl (by rw [ho]; rfl) ?_
  refine Go.past (pc := 1216) h rfl rfl rfl rfl ?_
  refine Go.known (pc := 1217) (o := 1952) (z := 0) h rfl rfl rfl rfl (by decide) (by decide) hh.2.2.2.2.2 ?_
  refine Go.known4 (pc := 1218) (o := 1936) (z0 := 2147483648) (z1 := 0) (z2 := 2) (z3 := 2147483648) h rfl rfl rfl rfl (by decide) (by decide) hh.2.1 hh.2.2.1 hh.2.2.2.1 hh.2.2.2.2.1 ?_
  refine Go.known (pc := 1219) (o := 1932) (z := 2) h rfl rfl rfl rfl (by decide) (by decide) hh.1 ?_
  refine Go.alu (pc := 1220) (ns := [2, 1]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1221) (ns := [(bits (a v) 0 32), 2147483648]) (w := ((bits (a v) 0 32) / 2)) h rfl rfl rfl rfl rfl (half (by omega)) ?_
  refine Go.alu (pc := 1222) (ns := [((bits (a v) 0 32) / 2), 0]) (w := ((bits (a v) 0 32) / 2)) h rfl rfl rfl rfl rfl ((a_shr_div (P := 1) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1223) (ns := [(bits (a v) 0 32), ((bits (a v) 0 32) / 2), 0]) (w := ((bits (a v) 0 32) / 2)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1224) (ns := [2, 1]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1225) (ns := [(bits (a v) 32 16), 2147483648]) (w := ((bits (a v) 32 16) / 2)) h rfl rfl rfl rfl rfl (half (by omega)) ?_
  refine Go.alu (pc := 1226) (ns := [((bits (a v) 32 16) / 2), 0]) (w := ((bits (a v) 32 16) / 2)) h rfl rfl rfl rfl rfl ((a_shr_div (P := 1) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1227) (ns := [(bits (a v) 32 16), ((bits (a v) 32 16) / 2), 0]) (w := ((bits (a v) 32 16) / 2)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1228) (ns := [((bits (a v) 32 16) / 2), ((bits (a v) 0 32) / 2)]) (w := (ofInt 32 (((bits (a v) 32 16) / 2 : Nat) - ((bits (a v) 0 32) / 2 : Nat) : Int))) h rfl rfl rfl rfl rfl (a_sub ..) ?_
  refine Go.alu (pc := 1229) (ns := [(ofInt 32 (((bits (a v) 32 16) / 2 : Nat) - ((bits (a v) 0 32) / 2 : Nat) : Int)), 2, (bits (a v) 0 32)]) (w := ((2 * ((bits (a v) 32 16) / 2) + (bits (a v) 0 32) % 2))) h rfl rfl rfl rfl rfl (turnd rfl (by omega)) ?_
  refine Go.alu (pc := 1230) (ns := [((bits (a v) 0 32) / 2), ((bits (a v) 32 16) / 2)]) (w := (ofInt 32 (((bits (a v) 0 32) / 2 : Nat) - ((bits (a v) 32 16) / 2 : Nat) : Int))) h rfl rfl rfl rfl rfl (a_sub ..) ?_
  refine Go.alu (pc := 1231) (ns := [(ofInt 32 (((bits (a v) 0 32) / 2 : Nat) - ((bits (a v) 32 16) / 2 : Nat) : Int)), 2, (bits (a v) 32 16)]) (w := ((2 * ((bits (a v) 0 32) / 2) + (bits (a v) 32 16) % 2))) h rfl rfl rfl rfl rfl (turnd rfl (by omega)) ?_
  refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (220, (across2 k t.1 a v)), (221, (slice k t.1 a v)), (222, 0), (224, (down2 k t.1 a v)), (281, (field k 1968 4)), (936, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (939, l), (940, l), (941, (((p + l / 32 * 2097152) % 4294967296))), (946, (adr (rk k t.1) (4 * l))), (951, 4398046774912), (952, (v % 4)), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (958, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (959, (v / 4 % 2)), (960, (v % 2)), (961, (v / 2 % 2)), (972, (ind (more (a v) = true))), (973, ((2 * ((bits (a v) 32 16) / 2) + (bits (a v) 0 32) % 2))), (974, ((2 * ((bits (a v) 0 32) / 2) + (bits (a v) 32 16) % 2))), (975, (bits (a v) 48 16))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem sto_read10 (h : Setup k d) {v l p : Nat} (hl : l < 128) (ht : turned k) (hy : ¬more (a v) = true)
    (cont : Go k d t a n 1232 m 2 q [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (220, (across2 k t.1 a v)), (221, (slice k t.1 a v)), (222, 0), (224, (down2 k t.1 a v)), (281, (field k 1968 4)), (936, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (939, l), (940, l), (941, (((p + l / 32 * 2097152) % 4294967296))), (946, (adr (rk k t.1) (4 * l))), (951, 4398046774912), (952, (v % 4)), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (958, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (959, (v / 4 % 2)), (960, (v % 2)), (961, (v / 2 % 2)), (972, (ind (more (a v) = true))), (973, 0), (974, 0), (975, 0)] F) :
    Go k d t a (n + 42) 1138 m 2 q [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (220, (across2 k t.1 a v)), (221, (slice k t.1 a v)), (222, 0), (224, (down2 k t.1 a v)), (281, (field k 1968 4)), (936, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (939, l), (940, l), (941, (((p + l / 32 * 2097152) % 4294967296))), (946, (adr (rk k t.1) (4 * l))), (951, 4398046774912), (952, (v % 4)), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (958, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (959, (v / 4 % 2)), (960, (v % 2)), (961, (v / 2 % 2))] (⟨(v + 1), 0, 1143, m, .wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta, false⟩ :: ⟨(v + 1), 0, 1146, m, .answer (v % 2) v, false⟩ :: ⟨(v + 1), 0, 1155, m, .fence (.proxy (.sp .shared)), false⟩ :: ⟨(v + 1), 0, 1156, m, .fence (.restricted (.sharedCta true)), false⟩ :: ⟨(v + 1), 0, 1160, m, .arrive 0 (backAt (v % 2)) 0 .relaxed .cluster, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ho : field k 1968 4 = 1 := by rw [h.host.order]; simp [ht]
  have hh := h.half
  have hx1 : (bits (a v) 0 32) < 4294967296 := bits_lt; have hx2 : (bits (a v) 32 16) < 65536 := bits_lt
  refine Go.alu (pc := 1138) (ns := [(v % 2), 3]) (w := (8 * (v % 2))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1139) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 1140) (ns := [(adr (rk k t.1) 0), (8 * (v % 2))]) (w := (adr (rk k t.1) (8 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1141) (ns := [(adr (rk k t.1) (8 * (v % 2))), 208]) (w := (adr (rk k t.1) (8 * (v % 2) + 208))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1142) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 1143) (r := (rk k t.1)) (o := (8 * (v % 2) + 208)) (u := (v / 2 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 1144) (ns := [(adr (rk k t.1) (8 * (v % 2))), (8 * (v % 2))]) (w := (adr (rk k t.1) (16 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1145) (ns := [(adr (rk k t.1) (16 * (v % 2))), 352]) (w := (adr (rk k t.1) (16 * (v % 2) + 352))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.answer (pc := 1146) (s := (v % 2)) (c := v) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) (by unfold respAt; omega)) (by omega) ?_
  refine Go.yes (pc := 1147) h rfl rfl rfl ?_
  refine Go.alu (pc := 1148) (ns := [1, 0, (ind (more (a v) = true))]) (w := (ind (more (a v) = true))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.movNot (pc := 1149) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.movNot (pc := 1150) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.movNot (pc := 1151) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.past (pc := 1152) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.past (pc := 1153) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.past (pc := 1154) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.fence (pc := 1155) h rfl rfl rfl (by omega) nofun ?_
  refine Go.fence (pc := 1156) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 1157) (ns := [(adr (rk k t.1) (8 * (v % 2))), 224]) (w := (adr (rk k t.1) (8 * (v % 2) + 224))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1158) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 1159) (r := (rk k t.1)) (o := (8 * (v % 2) + 224)) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 1160) (r := 0) (o := (8 * (v % 2) + 224)) (tx := 0) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v979 =>  ?_
  refine Go.alu (pc := 1161) (ns := [0, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (220, (across2 k t.1 a v)), (221, (slice k t.1 a v)), (222, 0), (224, (down2 k t.1 a v)), (281, (field k 1968 4)), (936, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (939, l), (940, l), (941, (((p + l / 32 * 2097152) % 4294967296))), (946, (adr (rk k t.1) (4 * l))), (951, 4398046774912), (952, (v % 4)), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (958, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (959, (v / 4 % 2)), (960, (v % 2)), (961, (v / 2 % 2)), (972, (ind (more (a v) = true))), (973, 0), (974, 0), (975, 0), (980, 1)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.taken (pc := 1162) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1215) (ns := [(field k 1968 4), 1]) (w := 0) h rfl rfl rfl rfl rfl (by rw [ho]; rfl) ?_
  refine Go.past (pc := 1216) h rfl rfl rfl rfl ?_
  refine Go.known (pc := 1217) (o := 1952) (z := 0) h rfl rfl rfl rfl (by decide) (by decide) hh.2.2.2.2.2 ?_
  refine Go.known4 (pc := 1218) (o := 1936) (z0 := 2147483648) (z1 := 0) (z2 := 2) (z3 := 2147483648) h rfl rfl rfl rfl (by decide) (by decide) hh.2.1 hh.2.2.1 hh.2.2.2.1 hh.2.2.2.2.1 ?_
  refine Go.known (pc := 1219) (o := 1932) (z := 2) h rfl rfl rfl rfl (by decide) (by decide) hh.1 ?_
  refine Go.alu (pc := 1220) (ns := [2, 1]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1221) (ns := [0, 2147483648]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1222) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1223) (ns := [0, 0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1224) (ns := [2, 1]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1225) (ns := [0, 2147483648]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1226) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1227) (ns := [0, 0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1228) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1229) (ns := [0, 2, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1230) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1231) (ns := [0, 2, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (220, (across2 k t.1 a v)), (221, (slice k t.1 a v)), (222, 0), (224, (down2 k t.1 a v)), (281, (field k 1968 4)), (936, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (939, l), (940, l), (941, (((p + l / 32 * 2097152) % 4294967296))), (946, (adr (rk k t.1) (4 * l))), (951, 4398046774912), (952, (v % 4)), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (958, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (959, (v / 4 % 2)), (960, (v % 2)), (961, (v / 2 % 2)), (972, (ind (more (a v) = true))), (973, 0), (974, 0), (975, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem sto_read01 (h : Setup k d) {v l p : Nat} (hl : l < 128) (ht : ¬turned k) (hy : more (a v) = true)
    (cont : Go k d t a n 1232 m 2 q [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (220, (across2 k t.1 a v)), (221, (slice k t.1 a v)), (222, 0), (224, (down2 k t.1 a v)), (281, (field k 1968 4)), (936, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (939, l), (940, l), (941, (((p + l / 32 * 2097152) % 4294967296))), (946, (adr (rk k t.1) (4 * l))), (951, 4398046774912), (952, (v % 4)), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (958, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (959, (v / 4 % 2)), (960, (v % 2)), (961, (v / 2 % 2)), (972, (ind (more (a v) = true))), (973, (bits (a v) 0 32)), (974, (bits (a v) 32 16)), (975, (bits (a v) 48 16))] F) :
    Go k d t a (n + 27) 1138 m 2 q [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (220, (across2 k t.1 a v)), (221, (slice k t.1 a v)), (222, 0), (224, (down2 k t.1 a v)), (281, (field k 1968 4)), (936, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (939, l), (940, l), (941, (((p + l / 32 * 2097152) % 4294967296))), (946, (adr (rk k t.1) (4 * l))), (951, 4398046774912), (952, (v % 4)), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (958, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (959, (v / 4 % 2)), (960, (v % 2)), (961, (v / 2 % 2))] (⟨(v + 1), 0, 1143, m, .wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta, false⟩ :: ⟨(v + 1), 0, 1146, m, .answer (v % 2) v, false⟩ :: ⟨(v + 1), 0, 1155, m, .fence (.proxy (.sp .shared)), false⟩ :: ⟨(v + 1), 0, 1156, m, .fence (.restricted (.sharedCta true)), false⟩ :: ⟨(v + 1), 0, 1160, m, .arrive 0 (backAt (v % 2)) 0 .relaxed .cluster, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ho : field k 1968 4 = 0 := by rw [h.host.order]; simp [ht]
  have hh := h.half
  have hx1 : (bits (a v) 0 32) < 4294967296 := bits_lt; have hx2 : (bits (a v) 32 16) < 65536 := bits_lt
  refine Go.alu (pc := 1138) (ns := [(v % 2), 3]) (w := (8 * (v % 2))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1139) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 1140) (ns := [(adr (rk k t.1) 0), (8 * (v % 2))]) (w := (adr (rk k t.1) (8 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1141) (ns := [(adr (rk k t.1) (8 * (v % 2))), 208]) (w := (adr (rk k t.1) (8 * (v % 2) + 208))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1142) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 1143) (r := (rk k t.1)) (o := (8 * (v % 2) + 208)) (u := (v / 2 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 1144) (ns := [(adr (rk k t.1) (8 * (v % 2))), (8 * (v % 2))]) (w := (adr (rk k t.1) (16 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1145) (ns := [(adr (rk k t.1) (16 * (v % 2))), 352]) (w := (adr (rk k t.1) (16 * (v % 2) + 352))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.answer (pc := 1146) (s := (v % 2)) (c := v) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) (by unfold respAt; omega)) (by omega) ?_
  refine Go.yes (pc := 1147) h rfl rfl rfl ?_
  refine Go.alu (pc := 1148) (ns := [1, 0, (ind (more (a v) = true))]) (w := (ind (more (a v) = true))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.overNot (pc := 1149) h rfl rfl rfl (ind_ne.2 hy) ?_
  refine Go.overNot (pc := 1150) h rfl rfl rfl (ind_ne.2 hy) ?_
  refine Go.overNot (pc := 1151) h rfl rfl rfl (ind_ne.2 hy) ?_
  refine Go.field (pc := 1152) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
  refine Go.field (pc := 1153) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
  refine Go.field (pc := 1154) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
  refine Go.fence (pc := 1155) h rfl rfl rfl (by omega) nofun ?_
  refine Go.fence (pc := 1156) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 1157) (ns := [(adr (rk k t.1) (8 * (v % 2))), 224]) (w := (adr (rk k t.1) (8 * (v % 2) + 224))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1158) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 1159) (r := (rk k t.1)) (o := (8 * (v % 2) + 224)) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 1160) (r := 0) (o := (8 * (v % 2) + 224)) (tx := 0) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v979 =>  ?_
  refine Go.alu (pc := 1161) (ns := [0, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (220, (across2 k t.1 a v)), (221, (slice k t.1 a v)), (222, 0), (224, (down2 k t.1 a v)), (281, (field k 1968 4)), (936, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (939, l), (940, l), (941, (((p + l / 32 * 2097152) % 4294967296))), (946, (adr (rk k t.1) (4 * l))), (951, 4398046774912), (952, (v % 4)), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (958, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (959, (v / 4 % 2)), (960, (v % 2)), (961, (v / 2 % 2)), (972, (ind (more (a v) = true))), (973, (bits (a v) 0 32)), (974, (bits (a v) 32 16)), (975, (bits (a v) 48 16)), (980, 1)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.taken (pc := 1162) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1215) (ns := [(field k 1968 4), 1]) (w := 1) h rfl rfl rfl rfl rfl (by rw [ho]; rfl) ?_
  refine Go.taken (pc := 1216) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (220, (across2 k t.1 a v)), (221, (slice k t.1 a v)), (222, 0), (224, (down2 k t.1 a v)), (281, (field k 1968 4)), (936, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (939, l), (940, l), (941, (((p + l / 32 * 2097152) % 4294967296))), (946, (adr (rk k t.1) (4 * l))), (951, 4398046774912), (952, (v % 4)), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (958, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (959, (v / 4 % 2)), (960, (v % 2)), (961, (v / 2 % 2)), (972, (ind (more (a v) = true))), (973, (bits (a v) 0 32)), (974, (bits (a v) 32 16)), (975, (bits (a v) 48 16))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem sto_read00 (h : Setup k d) {v l p : Nat} (hl : l < 128) (ht : ¬turned k) (hy : ¬more (a v) = true)
    (cont : Go k d t a n 1232 m 2 q [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (220, (across2 k t.1 a v)), (221, (slice k t.1 a v)), (222, 0), (224, (down2 k t.1 a v)), (281, (field k 1968 4)), (936, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (939, l), (940, l), (941, (((p + l / 32 * 2097152) % 4294967296))), (946, (adr (rk k t.1) (4 * l))), (951, 4398046774912), (952, (v % 4)), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (958, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (959, (v / 4 % 2)), (960, (v % 2)), (961, (v / 2 % 2)), (972, (ind (more (a v) = true))), (973, 0), (974, 0), (975, 0)] F) :
    Go k d t a (n + 27) 1138 m 2 q [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (220, (across2 k t.1 a v)), (221, (slice k t.1 a v)), (222, 0), (224, (down2 k t.1 a v)), (281, (field k 1968 4)), (936, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (939, l), (940, l), (941, (((p + l / 32 * 2097152) % 4294967296))), (946, (adr (rk k t.1) (4 * l))), (951, 4398046774912), (952, (v % 4)), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (958, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (959, (v / 4 % 2)), (960, (v % 2)), (961, (v / 2 % 2))] (⟨(v + 1), 0, 1143, m, .wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta, false⟩ :: ⟨(v + 1), 0, 1146, m, .answer (v % 2) v, false⟩ :: ⟨(v + 1), 0, 1155, m, .fence (.proxy (.sp .shared)), false⟩ :: ⟨(v + 1), 0, 1156, m, .fence (.restricted (.sharedCta true)), false⟩ :: ⟨(v + 1), 0, 1160, m, .arrive 0 (backAt (v % 2)) 0 .relaxed .cluster, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ho : field k 1968 4 = 0 := by rw [h.host.order]; simp [ht]
  have hh := h.half
  have hx1 : (bits (a v) 0 32) < 4294967296 := bits_lt; have hx2 : (bits (a v) 32 16) < 65536 := bits_lt
  refine Go.alu (pc := 1138) (ns := [(v % 2), 3]) (w := (8 * (v % 2))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1139) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 1140) (ns := [(adr (rk k t.1) 0), (8 * (v % 2))]) (w := (adr (rk k t.1) (8 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1141) (ns := [(adr (rk k t.1) (8 * (v % 2))), 208]) (w := (adr (rk k t.1) (8 * (v % 2) + 208))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1142) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 1143) (r := (rk k t.1)) (o := (8 * (v % 2) + 208)) (u := (v / 2 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 1144) (ns := [(adr (rk k t.1) (8 * (v % 2))), (8 * (v % 2))]) (w := (adr (rk k t.1) (16 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1145) (ns := [(adr (rk k t.1) (16 * (v % 2))), 352]) (w := (adr (rk k t.1) (16 * (v % 2) + 352))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.answer (pc := 1146) (s := (v % 2)) (c := v) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) (by unfold respAt; omega)) (by omega) ?_
  refine Go.yes (pc := 1147) h rfl rfl rfl ?_
  refine Go.alu (pc := 1148) (ns := [1, 0, (ind (more (a v) = true))]) (w := (ind (more (a v) = true))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.movNot (pc := 1149) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.movNot (pc := 1150) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.movNot (pc := 1151) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.past (pc := 1152) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.past (pc := 1153) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.past (pc := 1154) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.fence (pc := 1155) h rfl rfl rfl (by omega) nofun ?_
  refine Go.fence (pc := 1156) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 1157) (ns := [(adr (rk k t.1) (8 * (v % 2))), 224]) (w := (adr (rk k t.1) (8 * (v % 2) + 224))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1158) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 1159) (r := (rk k t.1)) (o := (8 * (v % 2) + 224)) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 1160) (r := 0) (o := (8 * (v % 2) + 224)) (tx := 0) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v979 =>  ?_
  refine Go.alu (pc := 1161) (ns := [0, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (220, (across2 k t.1 a v)), (221, (slice k t.1 a v)), (222, 0), (224, (down2 k t.1 a v)), (281, (field k 1968 4)), (936, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (939, l), (940, l), (941, (((p + l / 32 * 2097152) % 4294967296))), (946, (adr (rk k t.1) (4 * l))), (951, 4398046774912), (952, (v % 4)), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (958, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (959, (v / 4 % 2)), (960, (v % 2)), (961, (v / 2 % 2)), (972, (ind (more (a v) = true))), (973, 0), (974, 0), (975, 0), (980, 1)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.taken (pc := 1162) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1215) (ns := [(field k 1968 4), 1]) (w := 1) h rfl rfl rfl rfl rfl (by rw [ho]; rfl) ?_
  refine Go.taken (pc := 1216) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (220, (across2 k t.1 a v)), (221, (slice k t.1 a v)), (222, 0), (224, (down2 k t.1 a v)), (281, (field k 1968 4)), (936, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (939, l), (940, l), (941, (((p + l / 32 * 2097152) % 4294967296))), (946, (adr (rk k t.1) (4 * l))), (951, 4398046774912), (952, (v % 4)), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (958, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (959, (v / 4 % 2)), (960, (v % 2)), (961, (v / 2 % 2)), (972, (ind (more (a v) = true))), (973, 0), (974, 0), (975, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem sto_row_one (h : Setup k d) {v l p dn dc sl : Nat} (hl : l < 128) (h1 : field k 1288 1 = 0) (hR : Real k a v → (firstCol k t.1 a v) < 2 ^ 31 ∧ (ownRow k t.1 a v) < 2 ^ 31)
    (cont : ∀ (q1 : St) (r u : Nat), q1.ptr = q.ptr → (isRow k t.1 a v l = true → r = q1.row) → (((firstCol k t.1 a v) < 2 ^ 31 → u = (Arr.weightScale.addr k + 4 * ((firstCol k t.1 a v) + l)) % 2 ^ 64) ∧ u < 2 ^ 64) → Go k d t a n 1354 m 2 q1 [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (221, (slice k t.1 a v)), (222, 0), (281, (field k 1968 4)), (936, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (939, l), (940, l), (941, (((p + l / 32 * 2097152) % 4294967296))), (946, (adr (rk k t.1) (4 * l))), (951, 4398046774912), (952, (v % 4)), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (958, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (959, (v / 4 % 2)), (961, (v / 2 % 2)), (972, (ind (more (a v) = true))), (973, dn), (974, dc), (975, sl), (1054, ((v % 2) + 1)), (1055, (ownRow k t.1 a v)), (1056, (firstCol k t.1 a v)), (1065, u), (1066, r)] F) :
    Go k d t a (n + 17) 1232 m 2 q [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (220, (across2 k t.1 a v)), (221, (slice k t.1 a v)), (222, 0), (224, (down2 k t.1 a v)), (281, (field k 1968 4)), (936, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (939, l), (940, l), (941, (((p + l / 32 * 2097152) % 4294967296))), (946, (adr (rk k t.1) (4 * l))), (951, 4398046774912), (952, (v % 4)), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (958, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (959, (v / 4 % 2)), (960, (v % 2)), (961, (v / 2 % 2)), (972, (ind (more (a v) = true))), (973, dn), (974, dc), (975, sl)] (⟨(v + 1), 0, 1247, m, .row 0, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hfr : (ownRow k t.1 a v) % 128 = 0 ∧ (ownRow k t.1 a v) < 4294967296 := own_row
  have hfc : (firstCol k t.1 a v) % 128 = 0 ∧ (firstCol k t.1 a v) < 4294967296 := first_col
  have hz := h.sizes
  refine Go.alu (pc := 1232) (ns := [(field k 1288 1), 0]) (w := 0) h rfl rfl rfl rfl rfl (by rw [h1]; rfl) ?_
  refine Go.alu (pc := 1233) (ns := [l]) (w := l) h rfl rfl rfl rfl rfl ((a_cvt ..).trans (by omega)) ?_
  refine Go.alu (pc := 1234) (ns := [(v % 2), 1]) (w := ((v % 2) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1235) (ns := [(down2 k t.1 a v), 7]) (w := (ownRow k t.1 a v)) h rfl rfl rfl rfl rfl ((a_shl (P := 128) (by decide)).trans rfl) ?_
  refine Go.alu (pc := 1236) (ns := [(across2 k t.1 a v), 7]) (w := (firstCol k t.1 a v)) h rfl rfl rfl rfl rfl ((a_shl (P := 128) (by decide)).trans rfl) ?_
  refine Go.any (pc := 1237) (ns := [(ownRow k t.1 a v)]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v1057 e1057 =>  ?_
  refine Go.any (pc := 1238) (ns := [v1057, l]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v1058 e1058 =>  ?_
  refine Go.any (pc := 1239) (ns := [v1058, 2]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v1059 e1059 =>  ?_
  refine Go.any (pc := 1240) (ns := [(Arr.tokenScale.addr k), v1059]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v1060 e1060 =>  ?_
  refine Go.alu (pc := 1241) (ns := [(ownRow k t.1 a v), l]) (w := ((ownRow k t.1 a v) + l)) h rfl rfl rfl rfl rfl (below (j := 7) (by omega) hl rfl (by omega)) ?_
  refine Go.any (pc := 1242) (ns := [(firstCol k t.1 a v)]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v1062 e1062 =>  ?_
  refine Go.any (pc := 1243) (ns := [v1062, l]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v1063 e1063 =>  ?_
  refine Go.any (pc := 1244) (ns := [v1063, 2]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v1064 e1064 =>  ?_
  refine Go.any (pc := 1245) (ns := [(Arr.weightScale.addr k), v1064]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v1065 e1065 =>  ?_
  refine Go.past (pc := 1246) h rfl rfl rfl rfl ?_
  refine Go.row (pc := 1247) h rfl rfl rfl (by omega) (dV rfl h.scaleTop.1 rfl) (.inl (oneRow h1)) fun e1247 =>  ?_
  refine Go.jump (pc := 1248) h rfl rfl ?_
  refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (221, (slice k t.1 a v)), (222, 0), (281, (field k 1968 4)), (936, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (939, l), (940, l), (941, (((p + l / 32 * 2097152) % 4294967296))), (946, (adr (rk k t.1) (4 * l))), (951, 4398046774912), (952, (v % 4)), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (958, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (959, (v / 4 % 2)), (961, (v / 2 % 2)), (972, (ind (more (a v) = true))), (973, dn), (974, dc), (975, sl), (1054, ((v % 2) + 1)), (1055, (ownRow k t.1 a v)), (1056, (firstCol k t.1 a v)), (1065, v1065), (1066, e1247)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont { q with row := e1247 } e1247 _ rfl (fun _ => rfl) ⟨scaleAddr e1062 e1063 e1064 e1065 (by omega) hl, add64_lt e1065⟩

theorem sto_row_low (h : Setup k d) {v l p dn dc sl : Nat} (hl : l < 128) (h1 : field k 1288 1 = 1) (hL : Low ((ownRow k t.1 a v) + l) (M k)) (hR : Real k a v → (firstCol k t.1 a v) < 2 ^ 31 ∧ (ownRow k t.1 a v) < 2 ^ 31)
    (cont : ∀ (q1 : St) (r u : Nat), q1.ptr = q.ptr → (isRow k t.1 a v l = true → r = q1.row) → (((firstCol k t.1 a v) < 2 ^ 31 → u = (Arr.weightScale.addr k + 4 * ((firstCol k t.1 a v) + l)) % 2 ^ 64) ∧ u < 2 ^ 64) → Go k d t a n 1354 m 2 q1 [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (221, (slice k t.1 a v)), (222, 0), (281, (field k 1968 4)), (936, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (939, l), (940, l), (941, (((p + l / 32 * 2097152) % 4294967296))), (946, (adr (rk k t.1) (4 * l))), (951, 4398046774912), (952, (v % 4)), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (958, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (959, (v / 4 % 2)), (961, (v / 2 % 2)), (972, (ind (more (a v) = true))), (973, dn), (974, dc), (975, sl), (1054, ((v % 2) + 1)), (1055, (ownRow k t.1 a v)), (1056, (firstCol k t.1 a v)), (1065, u), (1066, r)] F) :
    Go k d t a (n + 120) 1232 m 2 q [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (220, (across2 k t.1 a v)), (221, (slice k t.1 a v)), (222, 0), (224, (down2 k t.1 a v)), (281, (field k 1968 4)), (936, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (939, l), (940, l), (941, (((p + l / 32 * 2097152) % 4294967296))), (946, (adr (rk k t.1) (4 * l))), (951, 4398046774912), (952, (v % 4)), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (958, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (959, (v / 4 % 2)), (960, (v % 2)), (961, (v / 2 % 2)), (972, (ind (more (a v) = true))), (973, dn), (974, dc), (975, sl)] (⟨(v + 1), 0, 1353, m, .row ((ownRow k t.1 a v) + l), false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hfr : (ownRow k t.1 a v) % 128 = 0 ∧ (ownRow k t.1 a v) < 4294967296 := own_row
  have hfc : (firstCol k t.1 a v) % 128 = 0 ∧ (firstCol k t.1 a v) < 4294967296 := first_col
  have hz := h.sizes
  refine Go.alu (pc := 1232) (ns := [(field k 1288 1), 0]) (w := 1) h rfl rfl rfl rfl rfl (by rw [h1]; rfl) ?_
  refine Go.alu (pc := 1233) (ns := [l]) (w := l) h rfl rfl rfl rfl rfl ((a_cvt ..).trans (by omega)) ?_
  refine Go.alu (pc := 1234) (ns := [(v % 2), 1]) (w := ((v % 2) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1235) (ns := [(down2 k t.1 a v), 7]) (w := (ownRow k t.1 a v)) h rfl rfl rfl rfl rfl ((a_shl (P := 128) (by decide)).trans rfl) ?_
  refine Go.alu (pc := 1236) (ns := [(across2 k t.1 a v), 7]) (w := (firstCol k t.1 a v)) h rfl rfl rfl rfl rfl ((a_shl (P := 128) (by decide)).trans rfl) ?_
  refine Go.any (pc := 1237) (ns := [(ownRow k t.1 a v)]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v1057 e1057 =>  ?_
  refine Go.any (pc := 1238) (ns := [v1057, l]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v1058 e1058 =>  ?_
  refine Go.any (pc := 1239) (ns := [v1058, 2]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v1059 e1059 =>  ?_
  refine Go.any (pc := 1240) (ns := [(Arr.tokenScale.addr k), v1059]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v1060 e1060 =>  ?_
  refine Go.alu (pc := 1241) (ns := [(ownRow k t.1 a v), l]) (w := ((ownRow k t.1 a v) + l)) h rfl rfl rfl rfl rfl (below (j := 7) (by omega) hl rfl (by omega)) ?_
  refine Go.any (pc := 1242) (ns := [(firstCol k t.1 a v)]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v1062 e1062 =>  ?_
  refine Go.any (pc := 1243) (ns := [v1062, l]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v1063 e1063 =>  ?_
  refine Go.any (pc := 1244) (ns := [v1063, 2]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v1064 e1064 =>  ?_
  refine Go.any (pc := 1245) (ns := [(Arr.weightScale.addr k), v1064]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v1065 e1065 =>  ?_
  refine Go.taken (pc := 1246) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1249) (ns := [((ownRow k t.1 a v) + l), (M k)]) (w := (ind (¬Low ((ownRow k t.1 a v) + l) (M k)))) h rfl rfl rfl rfl rfl (geLow (by omega) (by omega)) ?_
  refine Go.alu (pc := 1250) (ns := [((ownRow k t.1 a v) + l), (M k)]) (w := (ind (Low ((ownRow k t.1 a v) + l) (M k)))) h rfl rfl rfl rfl rfl (ltLow (by omega) (by omega)) ?_
  refine Go.alu (pc := 1251) (ns := [65534, 0, (ind (Low ((ownRow k t.1 a v) + l) (M k)))]) (w := 65534) h rfl rfl rfl rfl rfl (selInd (ite_eq_left hL).symm) ?_
  refine Go.alu (pc := 1252) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1253) h rfl rfl rfl (ind_zero (not_not_intro hL)) ?_
  refine Go.scale (pc := 1254) h rfl rfl (dV rfl (add64_lt e1060) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1057 e1058 e1059 e1060 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1254 =>  ?_
  refine Go.alu (pc := 1255) (ns := [65534, 2]) (w := 2) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1256) (ns := [2, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1257) h rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (221, (slice k t.1 a v)), (222, 0), (281, (field k 1968 4)), (936, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (939, l), (940, l), (941, (((p + l / 32 * 2097152) % 4294967296))), (946, (adr (rk k t.1) (4 * l))), (951, 4398046774912), (952, (v % 4)), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (958, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (959, (v / 4 % 2)), (961, (v / 2 % 2)), (972, (ind (more (a v) = true))), (973, dn), (974, dc), (975, sl), (1054, ((v % 2) + 1)), (1055, (ownRow k t.1 a v)), (1056, (firstCol k t.1 a v)), (1060, v1060), (1061, ((ownRow k t.1 a v) + l)), (1065, v1065), (1069, 65534), (1070, 2)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.scale (pc := 1258) h rfl rfl (dV rfl (add64_lt e1060) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1057 e1058 e1059 e1060 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1258 =>  ?_
  refine Go.alu (pc := 1259) (ns := [65534, 4]) (w := 4) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1260) (ns := [4, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1261) h rfl rfl rfl rfl ?_
  refine Go.scale (pc := 1262) h rfl rfl (dV rfl (add64_lt e1060) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1057 e1058 e1059 e1060 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1262 =>  ?_
  refine Go.alu (pc := 1263) (ns := [65534, 8]) (w := 8) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1264) (ns := [8, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1265) h rfl rfl rfl rfl ?_
  refine Go.scale (pc := 1266) h rfl rfl (dV rfl (add64_lt e1060) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1057 e1058 e1059 e1060 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1266 =>  ?_
  refine Go.alu (pc := 1267) (ns := [65534, 16]) (w := 16) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1268) (ns := [16, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1269) h rfl rfl rfl rfl ?_
  refine Go.scale (pc := 1270) h rfl rfl (dV rfl (add64_lt e1060) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1057 e1058 e1059 e1060 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1270 =>  ?_
  refine Go.alu (pc := 1271) (ns := [65534, 32]) (w := 32) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1272) (ns := [32, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1273) h rfl rfl rfl rfl ?_
  refine Go.scale (pc := 1274) h rfl rfl (dV rfl (add64_lt e1060) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1057 e1058 e1059 e1060 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1274 =>  ?_
  refine Go.alu (pc := 1275) (ns := [65534, 64]) (w := 64) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1276) (ns := [64, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1277) h rfl rfl rfl rfl ?_
  refine Go.scale (pc := 1278) h rfl rfl (dV rfl (add64_lt e1060) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1057 e1058 e1059 e1060 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1278 =>  ?_
  refine Go.alu (pc := 1279) (ns := [((ownRow k t.1 a v) + l), (M k)]) (w := (ind (¬Low ((ownRow k t.1 a v) + l) (M k)))) h rfl rfl rfl rfl rfl (geLow (by omega) (by omega)) ?_
  refine Go.past (pc := 1280) h rfl rfl rfl (ind_zero (not_not_intro hL)) ?_
  refine Go.scale (pc := 1281) h rfl rfl (dV rfl (add64_lt e1060) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1057 e1058 e1059 e1060 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1281 =>  ?_
  refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (221, (slice k t.1 a v)), (222, 0), (281, (field k 1968 4)), (936, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (939, l), (940, l), (941, (((p + l / 32 * 2097152) % 4294967296))), (946, (adr (rk k t.1) (4 * l))), (951, 4398046774912), (952, (v % 4)), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (958, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (959, (v / 4 % 2)), (961, (v / 2 % 2)), (972, (ind (more (a v) = true))), (973, dn), (974, dc), (975, sl), (1054, ((v % 2) + 1)), (1055, (ownRow k t.1 a v)), (1056, (firstCol k t.1 a v)), (1060, v1060), (1061, ((ownRow k t.1 a v) + l)), (1065, v1065), (1066, e1281), (1070, 2), (1072, 4), (1074, 8), (1076, 16), (1078, 32), (1080, 64)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 1282) (ns := [((ownRow k t.1 a v) + l), (M k)]) (w := (ind (¬Low ((ownRow k t.1 a v) + l) (M k)))) h rfl rfl rfl rfl rfl (geLow (by omega) (by omega)) ?_
  refine Go.past (pc := 1283) h rfl rfl rfl (ind_zero (not_not_intro hL)) ?_
  refine Go.scale (pc := 1284) h rfl rfl (dV rfl (add64_lt e1060) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1057 e1058 e1059 e1060 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1284 =>  ?_
  refine Go.alu (pc := 1285) (ns := [2, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1286) h rfl rfl rfl rfl ?_
  refine Go.scale (pc := 1287) h rfl rfl (dV rfl (add64_lt e1060) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1057 e1058 e1059 e1060 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1287 =>  ?_
  refine Go.alu (pc := 1288) (ns := [4, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1289) h rfl rfl rfl rfl ?_
  refine Go.scale (pc := 1290) h rfl rfl (dV rfl (add64_lt e1060) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1057 e1058 e1059 e1060 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1290 =>  ?_
  refine Go.alu (pc := 1291) (ns := [8, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1292) h rfl rfl rfl rfl ?_
  refine Go.scale (pc := 1293) h rfl rfl (dV rfl (add64_lt e1060) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1057 e1058 e1059 e1060 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1293 =>  ?_
  refine Go.alu (pc := 1294) (ns := [16, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1295) h rfl rfl rfl rfl ?_
  refine Go.scale (pc := 1296) h rfl rfl (dV rfl (add64_lt e1060) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1057 e1058 e1059 e1060 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1296 =>  ?_
  refine Go.alu (pc := 1297) (ns := [32, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1298) h rfl rfl rfl rfl ?_
  refine Go.scale (pc := 1299) h rfl rfl (dV rfl (add64_lt e1060) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1057 e1058 e1059 e1060 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1299 =>  ?_
  refine Go.alu (pc := 1300) (ns := [64, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1301) h rfl rfl rfl rfl ?_
  refine Go.scale (pc := 1302) h rfl rfl (dV rfl (add64_lt e1060) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1057 e1058 e1059 e1060 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1302 =>  ?_
  refine Go.alu (pc := 1303) (ns := [((ownRow k t.1 a v) + l), (M k)]) (w := (ind (¬Low ((ownRow k t.1 a v) + l) (M k)))) h rfl rfl rfl rfl rfl (geLow (by omega) (by omega)) ?_
  refine Go.past (pc := 1304) h rfl rfl rfl (ind_zero (not_not_intro hL)) ?_
  refine Go.scale (pc := 1305) h rfl rfl (dV rfl (add64_lt e1060) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1057 e1058 e1059 e1060 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1305 =>  ?_
  refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (221, (slice k t.1 a v)), (222, 0), (281, (field k 1968 4)), (936, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (939, l), (940, l), (941, (((p + l / 32 * 2097152) % 4294967296))), (946, (adr (rk k t.1) (4 * l))), (951, 4398046774912), (952, (v % 4)), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (958, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (959, (v / 4 % 2)), (961, (v / 2 % 2)), (972, (ind (more (a v) = true))), (973, dn), (974, dc), (975, sl), (1054, ((v % 2) + 1)), (1055, (ownRow k t.1 a v)), (1056, (firstCol k t.1 a v)), (1060, v1060), (1061, ((ownRow k t.1 a v) + l)), (1065, v1065), (1066, e1305), (1070, 2), (1072, 4), (1074, 8), (1076, 16), (1078, 32), (1080, 64)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 1306) (ns := [((ownRow k t.1 a v) + l), (M k)]) (w := (ind (¬Low ((ownRow k t.1 a v) + l) (M k)))) h rfl rfl rfl rfl rfl (geLow (by omega) (by omega)) ?_
  refine Go.past (pc := 1307) h rfl rfl rfl (ind_zero (not_not_intro hL)) ?_
  refine Go.scale (pc := 1308) h rfl rfl (dV rfl (add64_lt e1060) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1057 e1058 e1059 e1060 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1308 =>  ?_
  refine Go.alu (pc := 1309) (ns := [2, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1310) h rfl rfl rfl rfl ?_
  refine Go.scale (pc := 1311) h rfl rfl (dV rfl (add64_lt e1060) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1057 e1058 e1059 e1060 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1311 =>  ?_
  refine Go.alu (pc := 1312) (ns := [4, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1313) h rfl rfl rfl rfl ?_
  refine Go.scale (pc := 1314) h rfl rfl (dV rfl (add64_lt e1060) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1057 e1058 e1059 e1060 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1314 =>  ?_
  refine Go.alu (pc := 1315) (ns := [8, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1316) h rfl rfl rfl rfl ?_
  refine Go.scale (pc := 1317) h rfl rfl (dV rfl (add64_lt e1060) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1057 e1058 e1059 e1060 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1317 =>  ?_
  refine Go.alu (pc := 1318) (ns := [16, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1319) h rfl rfl rfl rfl ?_
  refine Go.scale (pc := 1320) h rfl rfl (dV rfl (add64_lt e1060) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1057 e1058 e1059 e1060 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1320 =>  ?_
  refine Go.alu (pc := 1321) (ns := [32, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1322) h rfl rfl rfl rfl ?_
  refine Go.scale (pc := 1323) h rfl rfl (dV rfl (add64_lt e1060) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1057 e1058 e1059 e1060 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1323 =>  ?_
  refine Go.alu (pc := 1324) (ns := [64, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1325) h rfl rfl rfl rfl ?_
  refine Go.scale (pc := 1326) h rfl rfl (dV rfl (add64_lt e1060) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1057 e1058 e1059 e1060 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1326 =>  ?_
  refine Go.alu (pc := 1327) (ns := [((ownRow k t.1 a v) + l), (M k)]) (w := (ind (¬Low ((ownRow k t.1 a v) + l) (M k)))) h rfl rfl rfl rfl rfl (geLow (by omega) (by omega)) ?_
  refine Go.past (pc := 1328) h rfl rfl rfl (ind_zero (not_not_intro hL)) ?_
  refine Go.scale (pc := 1329) h rfl rfl (dV rfl (add64_lt e1060) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1057 e1058 e1059 e1060 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1329 =>  ?_
  refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (221, (slice k t.1 a v)), (222, 0), (281, (field k 1968 4)), (936, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (939, l), (940, l), (941, (((p + l / 32 * 2097152) % 4294967296))), (946, (adr (rk k t.1) (4 * l))), (951, 4398046774912), (952, (v % 4)), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (958, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (959, (v / 4 % 2)), (961, (v / 2 % 2)), (972, (ind (more (a v) = true))), (973, dn), (974, dc), (975, sl), (1054, ((v % 2) + 1)), (1055, (ownRow k t.1 a v)), (1056, (firstCol k t.1 a v)), (1060, v1060), (1061, ((ownRow k t.1 a v) + l)), (1065, v1065), (1066, e1329), (1070, 2), (1072, 4), (1074, 8), (1076, 16), (1078, 32), (1080, 64)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 1330) (ns := [((ownRow k t.1 a v) + l), (M k)]) (w := (ind (¬Low ((ownRow k t.1 a v) + l) (M k)))) h rfl rfl rfl rfl rfl (geLow (by omega) (by omega)) ?_
  refine Go.past (pc := 1331) h rfl rfl rfl (ind_zero (not_not_intro hL)) ?_
  refine Go.scale (pc := 1332) h rfl rfl (dV rfl (add64_lt e1060) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1057 e1058 e1059 e1060 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1332 =>  ?_
  refine Go.alu (pc := 1333) (ns := [2, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1334) h rfl rfl rfl rfl ?_
  refine Go.scale (pc := 1335) h rfl rfl (dV rfl (add64_lt e1060) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1057 e1058 e1059 e1060 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1335 =>  ?_
  refine Go.alu (pc := 1336) (ns := [4, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1337) h rfl rfl rfl rfl ?_
  refine Go.scale (pc := 1338) h rfl rfl (dV rfl (add64_lt e1060) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1057 e1058 e1059 e1060 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1338 =>  ?_
  refine Go.alu (pc := 1339) (ns := [8, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1340) h rfl rfl rfl rfl ?_
  refine Go.scale (pc := 1341) h rfl rfl (dV rfl (add64_lt e1060) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1057 e1058 e1059 e1060 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1341 =>  ?_
  refine Go.alu (pc := 1342) (ns := [16, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1343) h rfl rfl rfl rfl ?_
  refine Go.scale (pc := 1344) h rfl rfl (dV rfl (add64_lt e1060) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1057 e1058 e1059 e1060 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1344 =>  ?_
  refine Go.alu (pc := 1345) (ns := [32, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1346) h rfl rfl rfl rfl ?_
  refine Go.scale (pc := 1347) h rfl rfl (dV rfl (add64_lt e1060) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1057 e1058 e1059 e1060 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1347 =>  ?_
  refine Go.alu (pc := 1348) (ns := [64, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1349) h rfl rfl rfl rfl ?_
  refine Go.scale (pc := 1350) h rfl rfl (dV rfl (add64_lt e1060) rfl) ((eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1057 e1058 e1059 e1060 (by omega) hl) hL).imp_left fun h => .inl ⟨_, h⟩) fun e1350 =>  ?_
  refine Go.alu (pc := 1351) (ns := [((ownRow k t.1 a v) + l), (M k)]) (w := (ind (¬Low ((ownRow k t.1 a v) + l) (M k)))) h rfl rfl rfl rfl rfl (geLow (by omega) (by omega)) ?_
  refine Go.past (pc := 1352) h rfl rfl rfl (ind_zero (not_not_intro hL)) ?_
  refine Go.row (pc := 1353) h rfl rfl rfl (by omega) (dV rfl (add64_lt e1060) rfl) (eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1057 e1058 e1059 e1060 (by omega) hl) hL) fun e1353 =>  ?_
  refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (221, (slice k t.1 a v)), (222, 0), (281, (field k 1968 4)), (936, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (939, l), (940, l), (941, (((p + l / 32 * 2097152) % 4294967296))), (946, (adr (rk k t.1) (4 * l))), (951, 4398046774912), (952, (v % 4)), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (958, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (959, (v / 4 % 2)), (961, (v / 2 % 2)), (972, (ind (more (a v) = true))), (973, dn), (974, dc), (975, sl), (1054, ((v % 2) + 1)), (1055, (ownRow k t.1 a v)), (1056, (firstCol k t.1 a v)), (1065, v1065), (1066, e1353)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (221, (slice k t.1 a v)), (222, 0), (281, (field k 1968 4)), (936, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (939, l), (940, l), (941, (((p + l / 32 * 2097152) % 4294967296))), (946, (adr (rk k t.1) (4 * l))), (951, 4398046774912), (952, (v % 4)), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (958, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (959, (v / 4 % 2)), (961, (v / 2 % 2)), (972, (ind (more (a v) = true))), (973, dn), (974, dc), (975, sl), (1054, ((v % 2) + 1)), (1055, (ownRow k t.1 a v)), (1056, (firstCol k t.1 a v)), (1065, v1065), (1066, e1353)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont { q with row := e1353 } e1353 _ rfl (fun _ => rfl) ⟨scaleAddr e1062 e1063 e1064 e1065 (by omega) hl, add64_lt e1065⟩

theorem sto_row_high (h : Setup k d) {v l p dn dc sl : Nat} (hl : l < 128) (h1 : field k 1288 1 = 1) (hL : ¬Low ((ownRow k t.1 a v) + l) (M k)) (hR : Real k a v → (firstCol k t.1 a v) < 2 ^ 31 ∧ (ownRow k t.1 a v) < 2 ^ 31)
    (cont : ∀ (q1 : St) (r u : Nat), q1.ptr = q.ptr → (isRow k t.1 a v l = true → r = q1.row) → (((firstCol k t.1 a v) < 2 ^ 31 → u = (Arr.weightScale.addr k + 4 * ((firstCol k t.1 a v) + l)) % 2 ^ 64) ∧ u < 2 ^ 64) → Go k d t a n 1354 m 2 q1 [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (221, (slice k t.1 a v)), (222, 0), (281, (field k 1968 4)), (936, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (939, l), (940, l), (941, (((p + l / 32 * 2097152) % 4294967296))), (946, (adr (rk k t.1) (4 * l))), (951, 4398046774912), (952, (v % 4)), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (958, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (959, (v / 4 % 2)), (961, (v / 2 % 2)), (972, (ind (more (a v) = true))), (973, dn), (974, dc), (975, sl), (1054, ((v % 2) + 1)), (1055, (ownRow k t.1 a v)), (1056, (firstCol k t.1 a v)), (1065, u), (1066, r)] F) :
    Go k d t a (n + 88) 1232 m 2 q [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (220, (across2 k t.1 a v)), (221, (slice k t.1 a v)), (222, 0), (224, (down2 k t.1 a v)), (281, (field k 1968 4)), (936, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (939, l), (940, l), (941, (((p + l / 32 * 2097152) % 4294967296))), (946, (adr (rk k t.1) (4 * l))), (951, 4398046774912), (952, (v % 4)), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (958, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (959, (v / 4 % 2)), (960, (v % 2)), (961, (v / 2 % 2)), (972, (ind (more (a v) = true))), (973, dn), (974, dc), (975, sl)] F := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hfr : (ownRow k t.1 a v) % 128 = 0 ∧ (ownRow k t.1 a v) < 4294967296 := own_row
  have hfc : (firstCol k t.1 a v) % 128 = 0 ∧ (firstCol k t.1 a v) < 4294967296 := first_col
  have hz := h.sizes
  refine Go.alu (pc := 1232) (ns := [(field k 1288 1), 0]) (w := 1) h rfl rfl rfl rfl rfl (by rw [h1]; rfl) ?_
  refine Go.alu (pc := 1233) (ns := [l]) (w := l) h rfl rfl rfl rfl rfl ((a_cvt ..).trans (by omega)) ?_
  refine Go.alu (pc := 1234) (ns := [(v % 2), 1]) (w := ((v % 2) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1235) (ns := [(down2 k t.1 a v), 7]) (w := (ownRow k t.1 a v)) h rfl rfl rfl rfl rfl ((a_shl (P := 128) (by decide)).trans rfl) ?_
  refine Go.alu (pc := 1236) (ns := [(across2 k t.1 a v), 7]) (w := (firstCol k t.1 a v)) h rfl rfl rfl rfl rfl ((a_shl (P := 128) (by decide)).trans rfl) ?_
  refine Go.any (pc := 1237) (ns := [(ownRow k t.1 a v)]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v1057 e1057 =>  ?_
  refine Go.any (pc := 1238) (ns := [v1057, l]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v1058 e1058 =>  ?_
  refine Go.any (pc := 1239) (ns := [v1058, 2]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v1059 e1059 =>  ?_
  refine Go.any (pc := 1240) (ns := [(Arr.tokenScale.addr k), v1059]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v1060 e1060 =>  ?_
  refine Go.alu (pc := 1241) (ns := [(ownRow k t.1 a v), l]) (w := ((ownRow k t.1 a v) + l)) h rfl rfl rfl rfl rfl (below (j := 7) (by omega) hl rfl (by omega)) ?_
  refine Go.any (pc := 1242) (ns := [(firstCol k t.1 a v)]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v1062 e1062 =>  ?_
  refine Go.any (pc := 1243) (ns := [v1062, l]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v1063 e1063 =>  ?_
  refine Go.any (pc := 1244) (ns := [v1063, 2]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v1064 e1064 =>  ?_
  refine Go.any (pc := 1245) (ns := [(Arr.weightScale.addr k), v1064]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v1065 e1065 =>  ?_
  refine Go.taken (pc := 1246) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1249) (ns := [((ownRow k t.1 a v) + l), (M k)]) (w := (ind (¬Low ((ownRow k t.1 a v) + l) (M k)))) h rfl rfl rfl rfl rfl (geLow (by omega) (by omega)) ?_
  refine Go.alu (pc := 1250) (ns := [((ownRow k t.1 a v) + l), (M k)]) (w := (ind (Low ((ownRow k t.1 a v) + l) (M k)))) h rfl rfl rfl rfl rfl (ltLow (by omega) (by omega)) ?_
  refine Go.alu (pc := 1251) (ns := [65534, 0, (ind (Low ((ownRow k t.1 a v) + l) (M k)))]) (w := 0) h rfl rfl rfl rfl rfl (selInd (ite_eq_right hL).symm) ?_
  refine Go.alu (pc := 1252) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1253) h rfl rfl rfl (ind_ne.2 hL) ?_
  refine Go.alu (pc := 1255) (ns := [0, 2]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1256) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1257) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1259) (ns := [0, 4]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (221, (slice k t.1 a v)), (222, 0), (281, (field k 1968 4)), (936, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (939, l), (940, l), (941, (((p + l / 32 * 2097152) % 4294967296))), (946, (adr (rk k t.1) (4 * l))), (951, 4398046774912), (952, (v % 4)), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (958, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (959, (v / 4 % 2)), (961, (v / 2 % 2)), (972, (ind (more (a v) = true))), (973, dn), (974, dc), (975, sl), (1054, ((v % 2) + 1)), (1055, (ownRow k t.1 a v)), (1056, (firstCol k t.1 a v)), (1060, v1060), (1061, ((ownRow k t.1 a v) + l)), (1065, v1065), (1066, 0), (1069, 0), (1070, 0), (1072, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 1260) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1261) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1263) (ns := [0, 8]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1264) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1265) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1267) (ns := [0, 16]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1268) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1269) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1271) (ns := [0, 32]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1272) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1273) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1275) (ns := [0, 64]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1276) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1277) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1279) (ns := [((ownRow k t.1 a v) + l), (M k)]) (w := (ind (¬Low ((ownRow k t.1 a v) + l) (M k)))) h rfl rfl rfl rfl rfl (geLow (by omega) (by omega)) ?_
  refine Go.taken (pc := 1280) h rfl rfl rfl (ind_ne.2 hL) ?_
  refine Go.alu (pc := 1282) (ns := [((ownRow k t.1 a v) + l), (M k)]) (w := (ind (¬Low ((ownRow k t.1 a v) + l) (M k)))) h rfl rfl rfl rfl rfl (geLow (by omega) (by omega)) ?_
  refine Go.taken (pc := 1283) h rfl rfl rfl (ind_ne.2 hL) ?_
  refine Go.alu (pc := 1285) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1286) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1288) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1289) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1291) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1292) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (221, (slice k t.1 a v)), (222, 0), (281, (field k 1968 4)), (936, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (939, l), (940, l), (941, (((p + l / 32 * 2097152) % 4294967296))), (946, (adr (rk k t.1) (4 * l))), (951, 4398046774912), (952, (v % 4)), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (958, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (959, (v / 4 % 2)), (961, (v / 2 % 2)), (972, (ind (more (a v) = true))), (973, dn), (974, dc), (975, sl), (1054, ((v % 2) + 1)), (1055, (ownRow k t.1 a v)), (1056, (firstCol k t.1 a v)), (1060, v1060), (1061, ((ownRow k t.1 a v) + l)), (1065, v1065), (1066, 0), (1070, 0), (1072, 0), (1074, 0), (1076, 0), (1078, 0), (1080, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 1294) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1295) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1297) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1298) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1300) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1301) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1303) (ns := [((ownRow k t.1 a v) + l), (M k)]) (w := (ind (¬Low ((ownRow k t.1 a v) + l) (M k)))) h rfl rfl rfl rfl rfl (geLow (by omega) (by omega)) ?_
  refine Go.taken (pc := 1304) h rfl rfl rfl (ind_ne.2 hL) ?_
  refine Go.alu (pc := 1306) (ns := [((ownRow k t.1 a v) + l), (M k)]) (w := (ind (¬Low ((ownRow k t.1 a v) + l) (M k)))) h rfl rfl rfl rfl rfl (geLow (by omega) (by omega)) ?_
  refine Go.taken (pc := 1307) h rfl rfl rfl (ind_ne.2 hL) ?_
  refine Go.alu (pc := 1309) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1310) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1312) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1313) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1315) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1316) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1318) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1319) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1321) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1322) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1324) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1325) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1327) (ns := [((ownRow k t.1 a v) + l), (M k)]) (w := (ind (¬Low ((ownRow k t.1 a v) + l) (M k)))) h rfl rfl rfl rfl rfl (geLow (by omega) (by omega)) ?_
  refine Go.taken (pc := 1328) h rfl rfl rfl (ind_ne.2 hL) ?_
  refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (221, (slice k t.1 a v)), (222, 0), (281, (field k 1968 4)), (936, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (939, l), (940, l), (941, (((p + l / 32 * 2097152) % 4294967296))), (946, (adr (rk k t.1) (4 * l))), (951, 4398046774912), (952, (v % 4)), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (958, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (959, (v / 4 % 2)), (961, (v / 2 % 2)), (972, (ind (more (a v) = true))), (973, dn), (974, dc), (975, sl), (1054, ((v % 2) + 1)), (1055, (ownRow k t.1 a v)), (1056, (firstCol k t.1 a v)), (1060, v1060), (1061, ((ownRow k t.1 a v) + l)), (1065, v1065), (1066, 0), (1070, 0), (1072, 0), (1074, 0), (1076, 0), (1078, 0), (1080, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 1330) (ns := [((ownRow k t.1 a v) + l), (M k)]) (w := (ind (¬Low ((ownRow k t.1 a v) + l) (M k)))) h rfl rfl rfl rfl rfl (geLow (by omega) (by omega)) ?_
  refine Go.taken (pc := 1331) h rfl rfl rfl (ind_ne.2 hL) ?_
  refine Go.alu (pc := 1333) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1334) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1336) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1337) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1339) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1340) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1342) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1343) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1345) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1346) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1348) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1349) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1351) (ns := [((ownRow k t.1 a v) + l), (M k)]) (w := (ind (¬Low ((ownRow k t.1 a v) + l) (M k)))) h rfl rfl rfl rfl rfl (geLow (by omega) (by omega)) ?_
  refine Go.taken (pc := 1352) h rfl rfl rfl (ind_ne.2 hL) ?_
  refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (221, (slice k t.1 a v)), (222, 0), (281, (field k 1968 4)), (936, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (939, l), (940, l), (941, (((p + l / 32 * 2097152) % 4294967296))), (946, (adr (rk k t.1) (4 * l))), (951, 4398046774912), (952, (v % 4)), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (958, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (959, (v / 4 % 2)), (961, (v / 2 % 2)), (972, (ind (more (a v) = true))), (973, dn), (974, dc), (975, sl), (1054, ((v % 2) + 1)), (1055, (ownRow k t.1 a v)), (1056, (firstCol k t.1 a v)), (1065, v1065), (1066, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont q 0 _ rfl (fun h2 => absurd (of_decide_eq_true h2 h1) hL) ⟨scaleAddr e1062 e1063 e1064 e1065 (by omega) hl, add64_lt e1065⟩

theorem sto_col_one (h : Setup k d) {v l p dn dc sl r u : Nat} (hl : l < 128) (h1 : field k 1304 1 = 0) (hR : Real k a v → (firstCol k t.1 a v) < 2 ^ 31 ∧ (ownRow k t.1 a v) < 2 ^ 31) (hu : ((firstCol k t.1 a v) < 2 ^ 31 → u = (Arr.weightScale.addr k + 4 * ((firstCol k t.1 a v) + l)) % 2 ^ 64) ∧ u < 2 ^ 64)
    (cont : ∀ q1 : St, q1.ptr = q.ptr → q1.row = q.row → Go k d t a n 1420 m 2 q1 [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (221, (slice k t.1 a v)), (222, 0), (281, (field k 1968 4)), (936, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (939, l), (940, l), (941, (((p + l / 32 * 2097152) % 4294967296))), (946, (adr (rk k t.1) (4 * l))), (951, 4398046774912), (952, (v % 4)), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (958, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (959, (v / 4 % 2)), (961, (v / 2 % 2)), (972, (ind (more (a v) = true))), (973, dn), (974, dc), (975, sl), (1054, ((v % 2) + 1)), (1055, (ownRow k t.1 a v)), (1056, (firstCol k t.1 a v)), (1066, r), (1108, (q1.col 31)), (1120, (adr (rk k t.1) (8 * (v % 4)))), (1121, (adr (rk k t.1) (8 * (v % 4) + 240))), (1125, (((p + l / 32 * 2097152 + 128 * (v % 4)) % 4294967296))), (1126, (q1.col 30)), (1127, (q1.col 29)), (1128, (q1.col 28)), (1129, (q1.col 27)), (1130, (q1.col 26)), (1131, (q1.col 25)), (1132, (q1.col 24)), (1133, (q1.col 23)), (1134, (q1.col 22)), (1135, (q1.col 21)), (1136, (q1.col 20)), (1137, (q1.col 19)), (1138, (q1.col 18)), (1139, (q1.col 17)), (1140, (q1.col 16)), (1141, (q1.col 15)), (1142, (q1.col 14)), (1143, (q1.col 13)), (1144, (q1.col 12)), (1145, (q1.col 11)), (1146, (q1.col 10)), (1147, (q1.col 9)), (1148, (q1.col 8)), (1149, (q1.col 7)), (1150, (q1.col 6)), (1151, (q1.col 5)), (1152, (q1.col 4)), (1153, (q1.col 3)), (1154, (q1.col 2)), (1155, (q1.col 1)), (1156, (q1.col 0))] F) :
    Go k d t a (n + 45) 1354 m 2 q [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (221, (slice k t.1 a v)), (222, 0), (281, (field k 1968 4)), (936, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (939, l), (940, l), (941, (((p + l / 32 * 2097152) % 4294967296))), (946, (adr (rk k t.1) (4 * l))), (951, 4398046774912), (952, (v % 4)), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (958, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (959, (v / 4 % 2)), (961, (v / 2 % 2)), (972, (ind (more (a v) = true))), (973, dn), (974, dc), (975, sl), (1054, ((v % 2) + 1)), (1055, (ownRow k t.1 a v)), (1056, (firstCol k t.1 a v)), (1065, u), (1066, r)] (⟨(v + 1), 0, 1356, m, .colOne 0, false⟩ :: ⟨(v + 1), 0, 1376, m, .query (tfullAt (v % 4)) (odd (v / 4 + 1)) .cta, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hfr : (ownRow k t.1 a v) % 128 = 0 ∧ (ownRow k t.1 a v) < 4294967296 := own_row
  have hfc : (firstCol k t.1 a v) % 128 = 0 ∧ (firstCol k t.1 a v) < 4294967296 := first_col
  have hz := h.sizes
  refine Go.alu (pc := 1354) (ns := [(field k 1304 1), 0]) (w := 0) h rfl rfl rfl rfl rfl (by rw [h1]; rfl) ?_
  refine Go.past (pc := 1355) h rfl rfl rfl rfl ?_
  refine Go.colOne (pc := 1356) h rfl rfl rfl (by omega) (dV rfl h.scaleTop.2 rfl) (.inl (oneCol h1)) fun e1356 =>  ?_
  refine Go.jump (pc := 1357) h rfl rfl ?_
  refine Go.alu (pc := 1371) (ns := [(field k 1304 1), 0]) (w := 1) h rfl rfl rfl rfl rfl (by rw [h1]; rfl) ?_
  refine Go.alu (pc := 1372) (ns := [(v % 4), 3]) (w := (8 * (v % 4))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1373) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 1374) (ns := [(adr (rk k t.1) 0), (8 * (v % 4))]) (w := (adr (rk k t.1) (8 * (v % 4)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1375) (ns := [(adr (rk k t.1) (8 * (v % 4))), 240]) (w := (adr (rk k t.1) (8 * (v % 4) + 240))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.query (pc := 1376) (r := (rk k t.1)) (o := (8 * (v % 4) + 240)) (u := (v / 4 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) fun v1122 =>  ?_
  refine Go.any (pc := 1377) (ns := [1, 0, v1122]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v1123 _ =>  ?_
  refine Go.alu (pc := 1378) (ns := [(v % 4), 7]) (w := (128 * (v % 4))) h rfl rfl rfl rfl rfl ((a_shl (P := 128) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1379) (ns := [(((p + l / 32 * 2097152) % 4294967296)), (128 * (v % 4))]) (w := (((p + l / 32 * 2097152 + 128 * (v % 4)) % 4294967296))) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1380) (ns := [e1356]) (w := e1356) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1381) (ns := [e1356]) (w := e1356) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1382) (ns := [e1356]) (w := e1356) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1383) (ns := [e1356]) (w := e1356) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1384) (ns := [e1356]) (w := e1356) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1385) (ns := [e1356]) (w := e1356) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1386) (ns := [e1356]) (w := e1356) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1387) (ns := [e1356]) (w := e1356) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1388) (ns := [e1356]) (w := e1356) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1389) (ns := [e1356]) (w := e1356) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1390) (ns := [e1356]) (w := e1356) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (221, (slice k t.1 a v)), (222, 0), (281, (field k 1968 4)), (936, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (939, l), (940, l), (941, (((p + l / 32 * 2097152) % 4294967296))), (946, (adr (rk k t.1) (4 * l))), (951, 4398046774912), (952, (v % 4)), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (958, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (959, (v / 4 % 2)), (961, (v / 2 % 2)), (972, (ind (more (a v) = true))), (973, dn), (974, dc), (975, sl), (1054, ((v % 2) + 1)), (1055, (ownRow k t.1 a v)), (1056, (firstCol k t.1 a v)), (1066, r), (1108, e1356), (1117, 1), (1120, (adr (rk k t.1) (8 * (v % 4)))), (1121, (adr (rk k t.1) (8 * (v % 4) + 240))), (1125, (((p + l / 32 * 2097152 + 128 * (v % 4)) % 4294967296))), (1126, e1356), (1127, e1356), (1128, e1356), (1129, e1356), (1130, e1356), (1131, e1356), (1132, e1356), (1133, e1356), (1134, e1356), (1135, e1356), (1136, e1356)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 1391) (ns := [e1356]) (w := e1356) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1392) (ns := [e1356]) (w := e1356) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1393) (ns := [e1356]) (w := e1356) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1394) (ns := [e1356]) (w := e1356) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1395) (ns := [e1356]) (w := e1356) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1396) (ns := [e1356]) (w := e1356) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1397) (ns := [e1356]) (w := e1356) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1398) (ns := [e1356]) (w := e1356) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1399) (ns := [e1356]) (w := e1356) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1400) (ns := [e1356]) (w := e1356) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1401) (ns := [e1356]) (w := e1356) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1402) (ns := [e1356]) (w := e1356) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1403) (ns := [e1356]) (w := e1356) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1404) (ns := [e1356]) (w := e1356) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1405) (ns := [e1356]) (w := e1356) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1406) (ns := [e1356]) (w := e1356) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1407) (ns := [e1356]) (w := e1356) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1408) (ns := [e1356]) (w := e1356) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1409) (ns := [e1356]) (w := e1356) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1410) (ns := [e1356]) (w := e1356) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1411) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (221, (slice k t.1 a v)), (222, 0), (281, (field k 1968 4)), (936, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (939, l), (940, l), (941, (((p + l / 32 * 2097152) % 4294967296))), (946, (adr (rk k t.1) (4 * l))), (951, 4398046774912), (952, (v % 4)), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (958, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (959, (v / 4 % 2)), (961, (v / 2 % 2)), (972, (ind (more (a v) = true))), (973, dn), (974, dc), (975, sl), (1054, ((v % 2) + 1)), (1055, (ownRow k t.1 a v)), (1056, (firstCol k t.1 a v)), (1066, r), (1108, e1356), (1120, (adr (rk k t.1) (8 * (v % 4)))), (1121, (adr (rk k t.1) (8 * (v % 4) + 240))), (1125, (((p + l / 32 * 2097152 + 128 * (v % 4)) % 4294967296))), (1126, e1356), (1127, e1356), (1128, e1356), (1129, e1356), (1130, e1356), (1131, e1356), (1132, e1356), (1133, e1356), (1134, e1356), (1135, e1356), (1136, e1356), (1137, e1356), (1138, e1356), (1139, e1356), (1140, e1356), (1141, e1356), (1142, e1356), (1143, e1356), (1144, e1356), (1145, e1356), (1146, e1356), (1147, e1356), (1148, e1356), (1149, e1356), (1150, e1356), (1151, e1356), (1152, e1356), (1153, e1356), (1154, e1356), (1155, e1356), (1156, e1356)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine cont _ ?_ ?_ <;> rfl

theorem sto_col_in (h : Setup k d) {v l p dn dc sl r u : Nat} (hl : l < 128) (h1 : field k 1304 1 = 1) (hL : (Low (ownRow k t.1 a v) (M k) ∧ Low2 l ((N k + (2 ^ 32 - (firstCol k t.1 a v))) % 2 ^ 32))) (hR : Real k a v → (firstCol k t.1 a v) < 2 ^ 31 ∧ (ownRow k t.1 a v) < 2 ^ 31) (hu : ((firstCol k t.1 a v) < 2 ^ 31 → u = (Arr.weightScale.addr k + 4 * ((firstCol k t.1 a v) + l)) % 2 ^ 64) ∧ u < 2 ^ 64)
    (cont : ∀ q1 : St, q1.ptr = q.ptr → q1.row = q.row → Go k d t a n 1420 (m + 1) 2 q1 [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (221, (slice k t.1 a v)), (222, 0), (281, (field k 1968 4)), (936, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (939, l), (940, l), (941, (((p + l / 32 * 2097152) % 4294967296))), (946, (adr (rk k t.1) (4 * l))), (951, 4398046774912), (952, (v % 4)), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (958, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (959, (v / 4 % 2)), (961, (v / 2 % 2)), (972, (ind (more (a v) = true))), (973, dn), (974, dc), (975, sl), (1054, ((v % 2) + 1)), (1055, (ownRow k t.1 a v)), (1056, (firstCol k t.1 a v)), (1066, r), (1108, (q1.col 31)), (1120, (adr (rk k t.1) (8 * (v % 4)))), (1121, (adr (rk k t.1) (8 * (v % 4) + 240))), (1125, (((p + l / 32 * 2097152 + 128 * (v % 4)) % 4294967296))), (1126, (q1.col 30)), (1127, (q1.col 29)), (1128, (q1.col 28)), (1129, (q1.col 27)), (1130, (q1.col 26)), (1131, (q1.col 25)), (1132, (q1.col 24)), (1133, (q1.col 23)), (1134, (q1.col 22)), (1135, (q1.col 21)), (1136, (q1.col 20)), (1137, (q1.col 19)), (1138, (q1.col 18)), (1139, (q1.col 17)), (1140, (q1.col 16)), (1141, (q1.col 15)), (1142, (q1.col 14)), (1143, (q1.col 13)), (1144, (q1.col 12)), (1145, (q1.col 11)), (1146, (q1.col 10)), (1147, (q1.col 9)), (1148, (q1.col 8)), (1149, (q1.col 7)), (1150, (q1.col 6)), (1151, (q1.col 5)), (1152, (q1.col 4)), (1153, (q1.col 3)), (1154, (q1.col 2)), (1155, (q1.col 1)), (1156, (q1.col 0))] F) :
    Go k d t a (n + 65) 1354 m 2 q [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (221, (slice k t.1 a v)), (222, 0), (281, (field k 1968 4)), (936, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (939, l), (940, l), (941, (((p + l / 32 * 2097152) % 4294967296))), (946, (adr (rk k t.1) (4 * l))), (951, 4398046774912), (952, (v % 4)), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (958, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (959, (v / 4 % 2)), (961, (v / 2 % 2)), (972, (ind (more (a v) = true))), (973, dn), (974, dc), (975, sl), (1054, ((v % 2) + 1)), (1055, (ownRow k t.1 a v)), (1056, (firstCol k t.1 a v)), (1065, u), (1066, r)] (⟨(v + 1), 0, 1365, m, .colOne ((firstCol k t.1 a v) + l), false⟩ :: ⟨(v + 1), 0, 1366, m, .stage l true, false⟩ :: ⟨(v + 1), 0, 1369, m, .barSync 1 128, false⟩ :: ⟨(v + 1), 0, 1376, (m + 1), .query (tfullAt (v % 4)) (odd (v / 4 + 1)) .cta, false⟩ :: ⟨(v + 1), 0, 1412, (m + 1), .cols 0, false⟩ :: ⟨(v + 1), 0, 1413, (m + 1), .cols 1, false⟩ :: ⟨(v + 1), 0, 1414, (m + 1), .cols 2, false⟩ :: ⟨(v + 1), 0, 1415, (m + 1), .cols 3, false⟩ :: ⟨(v + 1), 0, 1416, (m + 1), .cols 4, false⟩ :: ⟨(v + 1), 0, 1417, (m + 1), .cols 5, false⟩ :: ⟨(v + 1), 0, 1418, (m + 1), .cols 6, false⟩ :: ⟨(v + 1), 0, 1419, (m + 1), .cols 7, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hfr : (ownRow k t.1 a v) % 128 = 0 ∧ (ownRow k t.1 a v) < 4294967296 := own_row
  have hfc : (firstCol k t.1 a v) % 128 = 0 ∧ (firstCol k t.1 a v) < 4294967296 := first_col
  have hz := h.sizes
  refine Go.alu (pc := 1354) (ns := [(field k 1304 1), 0]) (w := 1) h rfl rfl rfl rfl rfl (by rw [h1]; rfl) ?_
  refine Go.taken (pc := 1355) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1358) (ns := [l]) (w := l) h rfl rfl rfl rfl rfl ((a_cvt ..).trans (by omega)) ?_
  refine Go.alu (pc := 1359) (ns := [(M k), (ownRow k t.1 a v)]) (w := (ind (¬Low (ownRow k t.1 a v) (M k)))) h rfl rfl rfl rfl rfl (leLow (by omega) (by omega)) ?_
  refine Go.alu (pc := 1360) (ns := [(N k), (firstCol k t.1 a v)]) (w := ((N k + (2 ^ 32 - (firstCol k t.1 a v))) % 2 ^ 32)) h rfl rfl rfl rfl rfl ((a_sub ..).trans (subWrap (by omega) (by omega))) ?_
  refine Go.alu (pc := 1361) (ns := [l, ((N k + (2 ^ 32 - (firstCol k t.1 a v))) % 2 ^ 32)]) (w := (ind (¬Low2 l ((N k + (2 ^ 32 - (firstCol k t.1 a v))) % 2 ^ 32)))) h rfl rfl rfl rfl rfl (geLow2 hl (by omega)) ?_
  refine Go.alu (pc := 1362) (ns := [(ind (¬Low (ownRow k t.1 a v) (M k))), (ind (¬Low2 l ((N k + (2 ^ 32 - (firstCol k t.1 a v))) % 2 ^ 32)))]) (w := (ind (¬(Low (ownRow k t.1 a v) (M k) ∧ Low2 l ((N k + (2 ^ 32 - (firstCol k t.1 a v))) % 2 ^ 32))))) h rfl rfl rfl rfl rfl orNot ?_
  refine Go.alu (pc := 1363) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1364) h rfl rfl rfl (ind_zero (not_not_intro hL)) ?_
  refine Go.colOne (pc := 1365) h rfl rfl rfl (by omega) (dV rfl hu.2 rfl) (eachCol h h1 (fun hr => (hR hr).1) hu.1 hL.2) fun e1365 =>  ?_
  refine Go.stage (pc := 1366) (c := l) (e := e1365) h rfl rfl rfl (by omega) (dAt (c := 33280) rfl (by omega) (by omega) (by unfold scaleAt; omega)) rfl (fun _ => rfl) hl ?_
  refine Go.alu (pc := 1367) (ns := [1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1368) (ns := [128]) (w := 128) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.barSync (pc := 1369) (id := 1) (c := 128) h rfl rfl rfl (by omega) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1370) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1371) (ns := [(field k 1304 1), 0]) (w := 0) h rfl rfl rfl rfl rfl (by rw [h1]; rfl) ?_
  refine Go.alu (pc := 1372) (ns := [(v % 4), 3]) (w := (8 * (v % 4))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1373) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 1374) (ns := [(adr (rk k t.1) 0), (8 * (v % 4))]) (w := (adr (rk k t.1) (8 * (v % 4)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1375) (ns := [(adr (rk k t.1) (8 * (v % 4))), 240]) (w := (adr (rk k t.1) (8 * (v % 4) + 240))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.query (pc := 1376) (r := (rk k t.1)) (o := (8 * (v % 4) + 240)) (u := (v / 4 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) fun v1122 =>  ?_
  refine Go.any (pc := 1377) (ns := [1, 0, v1122]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v1123 _ =>  ?_
  refine Go.alu (pc := 1378) (ns := [(v % 4), 7]) (w := (128 * (v % 4))) h rfl rfl rfl rfl rfl ((a_shl (P := 128) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1379) (ns := [(((p + l / 32 * 2097152) % 4294967296)), (128 * (v % 4))]) (w := (((p + l / 32 * 2097152 + 128 * (v % 4)) % 4294967296))) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (221, (slice k t.1 a v)), (222, 0), (281, (field k 1968 4)), (936, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (939, l), (940, l), (941, (((p + l / 32 * 2097152) % 4294967296))), (946, (adr (rk k t.1) (4 * l))), (951, 4398046774912), (952, (v % 4)), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (958, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (959, (v / 4 % 2)), (961, (v / 2 % 2)), (972, (ind (more (a v) = true))), (973, dn), (974, dc), (975, sl), (1054, ((v % 2) + 1)), (1055, (ownRow k t.1 a v)), (1056, (firstCol k t.1 a v)), (1066, r), (1108, 0), (1117, 0), (1120, (adr (rk k t.1) (8 * (v % 4)))), (1121, (adr (rk k t.1) (8 * (v % 4) + 240))), (1125, (((p + l / 32 * 2097152 + 128 * (v % 4)) % 4294967296)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 1380) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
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
  refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (221, (slice k t.1 a v)), (222, 0), (281, (field k 1968 4)), (936, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (939, l), (940, l), (941, (((p + l / 32 * 2097152) % 4294967296))), (946, (adr (rk k t.1) (4 * l))), (951, 4398046774912), (952, (v % 4)), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (958, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (959, (v / 4 % 2)), (961, (v / 2 % 2)), (972, (ind (more (a v) = true))), (973, dn), (974, dc), (975, sl), (1054, ((v % 2) + 1)), (1055, (ownRow k t.1 a v)), (1056, (firstCol k t.1 a v)), (1066, r), (1108, 0), (1117, 0), (1120, (adr (rk k t.1) (8 * (v % 4)))), (1121, (adr (rk k t.1) (8 * (v % 4) + 240))), (1125, (((p + l / 32 * 2097152 + 128 * (v % 4)) % 4294967296))), (1126, 0), (1127, 0), (1128, 0), (1129, 0), (1130, 0), (1131, 0), (1132, 0), (1133, 0), (1134, 0), (1135, 0), (1136, 0), (1137, 0), (1138, 0), (1139, 0), (1140, 0), (1141, 0), (1142, 0), (1143, 0), (1144, 0), (1145, 0), (1146, 0), (1147, 0), (1148, 0), (1149, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 1404) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1405) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1406) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1407) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1408) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1409) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1410) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1411) h rfl rfl rfl rfl ?_
  refine Go.cols4 (pc := 1412) (c := 0) (i' := 0) h rfl rfl rfl (by omega) (scaleOpd rfl) (by decide) rfl fun c14120 c14121 c14122 c14123 =>  ?_
  refine Go.cols4 (pc := 1413) (c := 1) (i' := 1) h rfl rfl rfl (by omega) (scaleOpd rfl) (by decide) rfl fun c14130 c14131 c14132 c14133 =>  ?_
  refine Go.cols4 (pc := 1414) (c := 2) (i' := 2) h rfl rfl rfl (by omega) (scaleOpd rfl) (by decide) rfl fun c14140 c14141 c14142 c14143 =>  ?_
  refine Go.cols4 (pc := 1415) (c := 3) (i' := 3) h rfl rfl rfl (by omega) (scaleOpd rfl) (by decide) rfl fun c14150 c14151 c14152 c14153 =>  ?_
  refine Go.cols4 (pc := 1416) (c := 4) (i' := 4) h rfl rfl rfl (by omega) (scaleOpd rfl) (by decide) rfl fun c14160 c14161 c14162 c14163 =>  ?_
  refine Go.cols4 (pc := 1417) (c := 5) (i' := 5) h rfl rfl rfl (by omega) (scaleOpd rfl) (by decide) rfl fun c14170 c14171 c14172 c14173 =>  ?_
  refine Go.cols4 (pc := 1418) (c := 6) (i' := 6) h rfl rfl rfl (by omega) (scaleOpd rfl) (by decide) rfl fun c14180 c14181 c14182 c14183 =>  ?_
  refine Go.cols4 (pc := 1419) (c := 7) (i' := 7) h rfl rfl rfl (by omega) (scaleOpd rfl) (by decide) rfl fun c14190 c14191 c14192 c14193 =>  ?_
  refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (221, (slice k t.1 a v)), (222, 0), (281, (field k 1968 4)), (936, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (939, l), (940, l), (941, (((p + l / 32 * 2097152) % 4294967296))), (946, (adr (rk k t.1) (4 * l))), (951, 4398046774912), (952, (v % 4)), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (958, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (959, (v / 4 % 2)), (961, (v / 2 % 2)), (972, (ind (more (a v) = true))), (973, dn), (974, dc), (975, sl), (1054, ((v % 2) + 1)), (1055, (ownRow k t.1 a v)), (1056, (firstCol k t.1 a v)), (1066, r), (1108, c14193), (1120, (adr (rk k t.1) (8 * (v % 4)))), (1121, (adr (rk k t.1) (8 * (v % 4) + 240))), (1125, (((p + l / 32 * 2097152 + 128 * (v % 4)) % 4294967296))), (1126, c14192), (1127, c14191), (1128, c14190), (1129, c14183), (1130, c14182), (1131, c14181), (1132, c14180), (1133, c14173), (1134, c14172), (1135, c14171), (1136, c14170), (1137, c14163), (1138, c14162), (1139, c14161), (1140, c14160), (1141, c14153), (1142, c14152), (1143, c14151), (1144, c14150), (1145, c14143), (1146, c14142), (1147, c14141), (1148, c14140), (1149, c14133), (1150, c14132), (1151, c14131), (1152, c14130), (1153, c14123), (1154, c14122), (1155, c14121), (1156, c14120)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine cont _ ?_ ?_ <;> rfl

theorem sto_col_out (h : Setup k d) {v l p dn dc sl r u : Nat} (hl : l < 128) (h1 : field k 1304 1 = 1) (hL : ¬(Low (ownRow k t.1 a v) (M k) ∧ Low2 l ((N k + (2 ^ 32 - (firstCol k t.1 a v))) % 2 ^ 32))) (hR : Real k a v → (firstCol k t.1 a v) < 2 ^ 31 ∧ (ownRow k t.1 a v) < 2 ^ 31) (hu : ((firstCol k t.1 a v) < 2 ^ 31 → u = (Arr.weightScale.addr k + 4 * ((firstCol k t.1 a v) + l)) % 2 ^ 64) ∧ u < 2 ^ 64)
    (cont : ∀ q1 : St, q1.ptr = q.ptr → q1.row = q.row → Go k d t a n 1420 (m + 1) 2 q1 [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (221, (slice k t.1 a v)), (222, 0), (281, (field k 1968 4)), (936, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (939, l), (940, l), (941, (((p + l / 32 * 2097152) % 4294967296))), (946, (adr (rk k t.1) (4 * l))), (951, 4398046774912), (952, (v % 4)), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (958, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (959, (v / 4 % 2)), (961, (v / 2 % 2)), (972, (ind (more (a v) = true))), (973, dn), (974, dc), (975, sl), (1054, ((v % 2) + 1)), (1055, (ownRow k t.1 a v)), (1056, (firstCol k t.1 a v)), (1066, r), (1108, (q1.col 31)), (1120, (adr (rk k t.1) (8 * (v % 4)))), (1121, (adr (rk k t.1) (8 * (v % 4) + 240))), (1125, (((p + l / 32 * 2097152 + 128 * (v % 4)) % 4294967296))), (1126, (q1.col 30)), (1127, (q1.col 29)), (1128, (q1.col 28)), (1129, (q1.col 27)), (1130, (q1.col 26)), (1131, (q1.col 25)), (1132, (q1.col 24)), (1133, (q1.col 23)), (1134, (q1.col 22)), (1135, (q1.col 21)), (1136, (q1.col 20)), (1137, (q1.col 19)), (1138, (q1.col 18)), (1139, (q1.col 17)), (1140, (q1.col 16)), (1141, (q1.col 15)), (1142, (q1.col 14)), (1143, (q1.col 13)), (1144, (q1.col 12)), (1145, (q1.col 11)), (1146, (q1.col 10)), (1147, (q1.col 9)), (1148, (q1.col 8)), (1149, (q1.col 7)), (1150, (q1.col 6)), (1151, (q1.col 5)), (1152, (q1.col 4)), (1153, (q1.col 3)), (1154, (q1.col 2)), (1155, (q1.col 1)), (1156, (q1.col 0))] F) :
    Go k d t a (n + 64) 1354 m 2 q [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (221, (slice k t.1 a v)), (222, 0), (281, (field k 1968 4)), (936, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (939, l), (940, l), (941, (((p + l / 32 * 2097152) % 4294967296))), (946, (adr (rk k t.1) (4 * l))), (951, 4398046774912), (952, (v % 4)), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (958, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (959, (v / 4 % 2)), (961, (v / 2 % 2)), (972, (ind (more (a v) = true))), (973, dn), (974, dc), (975, sl), (1054, ((v % 2) + 1)), (1055, (ownRow k t.1 a v)), (1056, (firstCol k t.1 a v)), (1065, u), (1066, r)] (⟨(v + 1), 0, 1366, m, .stage l false, false⟩ :: ⟨(v + 1), 0, 1369, m, .barSync 1 128, false⟩ :: ⟨(v + 1), 0, 1376, (m + 1), .query (tfullAt (v % 4)) (odd (v / 4 + 1)) .cta, false⟩ :: ⟨(v + 1), 0, 1412, (m + 1), .cols 0, false⟩ :: ⟨(v + 1), 0, 1413, (m + 1), .cols 1, false⟩ :: ⟨(v + 1), 0, 1414, (m + 1), .cols 2, false⟩ :: ⟨(v + 1), 0, 1415, (m + 1), .cols 3, false⟩ :: ⟨(v + 1), 0, 1416, (m + 1), .cols 4, false⟩ :: ⟨(v + 1), 0, 1417, (m + 1), .cols 5, false⟩ :: ⟨(v + 1), 0, 1418, (m + 1), .cols 6, false⟩ :: ⟨(v + 1), 0, 1419, (m + 1), .cols 7, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hfr : (ownRow k t.1 a v) % 128 = 0 ∧ (ownRow k t.1 a v) < 4294967296 := own_row
  have hfc : (firstCol k t.1 a v) % 128 = 0 ∧ (firstCol k t.1 a v) < 4294967296 := first_col
  have hz := h.sizes
  refine Go.alu (pc := 1354) (ns := [(field k 1304 1), 0]) (w := 1) h rfl rfl rfl rfl rfl (by rw [h1]; rfl) ?_
  refine Go.taken (pc := 1355) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1358) (ns := [l]) (w := l) h rfl rfl rfl rfl rfl ((a_cvt ..).trans (by omega)) ?_
  refine Go.alu (pc := 1359) (ns := [(M k), (ownRow k t.1 a v)]) (w := (ind (¬Low (ownRow k t.1 a v) (M k)))) h rfl rfl rfl rfl rfl (leLow (by omega) (by omega)) ?_
  refine Go.alu (pc := 1360) (ns := [(N k), (firstCol k t.1 a v)]) (w := ((N k + (2 ^ 32 - (firstCol k t.1 a v))) % 2 ^ 32)) h rfl rfl rfl rfl rfl ((a_sub ..).trans (subWrap (by omega) (by omega))) ?_
  refine Go.alu (pc := 1361) (ns := [l, ((N k + (2 ^ 32 - (firstCol k t.1 a v))) % 2 ^ 32)]) (w := (ind (¬Low2 l ((N k + (2 ^ 32 - (firstCol k t.1 a v))) % 2 ^ 32)))) h rfl rfl rfl rfl rfl (geLow2 hl (by omega)) ?_
  refine Go.alu (pc := 1362) (ns := [(ind (¬Low (ownRow k t.1 a v) (M k))), (ind (¬Low2 l ((N k + (2 ^ 32 - (firstCol k t.1 a v))) % 2 ^ 32)))]) (w := (ind (¬(Low (ownRow k t.1 a v) (M k) ∧ Low2 l ((N k + (2 ^ 32 - (firstCol k t.1 a v))) % 2 ^ 32))))) h rfl rfl rfl rfl rfl orNot ?_
  refine Go.alu (pc := 1363) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1364) h rfl rfl rfl (ind_ne.2 hL) ?_
  refine Go.stage (pc := 1366) (c := l) (e := 0) h rfl rfl rfl (by omega) (dAt (c := 33280) rfl (by omega) (by omega) (by unfold scaleAt; omega)) rfl nofun hl ?_
  refine Go.alu (pc := 1367) (ns := [1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1368) (ns := [128]) (w := 128) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.barSync (pc := 1369) (id := 1) (c := 128) h rfl rfl rfl (by omega) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1370) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1371) (ns := [(field k 1304 1), 0]) (w := 0) h rfl rfl rfl rfl rfl (by rw [h1]; rfl) ?_
  refine Go.alu (pc := 1372) (ns := [(v % 4), 3]) (w := (8 * (v % 4))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1373) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 1374) (ns := [(adr (rk k t.1) 0), (8 * (v % 4))]) (w := (adr (rk k t.1) (8 * (v % 4)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1375) (ns := [(adr (rk k t.1) (8 * (v % 4))), 240]) (w := (adr (rk k t.1) (8 * (v % 4) + 240))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.query (pc := 1376) (r := (rk k t.1)) (o := (8 * (v % 4) + 240)) (u := (v / 4 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) fun v1122 =>  ?_
  refine Go.any (pc := 1377) (ns := [1, 0, v1122]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v1123 _ =>  ?_
  refine Go.alu (pc := 1378) (ns := [(v % 4), 7]) (w := (128 * (v % 4))) h rfl rfl rfl rfl rfl ((a_shl (P := 128) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1379) (ns := [(((p + l / 32 * 2097152) % 4294967296)), (128 * (v % 4))]) (w := (((p + l / 32 * 2097152 + 128 * (v % 4)) % 4294967296))) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1380) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (221, (slice k t.1 a v)), (222, 0), (281, (field k 1968 4)), (936, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (939, l), (940, l), (941, (((p + l / 32 * 2097152) % 4294967296))), (946, (adr (rk k t.1) (4 * l))), (951, 4398046774912), (952, (v % 4)), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (958, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (959, (v / 4 % 2)), (961, (v / 2 % 2)), (972, (ind (more (a v) = true))), (973, dn), (974, dc), (975, sl), (1054, ((v % 2) + 1)), (1055, (ownRow k t.1 a v)), (1056, (firstCol k t.1 a v)), (1066, r), (1108, 0), (1117, 0), (1120, (adr (rk k t.1) (8 * (v % 4)))), (1121, (adr (rk k t.1) (8 * (v % 4) + 240))), (1125, (((p + l / 32 * 2097152 + 128 * (v % 4)) % 4294967296))), (1126, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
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
  refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (221, (slice k t.1 a v)), (222, 0), (281, (field k 1968 4)), (936, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (939, l), (940, l), (941, (((p + l / 32 * 2097152) % 4294967296))), (946, (adr (rk k t.1) (4 * l))), (951, 4398046774912), (952, (v % 4)), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (958, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (959, (v / 4 % 2)), (961, (v / 2 % 2)), (972, (ind (more (a v) = true))), (973, dn), (974, dc), (975, sl), (1054, ((v % 2) + 1)), (1055, (ownRow k t.1 a v)), (1056, (firstCol k t.1 a v)), (1066, r), (1108, 0), (1117, 0), (1120, (adr (rk k t.1) (8 * (v % 4)))), (1121, (adr (rk k t.1) (8 * (v % 4) + 240))), (1125, (((p + l / 32 * 2097152 + 128 * (v % 4)) % 4294967296))), (1126, 0), (1127, 0), (1128, 0), (1129, 0), (1130, 0), (1131, 0), (1132, 0), (1133, 0), (1134, 0), (1135, 0), (1136, 0), (1137, 0), (1138, 0), (1139, 0), (1140, 0), (1141, 0), (1142, 0), (1143, 0), (1144, 0), (1145, 0), (1146, 0), (1147, 0), (1148, 0), (1149, 0), (1150, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 1405) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1406) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1407) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1408) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1409) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1410) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1411) h rfl rfl rfl rfl ?_
  refine Go.cols4 (pc := 1412) (c := 0) (i' := 0) h rfl rfl rfl (by omega) (scaleOpd rfl) (by decide) rfl fun c14120 c14121 c14122 c14123 =>  ?_
  refine Go.cols4 (pc := 1413) (c := 1) (i' := 1) h rfl rfl rfl (by omega) (scaleOpd rfl) (by decide) rfl fun c14130 c14131 c14132 c14133 =>  ?_
  refine Go.cols4 (pc := 1414) (c := 2) (i' := 2) h rfl rfl rfl (by omega) (scaleOpd rfl) (by decide) rfl fun c14140 c14141 c14142 c14143 =>  ?_
  refine Go.cols4 (pc := 1415) (c := 3) (i' := 3) h rfl rfl rfl (by omega) (scaleOpd rfl) (by decide) rfl fun c14150 c14151 c14152 c14153 =>  ?_
  refine Go.cols4 (pc := 1416) (c := 4) (i' := 4) h rfl rfl rfl (by omega) (scaleOpd rfl) (by decide) rfl fun c14160 c14161 c14162 c14163 =>  ?_
  refine Go.cols4 (pc := 1417) (c := 5) (i' := 5) h rfl rfl rfl (by omega) (scaleOpd rfl) (by decide) rfl fun c14170 c14171 c14172 c14173 =>  ?_
  refine Go.cols4 (pc := 1418) (c := 6) (i' := 6) h rfl rfl rfl (by omega) (scaleOpd rfl) (by decide) rfl fun c14180 c14181 c14182 c14183 =>  ?_
  refine Go.cols4 (pc := 1419) (c := 7) (i' := 7) h rfl rfl rfl (by omega) (scaleOpd rfl) (by decide) rfl fun c14190 c14191 c14192 c14193 =>  ?_
  refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (221, (slice k t.1 a v)), (222, 0), (281, (field k 1968 4)), (936, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (939, l), (940, l), (941, (((p + l / 32 * 2097152) % 4294967296))), (946, (adr (rk k t.1) (4 * l))), (951, 4398046774912), (952, (v % 4)), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (958, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (959, (v / 4 % 2)), (961, (v / 2 % 2)), (972, (ind (more (a v) = true))), (973, dn), (974, dc), (975, sl), (1054, ((v % 2) + 1)), (1055, (ownRow k t.1 a v)), (1056, (firstCol k t.1 a v)), (1066, r), (1108, c14193), (1120, (adr (rk k t.1) (8 * (v % 4)))), (1121, (adr (rk k t.1) (8 * (v % 4) + 240))), (1125, (((p + l / 32 * 2097152 + 128 * (v % 4)) % 4294967296))), (1126, c14192), (1127, c14191), (1128, c14190), (1129, c14183), (1130, c14182), (1131, c14181), (1132, c14180), (1133, c14173), (1134, c14172), (1135, c14171), (1136, c14170), (1137, c14163), (1138, c14162), (1139, c14161), (1140, c14160), (1141, c14153), (1142, c14152), (1143, c14151), (1144, c14150), (1145, c14143), (1146, c14142), (1147, c14141), (1148, c14140), (1149, c14133), (1150, c14132), (1151, c14131), (1152, c14130), (1153, c14123), (1154, c14122), (1155, c14121), (1156, c14120)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine cont _ ?_ ?_ <;> rfl

end
end Lachesis.GemmListener
