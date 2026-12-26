import Kernels.GemmSgl.StoringBase

/-! # The storing warps: the answer read, the scales loaded

Written by `scripts/storing.py`. -/

namespace Lachesis.GemmSgl
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {a : Nat → Nat} {n m : Nat} {q : St} {F : List Entry}

/-- The answer, and what it makes of the next square. -/
theorem sto_read (h : Setup k d) {v l p : Nat} (hl : l < 128)
    (cont : ∀ dn dc sl : Nat, (more (a v) = true → (dn + cx k t.1 % 2) % 2 ^ 32 = down2 k t.1 a (v + 1) ∧ (dc + cy k t.1 % 2) % 2 ^ 32 = across2 k t.1 a (v + 1) ∧ sl = slice k t.1 a (v + 1)) → Go k d t a n 1168 m 2 q [(10, 262144), (11, (M k)), (12, (N k)), (26, (Arr.tokenScale.addr k)), (27, (field k 1288 4)), (28, (Arr.weightScale.addr k)), (29, (field k 1304 4)), (192, (cx k t.1 % 2)), (193, (cy k t.1 % 2)), (208, (across2 k t.1 a v)), (209, (slice k t.1 a v)), (211, 1), (212, (down2 k t.1 a v)), (265, (ind (¬turned k))), (880, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (881, (32 * (l / 32))), (883, l), (884, l), (885, (((p + l / 32 * 2097152) % 4294967296))), (890, (adr (rk k t.1) (4 * l))), (895, 4398046774912), (896, (Arr.weightScale.addr k)), (897, (Arr.tokenScale.addr k)), (898, (v % 4)), (900, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (902, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (904, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (905, (v / 4 % 2)), (906, (v % 2)), (907, (v / 2 % 2)), (918, (ind (more (a v) = true))), (919, dn), (920, dc), (921, sl)] F) :
    Go k d t a (n + 40) 1080 m 2 q [(10, 262144), (11, (M k)), (12, (N k)), (26, (Arr.tokenScale.addr k)), (27, (field k 1288 4)), (28, (Arr.weightScale.addr k)), (29, (field k 1304 4)), (192, (cx k t.1 % 2)), (193, (cy k t.1 % 2)), (208, (across2 k t.1 a v)), (209, (slice k t.1 a v)), (211, 1), (212, (down2 k t.1 a v)), (265, (ind (¬turned k))), (880, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (881, (32 * (l / 32))), (883, l), (884, l), (885, (((p + l / 32 * 2097152) % 4294967296))), (890, (adr (rk k t.1) (4 * l))), (895, 4398046774912), (896, (Arr.weightScale.addr k)), (897, (Arr.tokenScale.addr k)), (898, (v % 4)), (900, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (902, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (904, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (905, (v / 4 % 2)), (906, (v % 2)), (907, (v / 2 % 2))] (reading v 0 m ![1085, 1088, 1097, 1098, 1102] ++ F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hh := h.half
  have hx1 : (bits (a v) 0 32) < 4294967296 := bits_lt; have hx2 : (bits (a v) 32 16) < 65536 := bits_lt
  by_cases ht : turned k <;> by_cases hy : more (a v) = true
  · rw [show reading v 0 m ![1085, 1088, 1097, 1098, 1102] = [⟨(v + 1), 0, 1085, m, .wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta, false⟩, ⟨(v + 1), 0, 1088, m, .answer (v % 2) v, false⟩, ⟨(v + 1), 0, 1097, m, .fence (.proxy (.sp .shared)), false⟩, ⟨(v + 1), 0, 1098, m, .fence (.restricted (.sharedCta true)), false⟩, ⟨(v + 1), 0, 1102, m, .arrive 0 (backAt (v % 2)) 0 .relaxed .cluster, false⟩] from rfl]
    refine Go.alu (pc := 1080) (ns := [(v % 2), 3]) (w := (8 * (v % 2))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
    refine Go.alu (pc := 1081) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
    refine Go.alu (pc := 1082) (ns := [(adr (rk k t.1) 0), (8 * (v % 2))]) (w := (adr (rk k t.1) (8 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
    refine Go.alu (pc := 1083) (ns := [(adr (rk k t.1) (8 * (v % 2))), 208]) (w := (adr (rk k t.1) (8 * (v % 2) + 208))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
    refine Go.alu (pc := 1084) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
    refine Go.wait (pc := 1085) (r := (rk k t.1)) (o := (8 * (v % 2) + 208)) (u := (v / 2 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
    refine Go.alu (pc := 1086) (ns := [(adr (rk k t.1) (8 * (v % 2))), (8 * (v % 2))]) (w := (adr (rk k t.1) (16 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
    refine Go.alu (pc := 1087) (ns := [(adr (rk k t.1) (16 * (v % 2))), 352]) (w := (adr (rk k t.1) (16 * (v % 2) + 352))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
    refine Go.answer (pc := 1088) (s := (v % 2)) (c := v) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) (by unfold respAt; omega)) (by omega) ?_
    refine Go.yes (pc := 1089) h rfl rfl rfl ?_
    refine Go.alu (pc := 1090) (ns := [1, 0, (ind (more (a v) = true))]) (w := (ind (more (a v) = true))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
    refine Go.overNot (pc := 1091) h rfl rfl rfl (ind_ne.2 hy) ?_
    refine Go.overNot (pc := 1092) h rfl rfl rfl (ind_ne.2 hy) ?_
    refine Go.overNot (pc := 1093) h rfl rfl rfl (ind_ne.2 hy) ?_
    refine Go.field (pc := 1094) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
    refine Go.field (pc := 1095) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
    refine Go.field (pc := 1096) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
    refine Go.fence (pc := 1097) h rfl rfl rfl (by omega) nofun ?_
    refine Go.fence (pc := 1098) h rfl rfl rfl (by omega) nofun ?_
    refine Go.alu (pc := 1099) (ns := [(adr (rk k t.1) (8 * (v % 2))), 224]) (w := (adr (rk k t.1) (8 * (v % 2) + 224))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
    refine Go.alu (pc := 1100) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
    refine Go.mapa (pc := 1101) (r := (rk k t.1)) (o := (8 * (v % 2) + 224)) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
    refine Go.arrive (pc := 1102) (r := 0) (o := (8 * (v % 2) + 224)) (tx := 0) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v925 =>  ?_
    refine Go.taken (pc := 1103) h rfl rfl rfl (by decide) ?_
    refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (26, (Arr.tokenScale.addr k)), (27, (field k 1288 4)), (28, (Arr.weightScale.addr k)), (29, (field k 1304 4)), (192, (cx k t.1 % 2)), (193, (cy k t.1 % 2)), (208, (across2 k t.1 a v)), (209, (slice k t.1 a v)), (211, 1), (212, (down2 k t.1 a v)), (265, (ind (¬turned k))), (880, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (881, (32 * (l / 32))), (883, l), (884, l), (885, (((p + l / 32 * 2097152) % 4294967296))), (890, (adr (rk k t.1) (4 * l))), (895, 4398046774912), (896, (Arr.weightScale.addr k)), (897, (Arr.tokenScale.addr k)), (898, (v % 4)), (900, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (902, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (904, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (905, (v / 4 % 2)), (906, (v % 2)), (907, (v / 2 % 2)), (918, (ind (more (a v) = true))), (919, (bits (a v) 0 32)), (920, (bits (a v) 32 16)), (921, (bits (a v) 48 16))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
    refine Go.past (pc := 1152) h rfl rfl rfl (ind_zero (not_not_intro ht)) ?_
    refine Go.known (pc := 1153) (o := 1952) (z := 0) h rfl rfl rfl rfl (by decide) (by decide) hh.2.2.2.2.2 ?_
    refine Go.known4 (pc := 1154) (o := 1936) (z0 := 2147483648) (z1 := 0) (z2 := 2) (z3 := 2147483648) h rfl rfl rfl rfl (by decide) (by decide) hh.2.1 hh.2.2.1 hh.2.2.2.1 hh.2.2.2.2.1 ?_
    refine Go.known (pc := 1155) (o := 1932) (z := 2) h rfl rfl rfl rfl (by decide) (by decide) hh.1 ?_
    refine Go.alu (pc := 1156) (ns := [2, 1]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu (pc := 1157) (ns := [(bits (a v) 0 32), 2147483648]) (w := ((bits (a v) 0 32) / 2)) h rfl rfl rfl rfl rfl (half (by omega)) ?_
    refine Go.alu (pc := 1158) (ns := [((bits (a v) 0 32) / 2), 0]) (w := ((bits (a v) 0 32) / 2)) h rfl rfl rfl rfl rfl ((a_shr_div (P := 1) (by decide)).trans (by omega)) ?_
    refine Go.alu (pc := 1159) (ns := [(bits (a v) 0 32), ((bits (a v) 0 32) / 2), 0]) (w := ((bits (a v) 0 32) / 2)) h rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu (pc := 1160) (ns := [2, 1]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu (pc := 1161) (ns := [(bits (a v) 32 16), 2147483648]) (w := ((bits (a v) 32 16) / 2)) h rfl rfl rfl rfl rfl (half (by omega)) ?_
    refine Go.alu (pc := 1162) (ns := [((bits (a v) 32 16) / 2), 0]) (w := ((bits (a v) 32 16) / 2)) h rfl rfl rfl rfl rfl ((a_shr_div (P := 1) (by decide)).trans (by omega)) ?_
    refine Go.alu (pc := 1163) (ns := [(bits (a v) 32 16), ((bits (a v) 32 16) / 2), 0]) (w := ((bits (a v) 32 16) / 2)) h rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu (pc := 1164) (ns := [((bits (a v) 32 16) / 2), ((bits (a v) 0 32) / 2)]) (w := (ofInt 32 (((bits (a v) 32 16) / 2 : Nat) - ((bits (a v) 0 32) / 2 : Nat) : Int))) h rfl rfl rfl rfl rfl (a_sub ..) ?_
    refine Go.alu (pc := 1165) (ns := [(ofInt 32 (((bits (a v) 32 16) / 2 : Nat) - ((bits (a v) 0 32) / 2 : Nat) : Int)), 2, (bits (a v) 0 32)]) (w := ((2 * ((bits (a v) 32 16) / 2) + (bits (a v) 0 32) % 2))) h rfl rfl rfl rfl rfl (turnd rfl (by omega)) ?_
    refine Go.alu (pc := 1166) (ns := [((bits (a v) 0 32) / 2), ((bits (a v) 32 16) / 2)]) (w := (ofInt 32 (((bits (a v) 0 32) / 2 : Nat) - ((bits (a v) 32 16) / 2 : Nat) : Int))) h rfl rfl rfl rfl rfl (a_sub ..) ?_
    refine Go.alu (pc := 1167) (ns := [(ofInt 32 (((bits (a v) 0 32) / 2 : Nat) - ((bits (a v) 32 16) / 2 : Nat) : Int)), 2, (bits (a v) 32 16)]) (w := ((2 * ((bits (a v) 0 32) / 2) + (bits (a v) 32 16) % 2))) h rfl rfl rfl rfl rfl (turnd rfl (by omega)) ?_
    refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (26, (Arr.tokenScale.addr k)), (27, (field k 1288 4)), (28, (Arr.weightScale.addr k)), (29, (field k 1304 4)), (192, (cx k t.1 % 2)), (193, (cy k t.1 % 2)), (208, (across2 k t.1 a v)), (209, (slice k t.1 a v)), (211, 1), (212, (down2 k t.1 a v)), (265, (ind (¬turned k))), (880, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (881, (32 * (l / 32))), (883, l), (884, l), (885, (((p + l / 32 * 2097152) % 4294967296))), (890, (adr (rk k t.1) (4 * l))), (895, 4398046774912), (896, (Arr.weightScale.addr k)), (897, (Arr.tokenScale.addr k)), (898, (v % 4)), (900, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (902, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (904, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (905, (v / 4 % 2)), (906, (v % 2)), (907, (v / 2 % 2)), (918, (ind (more (a v) = true))), (919, ((2 * ((bits (a v) 32 16) / 2) + (bits (a v) 0 32) % 2))), (920, ((2 * ((bits (a v) 0 32) / 2) + (bits (a v) 32 16) % 2))), (921, (bits (a v) 48 16))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
    exact cont _ _ _ (fun _ => ⟨by simp only [down2, corner, ht, ite_true], by simp only [across2, corner, ht, ite_true], rfl⟩)
  · rw [show reading v 0 m ![1085, 1088, 1097, 1098, 1102] = [⟨(v + 1), 0, 1085, m, .wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta, false⟩, ⟨(v + 1), 0, 1088, m, .answer (v % 2) v, false⟩, ⟨(v + 1), 0, 1097, m, .fence (.proxy (.sp .shared)), false⟩, ⟨(v + 1), 0, 1098, m, .fence (.restricted (.sharedCta true)), false⟩, ⟨(v + 1), 0, 1102, m, .arrive 0 (backAt (v % 2)) 0 .relaxed .cluster, false⟩] from rfl]
    refine Go.alu (pc := 1080) (ns := [(v % 2), 3]) (w := (8 * (v % 2))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
    refine Go.alu (pc := 1081) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
    refine Go.alu (pc := 1082) (ns := [(adr (rk k t.1) 0), (8 * (v % 2))]) (w := (adr (rk k t.1) (8 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
    refine Go.alu (pc := 1083) (ns := [(adr (rk k t.1) (8 * (v % 2))), 208]) (w := (adr (rk k t.1) (8 * (v % 2) + 208))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
    refine Go.alu (pc := 1084) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
    refine Go.wait (pc := 1085) (r := (rk k t.1)) (o := (8 * (v % 2) + 208)) (u := (v / 2 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
    refine Go.alu (pc := 1086) (ns := [(adr (rk k t.1) (8 * (v % 2))), (8 * (v % 2))]) (w := (adr (rk k t.1) (16 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
    refine Go.alu (pc := 1087) (ns := [(adr (rk k t.1) (16 * (v % 2))), 352]) (w := (adr (rk k t.1) (16 * (v % 2) + 352))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
    refine Go.answer (pc := 1088) (s := (v % 2)) (c := v) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) (by unfold respAt; omega)) (by omega) ?_
    refine Go.yes (pc := 1089) h rfl rfl rfl ?_
    refine Go.alu (pc := 1090) (ns := [1, 0, (ind (more (a v) = true))]) (w := (ind (more (a v) = true))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
    refine Go.movNot (pc := 1091) h rfl rfl rfl (ind_zero hy) ?_
    refine Go.movNot (pc := 1092) h rfl rfl rfl (ind_zero hy) ?_
    refine Go.movNot (pc := 1093) h rfl rfl rfl (ind_zero hy) ?_
    refine Go.past (pc := 1094) h rfl rfl rfl (ind_zero hy) ?_
    refine Go.past (pc := 1095) h rfl rfl rfl (ind_zero hy) ?_
    refine Go.past (pc := 1096) h rfl rfl rfl (ind_zero hy) ?_
    refine Go.fence (pc := 1097) h rfl rfl rfl (by omega) nofun ?_
    refine Go.fence (pc := 1098) h rfl rfl rfl (by omega) nofun ?_
    refine Go.alu (pc := 1099) (ns := [(adr (rk k t.1) (8 * (v % 2))), 224]) (w := (adr (rk k t.1) (8 * (v % 2) + 224))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
    refine Go.alu (pc := 1100) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
    refine Go.mapa (pc := 1101) (r := (rk k t.1)) (o := (8 * (v % 2) + 224)) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
    refine Go.arrive (pc := 1102) (r := 0) (o := (8 * (v % 2) + 224)) (tx := 0) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v925 =>  ?_
    refine Go.taken (pc := 1103) h rfl rfl rfl (by decide) ?_
    refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (26, (Arr.tokenScale.addr k)), (27, (field k 1288 4)), (28, (Arr.weightScale.addr k)), (29, (field k 1304 4)), (192, (cx k t.1 % 2)), (193, (cy k t.1 % 2)), (208, (across2 k t.1 a v)), (209, (slice k t.1 a v)), (211, 1), (212, (down2 k t.1 a v)), (265, (ind (¬turned k))), (880, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (881, (32 * (l / 32))), (883, l), (884, l), (885, (((p + l / 32 * 2097152) % 4294967296))), (890, (adr (rk k t.1) (4 * l))), (895, 4398046774912), (896, (Arr.weightScale.addr k)), (897, (Arr.tokenScale.addr k)), (898, (v % 4)), (900, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (902, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (904, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (905, (v / 4 % 2)), (906, (v % 2)), (907, (v / 2 % 2)), (918, (ind (more (a v) = true))), (919, 0), (920, 0), (921, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
    refine Go.past (pc := 1152) h rfl rfl rfl (ind_zero (not_not_intro ht)) ?_
    refine Go.known (pc := 1153) (o := 1952) (z := 0) h rfl rfl rfl rfl (by decide) (by decide) hh.2.2.2.2.2 ?_
    refine Go.known4 (pc := 1154) (o := 1936) (z0 := 2147483648) (z1 := 0) (z2 := 2) (z3 := 2147483648) h rfl rfl rfl rfl (by decide) (by decide) hh.2.1 hh.2.2.1 hh.2.2.2.1 hh.2.2.2.2.1 ?_
    refine Go.known (pc := 1155) (o := 1932) (z := 2) h rfl rfl rfl rfl (by decide) (by decide) hh.1 ?_
    refine Go.alu (pc := 1156) (ns := [2, 1]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu (pc := 1157) (ns := [0, 2147483648]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu (pc := 1158) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu (pc := 1159) (ns := [0, 0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu (pc := 1160) (ns := [2, 1]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu (pc := 1161) (ns := [0, 2147483648]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu (pc := 1162) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu (pc := 1163) (ns := [0, 0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu (pc := 1164) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu (pc := 1165) (ns := [0, 2, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu (pc := 1166) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu (pc := 1167) (ns := [0, 2, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
    refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (26, (Arr.tokenScale.addr k)), (27, (field k 1288 4)), (28, (Arr.weightScale.addr k)), (29, (field k 1304 4)), (192, (cx k t.1 % 2)), (193, (cy k t.1 % 2)), (208, (across2 k t.1 a v)), (209, (slice k t.1 a v)), (211, 1), (212, (down2 k t.1 a v)), (265, (ind (¬turned k))), (880, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (881, (32 * (l / 32))), (883, l), (884, l), (885, (((p + l / 32 * 2097152) % 4294967296))), (890, (adr (rk k t.1) (4 * l))), (895, 4398046774912), (896, (Arr.weightScale.addr k)), (897, (Arr.tokenScale.addr k)), (898, (v % 4)), (900, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (902, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (904, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (905, (v / 4 % 2)), (906, (v % 2)), (907, (v / 2 % 2)), (918, (ind (more (a v) = true))), (919, 0), (920, 0), (921, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
    exact cont _ _ _ (fun e => absurd e hy)
  · rw [show reading v 0 m ![1085, 1088, 1097, 1098, 1102] = [⟨(v + 1), 0, 1085, m, .wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta, false⟩, ⟨(v + 1), 0, 1088, m, .answer (v % 2) v, false⟩, ⟨(v + 1), 0, 1097, m, .fence (.proxy (.sp .shared)), false⟩, ⟨(v + 1), 0, 1098, m, .fence (.restricted (.sharedCta true)), false⟩, ⟨(v + 1), 0, 1102, m, .arrive 0 (backAt (v % 2)) 0 .relaxed .cluster, false⟩] from rfl]
    refine Go.mono (n := n + 25) ?_ (by omega)
    refine Go.alu (pc := 1080) (ns := [(v % 2), 3]) (w := (8 * (v % 2))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
    refine Go.alu (pc := 1081) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
    refine Go.alu (pc := 1082) (ns := [(adr (rk k t.1) 0), (8 * (v % 2))]) (w := (adr (rk k t.1) (8 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
    refine Go.alu (pc := 1083) (ns := [(adr (rk k t.1) (8 * (v % 2))), 208]) (w := (adr (rk k t.1) (8 * (v % 2) + 208))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
    refine Go.alu (pc := 1084) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
    refine Go.wait (pc := 1085) (r := (rk k t.1)) (o := (8 * (v % 2) + 208)) (u := (v / 2 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
    refine Go.alu (pc := 1086) (ns := [(adr (rk k t.1) (8 * (v % 2))), (8 * (v % 2))]) (w := (adr (rk k t.1) (16 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
    refine Go.alu (pc := 1087) (ns := [(adr (rk k t.1) (16 * (v % 2))), 352]) (w := (adr (rk k t.1) (16 * (v % 2) + 352))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
    refine Go.answer (pc := 1088) (s := (v % 2)) (c := v) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) (by unfold respAt; omega)) (by omega) ?_
    refine Go.yes (pc := 1089) h rfl rfl rfl ?_
    refine Go.alu (pc := 1090) (ns := [1, 0, (ind (more (a v) = true))]) (w := (ind (more (a v) = true))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
    refine Go.overNot (pc := 1091) h rfl rfl rfl (ind_ne.2 hy) ?_
    refine Go.overNot (pc := 1092) h rfl rfl rfl (ind_ne.2 hy) ?_
    refine Go.overNot (pc := 1093) h rfl rfl rfl (ind_ne.2 hy) ?_
    refine Go.field (pc := 1094) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
    refine Go.field (pc := 1095) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
    refine Go.field (pc := 1096) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
    refine Go.fence (pc := 1097) h rfl rfl rfl (by omega) nofun ?_
    refine Go.fence (pc := 1098) h rfl rfl rfl (by omega) nofun ?_
    refine Go.alu (pc := 1099) (ns := [(adr (rk k t.1) (8 * (v % 2))), 224]) (w := (adr (rk k t.1) (8 * (v % 2) + 224))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
    refine Go.alu (pc := 1100) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
    refine Go.mapa (pc := 1101) (r := (rk k t.1)) (o := (8 * (v % 2) + 224)) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
    refine Go.arrive (pc := 1102) (r := 0) (o := (8 * (v % 2) + 224)) (tx := 0) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v925 =>  ?_
    refine Go.taken (pc := 1103) h rfl rfl rfl (by decide) ?_
    refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (26, (Arr.tokenScale.addr k)), (27, (field k 1288 4)), (28, (Arr.weightScale.addr k)), (29, (field k 1304 4)), (192, (cx k t.1 % 2)), (193, (cy k t.1 % 2)), (208, (across2 k t.1 a v)), (209, (slice k t.1 a v)), (211, 1), (212, (down2 k t.1 a v)), (265, (ind (¬turned k))), (880, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (881, (32 * (l / 32))), (883, l), (884, l), (885, (((p + l / 32 * 2097152) % 4294967296))), (890, (adr (rk k t.1) (4 * l))), (895, 4398046774912), (896, (Arr.weightScale.addr k)), (897, (Arr.tokenScale.addr k)), (898, (v % 4)), (900, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (902, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (904, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (905, (v / 4 % 2)), (906, (v % 2)), (907, (v / 2 % 2)), (918, (ind (more (a v) = true))), (919, (bits (a v) 0 32)), (920, (bits (a v) 32 16)), (921, (bits (a v) 48 16))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
    refine Go.taken (pc := 1152) h rfl rfl rfl (ind_ne.2 ht) ?_
    refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (26, (Arr.tokenScale.addr k)), (27, (field k 1288 4)), (28, (Arr.weightScale.addr k)), (29, (field k 1304 4)), (192, (cx k t.1 % 2)), (193, (cy k t.1 % 2)), (208, (across2 k t.1 a v)), (209, (slice k t.1 a v)), (211, 1), (212, (down2 k t.1 a v)), (265, (ind (¬turned k))), (880, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (881, (32 * (l / 32))), (883, l), (884, l), (885, (((p + l / 32 * 2097152) % 4294967296))), (890, (adr (rk k t.1) (4 * l))), (895, 4398046774912), (896, (Arr.weightScale.addr k)), (897, (Arr.tokenScale.addr k)), (898, (v % 4)), (900, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (902, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (904, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (905, (v / 4 % 2)), (906, (v % 2)), (907, (v / 2 % 2)), (918, (ind (more (a v) = true))), (919, (bits (a v) 0 32)), (920, (bits (a v) 32 16)), (921, (bits (a v) 48 16))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
    exact cont _ _ _ (fun _ => ⟨by simp only [down2, corner, ht, ite_false], by simp only [across2, corner, ht, ite_false], rfl⟩)
  · rw [show reading v 0 m ![1085, 1088, 1097, 1098, 1102] = [⟨(v + 1), 0, 1085, m, .wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta, false⟩, ⟨(v + 1), 0, 1088, m, .answer (v % 2) v, false⟩, ⟨(v + 1), 0, 1097, m, .fence (.proxy (.sp .shared)), false⟩, ⟨(v + 1), 0, 1098, m, .fence (.restricted (.sharedCta true)), false⟩, ⟨(v + 1), 0, 1102, m, .arrive 0 (backAt (v % 2)) 0 .relaxed .cluster, false⟩] from rfl]
    refine Go.mono (n := n + 25) ?_ (by omega)
    refine Go.alu (pc := 1080) (ns := [(v % 2), 3]) (w := (8 * (v % 2))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
    refine Go.alu (pc := 1081) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
    refine Go.alu (pc := 1082) (ns := [(adr (rk k t.1) 0), (8 * (v % 2))]) (w := (adr (rk k t.1) (8 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
    refine Go.alu (pc := 1083) (ns := [(adr (rk k t.1) (8 * (v % 2))), 208]) (w := (adr (rk k t.1) (8 * (v % 2) + 208))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
    refine Go.alu (pc := 1084) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
    refine Go.wait (pc := 1085) (r := (rk k t.1)) (o := (8 * (v % 2) + 208)) (u := (v / 2 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
    refine Go.alu (pc := 1086) (ns := [(adr (rk k t.1) (8 * (v % 2))), (8 * (v % 2))]) (w := (adr (rk k t.1) (16 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
    refine Go.alu (pc := 1087) (ns := [(adr (rk k t.1) (16 * (v % 2))), 352]) (w := (adr (rk k t.1) (16 * (v % 2) + 352))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
    refine Go.answer (pc := 1088) (s := (v % 2)) (c := v) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) (by unfold respAt; omega)) (by omega) ?_
    refine Go.yes (pc := 1089) h rfl rfl rfl ?_
    refine Go.alu (pc := 1090) (ns := [1, 0, (ind (more (a v) = true))]) (w := (ind (more (a v) = true))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
    refine Go.movNot (pc := 1091) h rfl rfl rfl (ind_zero hy) ?_
    refine Go.movNot (pc := 1092) h rfl rfl rfl (ind_zero hy) ?_
    refine Go.movNot (pc := 1093) h rfl rfl rfl (ind_zero hy) ?_
    refine Go.past (pc := 1094) h rfl rfl rfl (ind_zero hy) ?_
    refine Go.past (pc := 1095) h rfl rfl rfl (ind_zero hy) ?_
    refine Go.past (pc := 1096) h rfl rfl rfl (ind_zero hy) ?_
    refine Go.fence (pc := 1097) h rfl rfl rfl (by omega) nofun ?_
    refine Go.fence (pc := 1098) h rfl rfl rfl (by omega) nofun ?_
    refine Go.alu (pc := 1099) (ns := [(adr (rk k t.1) (8 * (v % 2))), 224]) (w := (adr (rk k t.1) (8 * (v % 2) + 224))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
    refine Go.alu (pc := 1100) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
    refine Go.mapa (pc := 1101) (r := (rk k t.1)) (o := (8 * (v % 2) + 224)) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
    refine Go.arrive (pc := 1102) (r := 0) (o := (8 * (v % 2) + 224)) (tx := 0) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v925 =>  ?_
    refine Go.taken (pc := 1103) h rfl rfl rfl (by decide) ?_
    refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (26, (Arr.tokenScale.addr k)), (27, (field k 1288 4)), (28, (Arr.weightScale.addr k)), (29, (field k 1304 4)), (192, (cx k t.1 % 2)), (193, (cy k t.1 % 2)), (208, (across2 k t.1 a v)), (209, (slice k t.1 a v)), (211, 1), (212, (down2 k t.1 a v)), (265, (ind (¬turned k))), (880, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (881, (32 * (l / 32))), (883, l), (884, l), (885, (((p + l / 32 * 2097152) % 4294967296))), (890, (adr (rk k t.1) (4 * l))), (895, 4398046774912), (896, (Arr.weightScale.addr k)), (897, (Arr.tokenScale.addr k)), (898, (v % 4)), (900, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (902, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (904, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (905, (v / 4 % 2)), (906, (v % 2)), (907, (v / 2 % 2)), (918, (ind (more (a v) = true))), (919, 0), (920, 0), (921, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
    refine Go.taken (pc := 1152) h rfl rfl rfl (ind_ne.2 ht) ?_
    refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (26, (Arr.tokenScale.addr k)), (27, (field k 1288 4)), (28, (Arr.weightScale.addr k)), (29, (field k 1304 4)), (192, (cx k t.1 % 2)), (193, (cy k t.1 % 2)), (208, (across2 k t.1 a v)), (209, (slice k t.1 a v)), (211, 1), (212, (down2 k t.1 a v)), (265, (ind (¬turned k))), (880, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (881, (32 * (l / 32))), (883, l), (884, l), (885, (((p + l / 32 * 2097152) % 4294967296))), (890, (adr (rk k t.1) (4 * l))), (895, 4398046774912), (896, (Arr.weightScale.addr k)), (897, (Arr.tokenScale.addr k)), (898, (v % 4)), (900, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (902, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (904, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (905, (v / 4 % 2)), (906, (v % 2)), (907, (v / 2 % 2)), (918, (ind (more (a v) = true))), (919, 0), (920, 0), (921, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
    exact cont _ _ _ (fun e => absurd e hy)

/-- The row's scale, if it has one; else 0. -/
theorem sto_row (h : Setup k d) {v l p dn dc sl : Nat} (hl : l < 128) (hR : Real k a v → (firstCol k t.1 a v) < 2 ^ 31 ∧ (ownRow k t.1 a v) < 2 ^ 31)
    (cont : ∀ (q1 : St) (r u : Nat), q1.ptr = q.ptr → (isRow k t.1 a v l = true → r = q1.row) → (((firstCol k t.1 a v) < 2 ^ 31 → u = (Arr.weightScale.addr k + 4 * ((firstCol k t.1 a v) + l)) % 2 ^ 64) ∧ u < 2 ^ 64) → Go k d t a n 1191 m 2 q1 [(10, 262144), (11, (M k)), (12, (N k)), (26, (Arr.tokenScale.addr k)), (27, (field k 1288 4)), (28, (Arr.weightScale.addr k)), (29, (field k 1304 4)), (192, (cx k t.1 % 2)), (193, (cy k t.1 % 2)), (209, (slice k t.1 a v)), (211, 1), (265, (ind (¬turned k))), (880, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (881, (32 * (l / 32))), (883, l), (884, l), (885, (((p + l / 32 * 2097152) % 4294967296))), (890, (adr (rk k t.1) (4 * l))), (895, 4398046774912), (896, (Arr.weightScale.addr k)), (897, (Arr.tokenScale.addr k)), (898, (v % 4)), (900, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (902, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (904, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (905, (v / 4 % 2)), (907, (v / 2 % 2)), (918, (ind (more (a v) = true))), (919, dn), (920, dc), (921, sl), (992, ((v % 2) + 1)), (993, (ownRow k t.1 a v)), (994, (firstCol k t.1 a v)), (995, ((N k + (2 ^ 32 - (firstCol k t.1 a v))) % 2 ^ 32)), (1003, u), (1004, r)] F) :
    Go k d t a (n + 23) 1168 m 2 q [(10, 262144), (11, (M k)), (12, (N k)), (26, (Arr.tokenScale.addr k)), (27, (field k 1288 4)), (28, (Arr.weightScale.addr k)), (29, (field k 1304 4)), (192, (cx k t.1 % 2)), (193, (cy k t.1 % 2)), (208, (across2 k t.1 a v)), (209, (slice k t.1 a v)), (211, 1), (212, (down2 k t.1 a v)), (265, (ind (¬turned k))), (880, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (881, (32 * (l / 32))), (883, l), (884, l), (885, (((p + l / 32 * 2097152) % 4294967296))), (890, (adr (rk k t.1) (4 * l))), (895, 4398046774912), (896, (Arr.weightScale.addr k)), (897, (Arr.tokenScale.addr k)), (898, (v % 4)), (900, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (902, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (904, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (905, (v / 4 % 2)), (906, (v % 2)), (907, (v / 2 % 2)), (918, (ind (more (a v) = true))), (919, dn), (920, dc), (921, sl)] (scaleRow k t.1 (4 + l / 32) (l % 32) a v m ++ F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hfr : (ownRow k t.1 a v) % 128 = 0 ∧ (ownRow k t.1 a v) < 4294967296 := own_row
  have hfc : (firstCol k t.1 a v) % 128 = 0 ∧ (firstCol k t.1 a v) < 4294967296 := first_col
  have hz := h.sizes; have ht := h.scaleTop
  have e1 : 32 * (4 + l / 32 - 4) + l % 32 = l := by omega
  by_cases hU : Up ((ownRow k t.1 a v) + l) (M k) ∧ Up (firstCol k t.1 a v) (N k)
  · rw [show scaleRow k t.1 (4 + l / 32) (l % 32) a v m = [⟨(v + 1), 0, 1190, m, .row ((ownRow k t.1 a v) + l), false⟩] from by rw [scaleRow, e1]; exact ite_eq_left (decide_eq_true hU)]
    refine Go.alu (pc := 1168) (ns := [(Arr.tokenScale.addr k), 0]) (w := 0) h rfl rfl rfl rfl rfl ((a_eq ..).trans (ind_zero (by omega))) ?_
    refine Go.alu (pc := 1169) (ns := [(v % 2), 1]) (w := ((v % 2) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
    refine Go.alu (pc := 1170) (ns := [(down2 k t.1 a v), 7]) (w := (ownRow k t.1 a v)) h rfl rfl rfl rfl rfl ((a_shl (P := 128) (by decide)).trans rfl) ?_
    refine Go.alu (pc := 1171) (ns := [(across2 k t.1 a v), 7]) (w := (firstCol k t.1 a v)) h rfl rfl rfl rfl rfl ((a_shl (P := 128) (by decide)).trans rfl) ?_
    refine Go.alu (pc := 1172) (ns := [(N k), (firstCol k t.1 a v)]) (w := ((N k + (2 ^ 32 - (firstCol k t.1 a v))) % 2 ^ 32)) h rfl rfl rfl rfl rfl ((a_sub ..).trans (subWrap (by omega) (by omega))) ?_
    refine Go.any (pc := 1173) (ns := [(ownRow k t.1 a v)]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v996 e996 =>  ?_
    refine Go.any (pc := 1174) (ns := [v996, l]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v997 e997 =>  ?_
    refine Go.any (pc := 1175) (ns := [v997, 2]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v998 e998 =>  ?_
    refine Go.any (pc := 1176) (ns := [(Arr.tokenScale.addr k), v998]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v999 e999 =>  ?_
    refine Go.any (pc := 1177) (ns := [(firstCol k t.1 a v)]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v1000 e1000 =>  ?_
    refine Go.any (pc := 1178) (ns := [v1000, l]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v1001 e1001 =>  ?_
    refine Go.any (pc := 1179) (ns := [v1001, 2]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v1002 e1002 =>  ?_
    refine Go.any (pc := 1180) (ns := [(Arr.weightScale.addr k), v1002]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v1003 e1003 =>  ?_
    refine Go.alu (pc := 1181) (ns := [(field k 1288 4)]) (w := (field k 1288 4)) h rfl rfl rfl rfl rfl rfl ?_
    refine Go.past (pc := 1182) h rfl rfl rfl rfl ?_
    refine Go.alu (pc := 1183) (ns := [l]) (w := l) h rfl rfl rfl rfl rfl ((a_cvt ..).trans (by omega)) ?_
    refine Go.alu (pc := 1184) (ns := [l, (ownRow k t.1 a v)]) (w := ((ownRow k t.1 a v) + l)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
    refine Go.alu (pc := 1185) (ns := [(M k), ((ownRow k t.1 a v) + l)]) (w := ((M k + (2 ^ 32 - ((ownRow k t.1 a v) + l))) % 2 ^ 32)) h rfl rfl rfl rfl rfl ((a_sub ..).trans (subWrap (by omega) (by omega))) ?_
    refine Go.alu (pc := 1186) (ns := [((M k + (2 ^ 32 - ((ownRow k t.1 a v) + l))) % 2 ^ 32), ((N k + (2 ^ 32 - (firstCol k t.1 a v))) % 2 ^ 32)]) (w := (AluOp.apply (.min 32 true) [((M k + (2 ^ 32 - ((ownRow k t.1 a v) + l))) % 2 ^ 32), ((N k + (2 ^ 32 - (firstCol k t.1 a v))) % 2 ^ 32)])) h rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu (pc := 1187) (ns := [(AluOp.apply (.min 32 true) [((M k + (2 ^ 32 - ((ownRow k t.1 a v) + l))) % 2 ^ 32), ((N k + (2 ^ 32 - (firstCol k t.1 a v))) % 2 ^ 32)]), 1]) (w := (ind (¬(Up ((ownRow k t.1 a v) + l) (M k) ∧ Up (firstCol k t.1 a v) (N k))))) h rfl rfl rfl rfl rfl ((minUp (by omega) (by omega)).trans (ind_congr (by unfold Up; omega))) ?_
    refine Go.alu (pc := 1188) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
    refine Go.past (pc := 1189) h rfl rfl rfl (ind_zero (not_not_intro hU)) ?_
    refine Go.row (pc := 1190) h rfl rfl rfl (by omega) (dV rfl (add64_lt e999) rfl) (eachRow h (fun hr => (hR hr).2) (scaleAddr e996 e997 e998 e999 (by omega) hl) hl hU.1) fun e1190 =>  ?_
    refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (26, (Arr.tokenScale.addr k)), (27, (field k 1288 4)), (28, (Arr.weightScale.addr k)), (29, (field k 1304 4)), (192, (cx k t.1 % 2)), (193, (cy k t.1 % 2)), (209, (slice k t.1 a v)), (211, 1), (265, (ind (¬turned k))), (880, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (881, (32 * (l / 32))), (883, l), (884, l), (885, (((p + l / 32 * 2097152) % 4294967296))), (890, (adr (rk k t.1) (4 * l))), (895, 4398046774912), (896, (Arr.weightScale.addr k)), (897, (Arr.tokenScale.addr k)), (898, (v % 4)), (900, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (902, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (904, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (905, (v / 4 % 2)), (907, (v / 2 % 2)), (918, (ind (more (a v) = true))), (919, dn), (920, dc), (921, sl), (992, ((v % 2) + 1)), (993, (ownRow k t.1 a v)), (994, (firstCol k t.1 a v)), (995, ((N k + (2 ^ 32 - (firstCol k t.1 a v))) % 2 ^ 32)), (1003, v1003), (1004, e1190)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
    exact cont { q with row := e1190 } e1190 _ rfl (fun _ => rfl) ⟨scaleAddr e1000 e1001 e1002 e1003 (by omega) hl, add64_lt e1003⟩
  · rw [show scaleRow k t.1 (4 + l / 32) (l % 32) a v m = [] from by rw [scaleRow, e1]; exact ite_eq_right (by simp [isRow, hU])]
    refine Go.mono (n := n + 22) ?_ (by omega)
    refine Go.alu (pc := 1168) (ns := [(Arr.tokenScale.addr k), 0]) (w := 0) h rfl rfl rfl rfl rfl ((a_eq ..).trans (ind_zero (by omega))) ?_
    refine Go.alu (pc := 1169) (ns := [(v % 2), 1]) (w := ((v % 2) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
    refine Go.alu (pc := 1170) (ns := [(down2 k t.1 a v), 7]) (w := (ownRow k t.1 a v)) h rfl rfl rfl rfl rfl ((a_shl (P := 128) (by decide)).trans rfl) ?_
    refine Go.alu (pc := 1171) (ns := [(across2 k t.1 a v), 7]) (w := (firstCol k t.1 a v)) h rfl rfl rfl rfl rfl ((a_shl (P := 128) (by decide)).trans rfl) ?_
    refine Go.alu (pc := 1172) (ns := [(N k), (firstCol k t.1 a v)]) (w := ((N k + (2 ^ 32 - (firstCol k t.1 a v))) % 2 ^ 32)) h rfl rfl rfl rfl rfl ((a_sub ..).trans (subWrap (by omega) (by omega))) ?_
    refine Go.any (pc := 1173) (ns := [(ownRow k t.1 a v)]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v996 e996 =>  ?_
    refine Go.any (pc := 1174) (ns := [v996, l]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v997 e997 =>  ?_
    refine Go.any (pc := 1175) (ns := [v997, 2]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v998 e998 =>  ?_
    refine Go.any (pc := 1176) (ns := [(Arr.tokenScale.addr k), v998]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v999 e999 =>  ?_
    refine Go.any (pc := 1177) (ns := [(firstCol k t.1 a v)]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v1000 e1000 =>  ?_
    refine Go.any (pc := 1178) (ns := [v1000, l]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v1001 e1001 =>  ?_
    refine Go.any (pc := 1179) (ns := [v1001, 2]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v1002 e1002 =>  ?_
    refine Go.any (pc := 1180) (ns := [(Arr.weightScale.addr k), v1002]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v1003 e1003 =>  ?_
    refine Go.alu (pc := 1181) (ns := [(field k 1288 4)]) (w := (field k 1288 4)) h rfl rfl rfl rfl rfl rfl ?_
    refine Go.past (pc := 1182) h rfl rfl rfl rfl ?_
    refine Go.alu (pc := 1183) (ns := [l]) (w := l) h rfl rfl rfl rfl rfl ((a_cvt ..).trans (by omega)) ?_
    refine Go.alu (pc := 1184) (ns := [l, (ownRow k t.1 a v)]) (w := ((ownRow k t.1 a v) + l)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
    refine Go.alu (pc := 1185) (ns := [(M k), ((ownRow k t.1 a v) + l)]) (w := ((M k + (2 ^ 32 - ((ownRow k t.1 a v) + l))) % 2 ^ 32)) h rfl rfl rfl rfl rfl ((a_sub ..).trans (subWrap (by omega) (by omega))) ?_
    refine Go.alu (pc := 1186) (ns := [((M k + (2 ^ 32 - ((ownRow k t.1 a v) + l))) % 2 ^ 32), ((N k + (2 ^ 32 - (firstCol k t.1 a v))) % 2 ^ 32)]) (w := (AluOp.apply (.min 32 true) [((M k + (2 ^ 32 - ((ownRow k t.1 a v) + l))) % 2 ^ 32), ((N k + (2 ^ 32 - (firstCol k t.1 a v))) % 2 ^ 32)])) h rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu (pc := 1187) (ns := [(AluOp.apply (.min 32 true) [((M k + (2 ^ 32 - ((ownRow k t.1 a v) + l))) % 2 ^ 32), ((N k + (2 ^ 32 - (firstCol k t.1 a v))) % 2 ^ 32)]), 1]) (w := (ind (¬(Up ((ownRow k t.1 a v) + l) (M k) ∧ Up (firstCol k t.1 a v) (N k))))) h rfl rfl rfl rfl rfl ((minUp (by omega) (by omega)).trans (ind_congr (by unfold Up; omega))) ?_
    refine Go.alu (pc := 1188) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
    refine Go.taken (pc := 1189) h rfl rfl rfl (ind_ne.2 hU) ?_
    refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (26, (Arr.tokenScale.addr k)), (27, (field k 1288 4)), (28, (Arr.weightScale.addr k)), (29, (field k 1304 4)), (192, (cx k t.1 % 2)), (193, (cy k t.1 % 2)), (209, (slice k t.1 a v)), (211, 1), (265, (ind (¬turned k))), (880, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (881, (32 * (l / 32))), (883, l), (884, l), (885, (((p + l / 32 * 2097152) % 4294967296))), (890, (adr (rk k t.1) (4 * l))), (895, 4398046774912), (896, (Arr.weightScale.addr k)), (897, (Arr.tokenScale.addr k)), (898, (v % 4)), (900, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (902, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (904, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (905, (v / 4 % 2)), (907, (v / 2 % 2)), (918, (ind (more (a v) = true))), (919, dn), (920, dc), (921, sl), (992, ((v % 2) + 1)), (993, (ownRow k t.1 a v)), (994, (firstCol k t.1 a v)), (995, ((N k + (2 ^ 32 - (firstCol k t.1 a v))) % 2 ^ 32)), (1003, v1003), (1004, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
    exact cont q 0 _ rfl (fun e => absurd (of_decide_eq_true e) hU) ⟨scaleAddr e1000 e1001 e1002 e1003 (by omega) hl, add64_lt e1003⟩

/-- The column's scale, staged. -/
theorem sto_col (h : Setup k d) {v l p dn dc sl r u : Nat} (hl : l < 128) (hR : Real k a v → (firstCol k t.1 a v) < 2 ^ 31 ∧ (ownRow k t.1 a v) < 2 ^ 31) (hu : ((firstCol k t.1 a v) < 2 ^ 31 → u = (Arr.weightScale.addr k + 4 * ((firstCol k t.1 a v) + l)) % 2 ^ 64) ∧ u < 2 ^ 64)
    (cont : ∀ q1 : St, q1.ptr = q.ptr → q1.row = q.row → Go k d t a n 1205 (m + 1) 2 q1 [(10, 262144), (11, (M k)), (12, (N k)), (26, (Arr.tokenScale.addr k)), (27, (field k 1288 4)), (28, (Arr.weightScale.addr k)), (29, (field k 1304 4)), (192, (cx k t.1 % 2)), (193, (cy k t.1 % 2)), (209, (slice k t.1 a v)), (211, 1), (265, (ind (¬turned k))), (880, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (881, (32 * (l / 32))), (883, l), (884, l), (885, (((p + l / 32 * 2097152) % 4294967296))), (890, (adr (rk k t.1) (4 * l))), (895, 4398046774912), (896, (Arr.weightScale.addr k)), (897, (Arr.tokenScale.addr k)), (898, (v % 4)), (900, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (902, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (904, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (905, (v / 4 % 2)), (907, (v / 2 % 2)), (918, (ind (more (a v) = true))), (919, dn), (920, dc), (921, sl), (992, ((v % 2) + 1)), (993, (ownRow k t.1 a v)), (994, (firstCol k t.1 a v)), (1004, r), (1016, (ind (31 < l))), (1017, 1), (1018, 128)] F) :
    Go k d t a (n + 15) 1191 m 2 q [(10, 262144), (11, (M k)), (12, (N k)), (26, (Arr.tokenScale.addr k)), (27, (field k 1288 4)), (28, (Arr.weightScale.addr k)), (29, (field k 1304 4)), (192, (cx k t.1 % 2)), (193, (cy k t.1 % 2)), (209, (slice k t.1 a v)), (211, 1), (265, (ind (¬turned k))), (880, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (881, (32 * (l / 32))), (883, l), (884, l), (885, (((p + l / 32 * 2097152) % 4294967296))), (890, (adr (rk k t.1) (4 * l))), (895, 4398046774912), (896, (Arr.weightScale.addr k)), (897, (Arr.tokenScale.addr k)), (898, (v % 4)), (900, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (902, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (904, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (905, (v / 4 % 2)), (907, (v / 2 % 2)), (918, (ind (more (a v) = true))), (919, dn), (920, dc), (921, sl), (992, ((v % 2) + 1)), (993, (ownRow k t.1 a v)), (994, (firstCol k t.1 a v)), (995, ((N k + (2 ^ 32 - (firstCol k t.1 a v))) % 2 ^ 32)), (1003, u), (1004, r)] (scaleCol k t.1 (4 + l / 32) (l % 32) a v m ++ F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hfr : (ownRow k t.1 a v) % 128 = 0 ∧ (ownRow k t.1 a v) < 4294967296 := own_row
  have hfc : (firstCol k t.1 a v) % 128 = 0 ∧ (firstCol k t.1 a v) < 4294967296 := first_col
  have hz := h.sizes; have ht := h.scaleTop
  have e1 : 32 * (4 + l / 32 - 4) + l % 32 = l := by omega
  by_cases hU : Low (ownRow k t.1 a v) (M k) ∧ Low2 l ((N k + (2 ^ 32 - (firstCol k t.1 a v))) % 2 ^ 32)
  · rw [show scaleCol k t.1 (4 + l / 32) (l % 32) a v m = [⟨(v + 1), 0, 1199, m, .colOne ((firstCol k t.1 a v) + l), false⟩, ⟨(v + 1), 0, 1201, m, .stage l true, false⟩, ⟨(v + 1), 0, 1204, m, .barSync 1 128, false⟩] from by rw [scaleCol, e1, ite_eq_left hU]; rfl]
    refine Go.alu (pc := 1191) (ns := [(Arr.weightScale.addr k), 0]) (w := 0) h rfl rfl rfl rfl rfl ((a_eq ..).trans (ind_zero (by omega))) ?_
    refine Go.alu (pc := 1192) (ns := [(field k 1304 4)]) (w := (field k 1304 4)) h rfl rfl rfl rfl rfl rfl ?_
    refine Go.past (pc := 1193) h rfl rfl rfl rfl ?_
    refine Go.alu (pc := 1194) (ns := [l]) (w := l) h rfl rfl rfl rfl rfl ((a_cvt ..).trans (by omega)) ?_
    refine Go.alu (pc := 1195) (ns := [(M k), (ownRow k t.1 a v)]) (w := (ind (¬Low (ownRow k t.1 a v) (M k)))) h rfl rfl rfl rfl rfl (leLow (by omega) (by omega)) ?_
    refine Go.alu (pc := 1196) (ns := [l, ((N k + (2 ^ 32 - (firstCol k t.1 a v))) % 2 ^ 32)]) (w := (ind (¬Low2 l ((N k + (2 ^ 32 - (firstCol k t.1 a v))) % 2 ^ 32)))) h rfl rfl rfl rfl rfl (geLow2 hl (by omega)) ?_
    refine Go.alu (pc := 1197) (ns := [(ind (¬Low (ownRow k t.1 a v) (M k))), (ind (¬Low2 l ((N k + (2 ^ 32 - (firstCol k t.1 a v))) % 2 ^ 32)))]) (w := (ind (¬(Low (ownRow k t.1 a v) (M k) ∧ Low2 l ((N k + (2 ^ 32 - (firstCol k t.1 a v))) % 2 ^ 32))))) h rfl rfl rfl rfl rfl orNot ?_
    refine Go.past (pc := 1198) h rfl rfl rfl (ind_zero (not_not_intro hU)) ?_
    refine Go.colOne (pc := 1199) h rfl rfl rfl (by omega) (dV rfl hu.2 rfl) (eachCol h (fun hr => (hR hr).1) hu.1 hU.2) fun e1199 =>  ?_
    refine Go.alu (pc := 1200) (ns := [(32 * (l / 32)), 0]) (w := (ind (31 < l))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
    refine Go.stage (pc := 1201) (c := l) (e := e1199) h rfl rfl rfl (by omega) (dAt (c := 16896) rfl (by omega) (by omega) (by unfold scaleAt; omega)) rfl (fun _ => rfl) hl ?_
    refine Go.alu (pc := 1202) (ns := [1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu (pc := 1203) (ns := [128]) (w := 128) h rfl rfl rfl rfl rfl rfl ?_
    refine Go.barSync (pc := 1204) (id := 1) (c := 128) h rfl rfl rfl (by omega) rfl rfl rfl (by decide) ?_
    refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (26, (Arr.tokenScale.addr k)), (27, (field k 1288 4)), (28, (Arr.weightScale.addr k)), (29, (field k 1304 4)), (192, (cx k t.1 % 2)), (193, (cy k t.1 % 2)), (209, (slice k t.1 a v)), (211, 1), (265, (ind (¬turned k))), (880, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (881, (32 * (l / 32))), (883, l), (884, l), (885, (((p + l / 32 * 2097152) % 4294967296))), (890, (adr (rk k t.1) (4 * l))), (895, 4398046774912), (896, (Arr.weightScale.addr k)), (897, (Arr.tokenScale.addr k)), (898, (v % 4)), (900, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (902, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (904, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (905, (v / 4 % 2)), (907, (v / 2 % 2)), (918, (ind (more (a v) = true))), (919, dn), (920, dc), (921, sl), (992, ((v % 2) + 1)), (993, (ownRow k t.1 a v)), (994, (firstCol k t.1 a v)), (1004, r), (1016, (ind (31 < l))), (1017, 1), (1018, 128)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
    exact cont _ rfl rfl
  · rw [show scaleCol k t.1 (4 + l / 32) (l % 32) a v m = [⟨(v + 1), 0, 1201, m, .stage l false, false⟩, ⟨(v + 1), 0, 1204, m, .barSync 1 128, false⟩] from by rw [scaleCol, e1, ite_eq_right hU]; rfl]
    refine Go.mono (n := n + 14) ?_ (by omega)
    refine Go.alu (pc := 1191) (ns := [(Arr.weightScale.addr k), 0]) (w := 0) h rfl rfl rfl rfl rfl ((a_eq ..).trans (ind_zero (by omega))) ?_
    refine Go.alu (pc := 1192) (ns := [(field k 1304 4)]) (w := (field k 1304 4)) h rfl rfl rfl rfl rfl rfl ?_
    refine Go.past (pc := 1193) h rfl rfl rfl rfl ?_
    refine Go.alu (pc := 1194) (ns := [l]) (w := l) h rfl rfl rfl rfl rfl ((a_cvt ..).trans (by omega)) ?_
    refine Go.alu (pc := 1195) (ns := [(M k), (ownRow k t.1 a v)]) (w := (ind (¬Low (ownRow k t.1 a v) (M k)))) h rfl rfl rfl rfl rfl (leLow (by omega) (by omega)) ?_
    refine Go.alu (pc := 1196) (ns := [l, ((N k + (2 ^ 32 - (firstCol k t.1 a v))) % 2 ^ 32)]) (w := (ind (¬Low2 l ((N k + (2 ^ 32 - (firstCol k t.1 a v))) % 2 ^ 32)))) h rfl rfl rfl rfl rfl (geLow2 hl (by omega)) ?_
    refine Go.alu (pc := 1197) (ns := [(ind (¬Low (ownRow k t.1 a v) (M k))), (ind (¬Low2 l ((N k + (2 ^ 32 - (firstCol k t.1 a v))) % 2 ^ 32)))]) (w := (ind (¬(Low (ownRow k t.1 a v) (M k) ∧ Low2 l ((N k + (2 ^ 32 - (firstCol k t.1 a v))) % 2 ^ 32))))) h rfl rfl rfl rfl rfl orNot ?_
    refine Go.taken (pc := 1198) h rfl rfl rfl (ind_ne.2 hU) ?_
    refine Go.alu (pc := 1200) (ns := [(32 * (l / 32)), 0]) (w := (ind (31 < l))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
    refine Go.stage (pc := 1201) (c := l) (e := (field k 1304 4)) h rfl rfl rfl (by omega) (dAt (c := 16896) rfl (by omega) (by omega) (by unfold scaleAt; omega)) rfl nofun hl ?_
    refine Go.alu (pc := 1202) (ns := [1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu (pc := 1203) (ns := [128]) (w := 128) h rfl rfl rfl rfl rfl rfl ?_
    refine Go.barSync (pc := 1204) (id := 1) (c := 128) h rfl rfl rfl (by omega) rfl rfl rfl (by decide) ?_
    refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (26, (Arr.tokenScale.addr k)), (27, (field k 1288 4)), (28, (Arr.weightScale.addr k)), (29, (field k 1304 4)), (192, (cx k t.1 % 2)), (193, (cy k t.1 % 2)), (209, (slice k t.1 a v)), (211, 1), (265, (ind (¬turned k))), (880, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (881, (32 * (l / 32))), (883, l), (884, l), (885, (((p + l / 32 * 2097152) % 4294967296))), (890, (adr (rk k t.1) (4 * l))), (895, 4398046774912), (896, (Arr.weightScale.addr k)), (897, (Arr.tokenScale.addr k)), (898, (v % 4)), (900, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (902, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (904, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (905, (v / 4 % 2)), (907, (v / 2 % 2)), (918, (ind (more (a v) = true))), (919, dn), (920, dc), (921, sl), (992, ((v % 2) + 1)), (993, (ownRow k t.1 a v)), (994, (firstCol k t.1 a v)), (1004, r), (1016, (ind (31 < l))), (1017, 1), (1018, 128)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
    exact cont _ rfl rfl

end
end Lachesis.GemmSgl
