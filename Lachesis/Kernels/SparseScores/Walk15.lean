import Kernels.SparseScores.Walk

/-! # Warp 15: the products

Written by `scripts/walk15.py`. -/

namespace Lachesis.SparseScores.Pf.Trip
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {n m : Nat} {F : List Entry}

set_option maxHeartbeats 1000000 in
theorem w15_head0 (h : Setup k d) {B i : Nat} (hB : B = t.1.val + 148 * i) (hb : B < pairs k) {j : Nat} (hm : m = 5) (hz0 : sp k t.1 i = 0)
    (cont : Gonv k d t 355 m (fun v102 => [(159, (adr (8 * (i % 3)))), (131, (B + 148)), (4, (keys k)), (102, v102), (111, (pairs k)), (113, (k.arg 3)), (114, (k.arg 4)), (115, (rows k - 1)), (116, 384), (117, 396), (118, 128), (119, 256), (122, 64), (125, 3136), (127, (i / 3 % 2)), (128, (i % 3)), (129, (j / 3 % 2)), (130, (j % 3)), (126, (j % 2))]) F) :
    Gonv k d t 182 m (fun v102 => [(4, (keys k)), (102, v102), (111, (pairs k)), (113, (k.arg 3)), (114, (k.arg 4)), (115, (rows k - 1)), (116, 384), (117, 396), (118, 128), (119, 256), (122, 64), (125, 3136), (127, (i / 3 % 2)), (128, (i % 3)), (129, (j / 3 % 2)), (130, (j % 3)), (126, (j % 2)), (14, B)]) (head15 k t.1 i ++ F) := by
  obtain ⟨n, cont⟩ := cont
  have hsm := small h; have hr0 := rowOf_lt h B 0; have hr1 := rowOf_lt h B 1; have hs0 := span_ok h B 0; have hs1 := span_ok h B 1; have hlo := lo_eq (k := k) B; have hhi := hi_eq (k := k) B; have hpp := pairs_eq (k := k); have hS := sp_small h t.1 i
  have hf : k.arg 3 + 4 * rows k ≤ 2 ^ 64 := addr_lt h .first; have hl : k.arg 4 + 4 * rows k ≤ 2 ^ 64 := addr_lt h .last
  have hsp := sp_eq (k := k) t.1 i; rw [← hB] at hsp
  have hs : (sp k t.1 i = 0) = True := eq_true hz0
  simp only [head15, hs, ↓reduceIte, List.cons_append, List.nil_append, List.append_assoc]
  refine ⟨n + 37, fun v102 hv => ?_⟩
  refine Go.alu (pc := 182) (ns := [B, 148]) (w := (B + 148)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 183) (ns := [B, 1]) (w := (2 * B)) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 2) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 184) (ns := [(2 * B), (rows k - 1)]) (w := (rowOf k B 0)) (h.text t) rfl rfl rfl rfl rfl ((a_min (by omega) (by omega)).trans (by unfold rowOf; omega)) ?_
  refine Go.alu (pc := 185) (ns := [(rowOf k B 0), 4]) (w := (4 * (rowOf k B 0))) (h.text t) rfl rfl rfl rfl rfl ((a_wide (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 186) (ns := [(k.arg 3), (4 * (rowOf k B 0))]) (w := ((k.arg 3) + 4 * (rowOf k B 0))) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.first_ (pc := 187) (B := B) (z := 0) h rfl rfl (dV rfl (by omega) rfl) (by omega) ?_
  refine Go.alu (pc := 188) (ns := [(first k (rowOf k B 0)), (keys k)]) (w := (first k (rowOf k B 0))) (h.text t) rfl rfl rfl rfl rfl ((a_min (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 189) (ns := [(k.arg 4), (4 * (rowOf k B 0))]) (w := ((k.arg 4) + 4 * (rowOf k B 0))) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.last_ (pc := 190) (B := B) (z := 0) h rfl rfl (dV rfl (by omega) rfl) (by omega) ?_
  refine Go.alu (pc := 191) (ns := [(last k (rowOf k B 0)), (keys k)]) (w := (last k (rowOf k B 0))) (h.text t) rfl rfl rfl rfl rfl ((a_min (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 192) (ns := [(2 * B), 1]) (w := (2 * B + 1)) (h.text t) rfl rfl rfl rfl rfl (a_or1 (by omega)) ?_
  refine Go.alu (pc := 193) (ns := [(2 * B + 1), (rows k - 1)]) (w := (rowOf k B 1)) (h.text t) rfl rfl rfl rfl rfl ((a_min (by omega) (by omega)).trans (by unfold rowOf; omega)) ?_
  refine Go.alu (pc := 194) (ns := [(rowOf k B 1), 4]) (w := (4 * (rowOf k B 1))) (h.text t) rfl rfl rfl rfl rfl ((a_wide (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 195) (ns := [(k.arg 3), (4 * (rowOf k B 1))]) (w := ((k.arg 3) + 4 * (rowOf k B 1))) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.first_ (pc := 196) (B := B) (z := 1) h rfl rfl (dV rfl (by omega) rfl) (by omega) ?_
  refine Go.alu (pc := 197) (ns := [(first k (rowOf k B 1)), (keys k)]) (w := (ind ((first k (rowOf k B 1)) % 2 ^ 32 < keys k % 2 ^ 32))) (h.text t) rfl rfl rfl rfl rfl (a_ltu ..) ?_
  refine Go.sel (b' := [(146, (ind ((first k (rowOf k B 1)) % 2 ^ 32 < keys k % 2 ^ 32))), (145, (first k (rowOf k B 1))), (143, (4 * (rowOf k B 1))), (140, (last k (rowOf k B 0))), (137, (first k (rowOf k B 0))), (131, (B + 148)), (4, (keys k)), (102, v102), (111, (pairs k)), (113, (k.arg 3)), (114, (k.arg 4)), (115, (rows k - 1)), (116, 384), (117, 396), (118, 128), (119, 256), (122, 64), (125, 3136), (127, (i / 3 % 2)), (128, (i % 3)), (129, (j / 3 % 2)), (130, (j % 3)), (126, (j % 2))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 198) (ns := [(first k (rowOf k B 0)), (first k (rowOf k B 1))]) (w := (min (first k (rowOf k B 0)) (first k (rowOf k B 1)))) (h.text t) rfl rfl rfl rfl rfl ((a_min (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 199) (ns := [(min (first k (rowOf k B 0)) (first k (rowOf k B 1))), (first k (rowOf k B 0)), (ind ((first k (rowOf k B 1)) % 2 ^ 32 < keys k % 2 ^ 32))]) (w := (min (first k (rowOf k B 0)) (first k (rowOf k B 1)))) (h.text t) rfl rfl rfl rfl rfl ((a_sel_ind ..).trans (by split <;> omega)) ?_
  refine Go.alu (pc := 200) (ns := [(k.arg 4), (4 * (rowOf k B 1))]) (w := ((k.arg 4) + 4 * (rowOf k B 1))) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.last_ (pc := 201) (B := B) (z := 1) h rfl rfl (dV rfl (by omega) rfl) (by omega) ?_
  refine Go.alu (pc := 202) (ns := [(last k (rowOf k B 1)), (keys k)]) (w := (ind ((last k (rowOf k B 1)) % 2 ^ 32 < keys k % 2 ^ 32))) (h.text t) rfl rfl rfl rfl rfl (a_ltu ..) ?_
  refine Go.alu (pc := 203) (ns := [(last k (rowOf k B 0)), (last k (rowOf k B 1))]) (w := (max (last k (rowOf k B 0)) (last k (rowOf k B 1)))) (h.text t) rfl rfl rfl rfl rfl (a_max (by omega) (by omega)) ?_
  refine Go.alu (pc := 204) (ns := [(max (last k (rowOf k B 0)) (last k (rowOf k B 1))), (keys k), (ind ((last k (rowOf k B 1)) % 2 ^ 32 < keys k % 2 ^ 32))]) (w := (hi k B)) (h.text t) rfl rfl rfl rfl rfl ((a_sel_ind ..).trans (by split <;> omega)) ?_
  refine Go.alu (pc := 205) (ns := [(min (first k (rowOf k B 0)) (first k (rowOf k B 1))), 4294967292]) (w := (lo k B)) (h.text t) rfl rfl rfl rfl rfl ((a_four (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 206) (ns := [(hi k B), (lo k B)]) (w := (hi k B - lo k B)) (h.text t) rfl rfl rfl rfl rfl (a_sub_nat (by omega) (by omega)) ?_
  refine Go.alu (pc := 207) (ns := [(hi k B - lo k B), 383]) (w := ((hi k B - lo k B) + 383)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 208) (ns := [(i % 3), 3]) (w := (8 * (i % 3))) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 209) (ns := [0 + 1024]) (w := (adr 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 210) (ns := [(adr 0), (8 * (i % 3))]) (w := (adr (8 * (i % 3)))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 211) (ns := [(adr (8 * (i % 3))), 203520]) (w := (adr (8 * (i % 3) + 203520))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 212) (ns := [10000000]) (w := 10000000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 213) (o := (8 * (i % 3) + 203520)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) rfl rfl (by unfold smBytes; omega) (by simp only [qF, sfqF, qE, kvF, sfkF, kvE, tF, tE] <;> omega) (odd_not (by omega)) ?_
  refine Go.sel (b' := [(159, (adr (8 * (i % 3)))), (156, ((hi k B - lo k B) + 383)), (131, (B + 148)), (4, (keys k)), (102, v102), (111, (pairs k)), (113, (k.arg 3)), (114, (k.arg 4)), (115, (rows k - 1)), (116, 384), (117, 396), (118, 128), (119, 256), (122, 64), (125, 3136), (127, (i / 3 % 2)), (128, (i % 3)), (129, (j / 3 % 2)), (130, (j % 3)), (126, (j % 2))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.fence (pc := 214) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 215) (ns := [(i % 3), 2]) (w := (4 * (i % 3))) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 4) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 216) (ns := [384, (4 * (i % 3))]) (w := (4 * (i % 3) + 384)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 217) (ns := [((hi k B - lo k B) + 383), 384]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_ltu ..).trans (ind_one (by omega))) ?_
  refine Go.taken (pc := 218) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(159, (adr (8 * (i % 3)))), (131, (B + 148)), (4, (keys k)), (102, v102), (111, (pairs k)), (113, (k.arg 3)), (114, (k.arg 4)), (115, (rows k - 1)), (116, 384), (117, 396), (118, 128), (119, 256), (122, 64), (125, 3136), (127, (i / 3 % 2)), (128, (i % 3)), (129, (j / 3 % 2)), (130, (j % 3)), (126, (j % 2))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont v102 hv

set_option maxHeartbeats 1000000 in
theorem w15_head1 (h : Setup k d) {B i : Nat} (hB : B = t.1.val + 148 * i) (hb : B < pairs k) {j : Nat} (hm : m = 5) (hz0 : 0 < sp k t.1 i)
    (cont : Gonv k d t 241 m (fun v102 => [(186, (j % 3)), (185, (j / 3 % 2)), (184, 0), (183, (((1024 * (i % 3) + 70) + 2 ^ 32 * hiDesc))), (181, (((1024 * (i % 3) + 68) + 2 ^ 32 * hiDesc))), (179, (((1024 * (i % 3) + 66) + 2 ^ 32 * hiDesc))), (177, (((1024 * (i % 3) + 64) + 2 ^ 32 * hiDesc))), (175, (sp k t.1 i)), (164, (4 * (i % 3) + 384)), (159, (adr (8 * (i % 3)))), (131, (B + 148)), (4, (keys k)), (102, v102), (111, (pairs k)), (113, (k.arg 3)), (114, (k.arg 4)), (115, (rows k - 1)), (116, 384), (117, 396), (118, 128), (119, 256), (122, 64), (125, 3136), (127, (i / 3 % 2)), (128, (i % 3)), (126, (j % 2))]) F) :
    Gonv k d t 182 m (fun v102 => [(4, (keys k)), (102, v102), (111, (pairs k)), (113, (k.arg 3)), (114, (k.arg 4)), (115, (rows k - 1)), (116, 384), (117, 396), (118, 128), (119, 256), (122, 64), (125, 3136), (127, (i / 3 % 2)), (128, (i % 3)), (129, (j / 3 % 2)), (130, (j % 3)), (126, (j % 2)), (14, B)]) (head15 k t.1 i ++ F) := by
  obtain ⟨n, cont⟩ := cont
  have hsm := small h; have hr0 := rowOf_lt h B 0; have hr1 := rowOf_lt h B 1; have hs0 := span_ok h B 0; have hs1 := span_ok h B 1; have hlo := lo_eq (k := k) B; have hhi := hi_eq (k := k) B; have hpp := pairs_eq (k := k); have hS := sp_small h t.1 i
  have hf : k.arg 3 + 4 * rows k ≤ 2 ^ 64 := addr_lt h .first; have hl : k.arg 4 + 4 * rows k ≤ 2 ^ 64 := addr_lt h .last
  have hsp := sp_eq (k := k) t.1 i; rw [← hB] at hsp
  have hs : (sp k t.1 i = 0) = False := eq_false (by omega)
  simp only [head15, hs, ↓reduceIte, List.cons_append, List.nil_append, List.append_assoc]
  refine ⟨n + 59, fun v102 hv => ?_⟩
  refine Go.alu (pc := 182) (ns := [B, 148]) (w := (B + 148)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 183) (ns := [B, 1]) (w := (2 * B)) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 2) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 184) (ns := [(2 * B), (rows k - 1)]) (w := (rowOf k B 0)) (h.text t) rfl rfl rfl rfl rfl ((a_min (by omega) (by omega)).trans (by unfold rowOf; omega)) ?_
  refine Go.alu (pc := 185) (ns := [(rowOf k B 0), 4]) (w := (4 * (rowOf k B 0))) (h.text t) rfl rfl rfl rfl rfl ((a_wide (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 186) (ns := [(k.arg 3), (4 * (rowOf k B 0))]) (w := ((k.arg 3) + 4 * (rowOf k B 0))) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.first_ (pc := 187) (B := B) (z := 0) h rfl rfl (dV rfl (by omega) rfl) (by omega) ?_
  refine Go.alu (pc := 188) (ns := [(first k (rowOf k B 0)), (keys k)]) (w := (first k (rowOf k B 0))) (h.text t) rfl rfl rfl rfl rfl ((a_min (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 189) (ns := [(k.arg 4), (4 * (rowOf k B 0))]) (w := ((k.arg 4) + 4 * (rowOf k B 0))) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.last_ (pc := 190) (B := B) (z := 0) h rfl rfl (dV rfl (by omega) rfl) (by omega) ?_
  refine Go.alu (pc := 191) (ns := [(last k (rowOf k B 0)), (keys k)]) (w := (last k (rowOf k B 0))) (h.text t) rfl rfl rfl rfl rfl ((a_min (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 192) (ns := [(2 * B), 1]) (w := (2 * B + 1)) (h.text t) rfl rfl rfl rfl rfl (a_or1 (by omega)) ?_
  refine Go.alu (pc := 193) (ns := [(2 * B + 1), (rows k - 1)]) (w := (rowOf k B 1)) (h.text t) rfl rfl rfl rfl rfl ((a_min (by omega) (by omega)).trans (by unfold rowOf; omega)) ?_
  refine Go.alu (pc := 194) (ns := [(rowOf k B 1), 4]) (w := (4 * (rowOf k B 1))) (h.text t) rfl rfl rfl rfl rfl ((a_wide (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 195) (ns := [(k.arg 3), (4 * (rowOf k B 1))]) (w := ((k.arg 3) + 4 * (rowOf k B 1))) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.first_ (pc := 196) (B := B) (z := 1) h rfl rfl (dV rfl (by omega) rfl) (by omega) ?_
  refine Go.alu (pc := 197) (ns := [(first k (rowOf k B 1)), (keys k)]) (w := (ind ((first k (rowOf k B 1)) % 2 ^ 32 < keys k % 2 ^ 32))) (h.text t) rfl rfl rfl rfl rfl (a_ltu ..) ?_
  refine Go.sel (b' := [(146, (ind ((first k (rowOf k B 1)) % 2 ^ 32 < keys k % 2 ^ 32))), (145, (first k (rowOf k B 1))), (143, (4 * (rowOf k B 1))), (140, (last k (rowOf k B 0))), (137, (first k (rowOf k B 0))), (131, (B + 148)), (4, (keys k)), (102, v102), (111, (pairs k)), (113, (k.arg 3)), (114, (k.arg 4)), (115, (rows k - 1)), (116, 384), (117, 396), (118, 128), (119, 256), (122, 64), (125, 3136), (127, (i / 3 % 2)), (128, (i % 3)), (129, (j / 3 % 2)), (130, (j % 3)), (126, (j % 2))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 198) (ns := [(first k (rowOf k B 0)), (first k (rowOf k B 1))]) (w := (min (first k (rowOf k B 0)) (first k (rowOf k B 1)))) (h.text t) rfl rfl rfl rfl rfl ((a_min (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 199) (ns := [(min (first k (rowOf k B 0)) (first k (rowOf k B 1))), (first k (rowOf k B 0)), (ind ((first k (rowOf k B 1)) % 2 ^ 32 < keys k % 2 ^ 32))]) (w := (min (first k (rowOf k B 0)) (first k (rowOf k B 1)))) (h.text t) rfl rfl rfl rfl rfl ((a_sel_ind ..).trans (by split <;> omega)) ?_
  refine Go.alu (pc := 200) (ns := [(k.arg 4), (4 * (rowOf k B 1))]) (w := ((k.arg 4) + 4 * (rowOf k B 1))) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.last_ (pc := 201) (B := B) (z := 1) h rfl rfl (dV rfl (by omega) rfl) (by omega) ?_
  refine Go.alu (pc := 202) (ns := [(last k (rowOf k B 1)), (keys k)]) (w := (ind ((last k (rowOf k B 1)) % 2 ^ 32 < keys k % 2 ^ 32))) (h.text t) rfl rfl rfl rfl rfl (a_ltu ..) ?_
  refine Go.alu (pc := 203) (ns := [(last k (rowOf k B 0)), (last k (rowOf k B 1))]) (w := (max (last k (rowOf k B 0)) (last k (rowOf k B 1)))) (h.text t) rfl rfl rfl rfl rfl (a_max (by omega) (by omega)) ?_
  refine Go.alu (pc := 204) (ns := [(max (last k (rowOf k B 0)) (last k (rowOf k B 1))), (keys k), (ind ((last k (rowOf k B 1)) % 2 ^ 32 < keys k % 2 ^ 32))]) (w := (hi k B)) (h.text t) rfl rfl rfl rfl rfl ((a_sel_ind ..).trans (by split <;> omega)) ?_
  refine Go.alu (pc := 205) (ns := [(min (first k (rowOf k B 0)) (first k (rowOf k B 1))), 4294967292]) (w := (lo k B)) (h.text t) rfl rfl rfl rfl rfl ((a_four (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 206) (ns := [(hi k B), (lo k B)]) (w := (hi k B - lo k B)) (h.text t) rfl rfl rfl rfl rfl (a_sub_nat (by omega) (by omega)) ?_
  refine Go.alu (pc := 207) (ns := [(hi k B - lo k B), 383]) (w := ((hi k B - lo k B) + 383)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 208) (ns := [(i % 3), 3]) (w := (8 * (i % 3))) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 209) (ns := [0 + 1024]) (w := (adr 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 210) (ns := [(adr 0), (8 * (i % 3))]) (w := (adr (8 * (i % 3)))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 211) (ns := [(adr (8 * (i % 3))), 203520]) (w := (adr (8 * (i % 3) + 203520))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 212) (ns := [10000000]) (w := 10000000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 213) (o := (8 * (i % 3) + 203520)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) rfl rfl (by unfold smBytes; omega) (by simp only [qF, sfqF, qE, kvF, sfkF, kvE, tF, tE] <;> omega) (odd_not (by omega)) ?_
  refine Go.sel (b' := [(159, (adr (8 * (i % 3)))), (156, ((hi k B - lo k B) + 383)), (131, (B + 148)), (4, (keys k)), (102, v102), (111, (pairs k)), (113, (k.arg 3)), (114, (k.arg 4)), (115, (rows k - 1)), (116, 384), (117, 396), (118, 128), (119, 256), (122, 64), (125, 3136), (127, (i / 3 % 2)), (128, (i % 3)), (129, (j / 3 % 2)), (130, (j % 3)), (126, (j % 2))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.fence (pc := 214) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 215) (ns := [(i % 3), 2]) (w := (4 * (i % 3))) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 4) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 216) (ns := [384, (4 * (i % 3))]) (w := (4 * (i % 3) + 384)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 217) (ns := [((hi k B - lo k B) + 383), 384]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_ltu ..).trans (ind_zero (by omega))) ?_
  refine Go.past (pc := 218) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 219) (ns := [(i % 3), 10]) (w := (1024 * (i % 3))) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 1024) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 220) (ns := [(1024 * (i % 3)), 64]) (w := (1024 * (i % 3) + 64)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 221) (ns := [(i % 3), 504, (adr (8 * (i % 3)))]) (w := (adr (512 * (i % 3)))) (h.text t) rfl rfl rfl rfl rfl (sMad (by omega) (by omega)) ?_
  refine Go.alu (pc := 222) (ns := [(adr (512 * (i % 3))), 196608]) (w := (adr (512 * (i % 3) + 196608))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 223) (ns := [(adr (512 * (i % 3) + 196608)), 4]) (w := (32 * (i % 3) + 12352)) (h.text t) rfl rfl rfl rfl rfl (sShr (by omega) (by omega)) ?_
  refine Go.alu (pc := 224) (ns := [(32 * (i % 3) + 12352), 16352]) (w := (32 * (i % 3) + 12352)) (h.text t) rfl rfl rfl rfl rfl (aLow5 (z := ((i % 3) + 386)) (by omega) (by omega)) ?_
  refine Go.alu (pc := 225) (ns := [(32 * (i % 3) + 12352)]) (w := (32 * (i % 3) + 12352)) (h.text t) rfl rfl rfl rfl rfl (cvt_small (by omega)) ?_
  refine Go.alu (pc := 226) (ns := [(32 * (i % 3) + 12352), 70403103916032]) (w := (((32 * (i % 3) + 12352) + cpHi))) (h.text t) rfl rfl rfl rfl rfl (orHi (by omega)) ?_
  refine Go.cp (pc := 227) (o := 196608 + 512 * (i % 3)) (st := 16 * (12352 + 32 * (i % 3))) (V := 12352 + 32 * (i % 3) + cpHi) (col := 384 + 4 * (i % 3)) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) (vEq rfl (by omega)) (sfq_desc (s := i % 3) (by omega)) (by omega) (by omega) (by omega) (by simp only [qAt, kvAt, sfqAt, sfkAt, wtAt] <;> omega) (by omega) ?_
  refine Go.alu (pc := 228) (ns := [((hi k B - lo k B) + 383), 2863311531]) (w := (((hi k B - lo k B + 383) * 2863311531 / 4294967296))) (h.text t) rfl rfl rfl rfl rfl (a_hi (by omega)) ?_
  refine Go.alu (pc := 229) (ns := [(((hi k B - lo k B + 383) * 2863311531 / 4294967296)), 8]) (w := (sp k t.1 i)) (h.text t) rfl rfl rfl rfl rfl ((a_384s (by omega)).trans hsp.symm) ?_
  refine Go.sel (b' := [(175, (sp k t.1 i)), (167, (1024 * (i % 3) + 64)), (164, (4 * (i % 3) + 384)), (159, (adr (8 * (i % 3)))), (131, (B + 148)), (4, (keys k)), (102, v102), (111, (pairs k)), (113, (k.arg 3)), (114, (k.arg 4)), (115, (rows k - 1)), (116, 384), (117, 396), (118, 128), (119, 256), (122, 64), (125, 3136), (127, (i / 3 % 2)), (128, (i % 3)), (129, (j / 3 % 2)), (130, (j % 3)), (126, (j % 2))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 230) (ns := [1073758272]) (w := 1073758272) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 231) (ns := [(1024 * (i % 3) + 64), 1073758272]) (w := (((1024 * (i % 3) + 64) + 2 ^ 32 * hiDesc))) (h.text t) rfl rfl rfl rfl rfl (packHi (by omega)) ?_
  refine Go.alu (pc := 232) (ns := [(1024 * (i % 3) + 64), 2]) (w := (1024 * (i % 3) + 66)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 233) (ns := [(1024 * (i % 3) + 66), 1073758272]) (w := (((1024 * (i % 3) + 66) + 2 ^ 32 * hiDesc))) (h.text t) rfl rfl rfl rfl rfl (packHi (by omega)) ?_
  refine Go.alu (pc := 234) (ns := [(1024 * (i % 3) + 64), 4]) (w := (1024 * (i % 3) + 68)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 235) (ns := [(1024 * (i % 3) + 68), 1073758272]) (w := (((1024 * (i % 3) + 68) + 2 ^ 32 * hiDesc))) (h.text t) rfl rfl rfl rfl rfl (packHi (by omega)) ?_
  refine Go.alu (pc := 236) (ns := [(1024 * (i % 3) + 64), 6]) (w := (1024 * (i % 3) + 70)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 237) (ns := [(1024 * (i % 3) + 70), 1073758272]) (w := (((1024 * (i % 3) + 70) + 2 ^ 32 * hiDesc))) (h.text t) rfl rfl rfl rfl rfl (packHi (by omega)) ?_
  refine Go.alu (pc := 238) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 239) (ns := [(j / 3 % 2)]) (w := (j / 3 % 2)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 240) (ns := [(j % 3)]) (w := (j % 3)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(186, (j % 3)), (185, (j / 3 % 2)), (184, 0), (183, (((1024 * (i % 3) + 70) + 2 ^ 32 * hiDesc))), (181, (((1024 * (i % 3) + 68) + 2 ^ 32 * hiDesc))), (179, (((1024 * (i % 3) + 66) + 2 ^ 32 * hiDesc))), (177, (((1024 * (i % 3) + 64) + 2 ^ 32 * hiDesc))), (175, (sp k t.1 i)), (164, (4 * (i % 3) + 384)), (159, (adr (8 * (i % 3)))), (131, (B + 148)), (4, (keys k)), (102, v102), (111, (pairs k)), (113, (k.arg 3)), (114, (k.arg 4)), (115, (rows k - 1)), (116, 384), (117, 396), (118, 128), (119, 256), (122, 64), (125, 3136), (127, (i / 3 % 2)), (128, (i % 3)), (126, (j % 2))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont v102 hv

set_option maxHeartbeats 4000000 in
theorem w15_split (h : Setup k d) {B i : Nat} {j q : Nat} (hm : m = 5)
    (cont : Gonv k d t 350 m (fun v102 => [(126, ((j + 1) % 2)), (129, ((j + 1) / 3 % 2)), (130, ((j + 1) % 3)), (184, q), (183, (((1024 * (i % 3) + 70) + 2 ^ 32 * hiDesc))), (181, (((1024 * (i % 3) + 68) + 2 ^ 32 * hiDesc))), (179, (((1024 * (i % 3) + 66) + 2 ^ 32 * hiDesc))), (177, (((1024 * (i % 3) + 64) + 2 ^ 32 * hiDesc))), (175, (sp k t.1 i)), (164, (4 * (i % 3) + 384)), (159, (adr (8 * (i % 3)))), (131, (B + 148)), (4, (keys k)), (102, v102), (111, (pairs k)), (113, (k.arg 3)), (114, (k.arg 4)), (115, (rows k - 1)), (116, 384), (117, 396), (118, 128), (119, 256), (122, 64), (125, 3136), (127, (i / 3 % 2)), (128, (i % 3))]) F) :
    Gonv k d t 241 m (fun v102 => [(186, (j % 3)), (185, (j / 3 % 2)), (184, q), (183, (((1024 * (i % 3) + 70) + 2 ^ 32 * hiDesc))), (181, (((1024 * (i % 3) + 68) + 2 ^ 32 * hiDesc))), (179, (((1024 * (i % 3) + 66) + 2 ^ 32 * hiDesc))), (177, (((1024 * (i % 3) + 64) + 2 ^ 32 * hiDesc))), (175, (sp k t.1 i)), (164, (4 * (i % 3) + 384)), (159, (adr (8 * (i % 3)))), (131, (B + 148)), (4, (keys k)), (102, v102), (111, (pairs k)), (113, (k.arg 3)), (114, (k.arg 4)), (115, (rows k - 1)), (116, 384), (117, 396), (118, 128), (119, 256), (122, 64), (125, 3136), (127, (i / 3 % 2)), (128, (i % 3)), (126, (j % 2))]) (split15 i j ++ F) := by
  obtain ⟨n, cont⟩ := cont
  have hx1 : ((1 : Nat) = 0) = False := by decide
  have hx2 : ((2 : Nat) = 0) = False := by decide
  simp only [split15, third, hx1, hx2, ↓reduceIte, List.cons_append, List.nil_append, List.append_assoc]
  refine ⟨n + 109, fun v102 hv => ?_⟩
  refine Go.alu (pc := 241) (ns := [(j % 3), 1]) (w := ((j % 3) + 1)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 242) (ns := [((j % 3) + 1), 2]) (w := (ind (j % 3 = 2))) (h.text t) rfl rfl rfl rfl rfl st_gt ?_
  refine Go.alu (pc := 243) (ns := [(j % 3), 4294967294]) (w := ((j % 3 + 4294967294) % 4294967296)) (h.text t) rfl rfl rfl rfl rfl (a_add ..) ?_
  refine Go.alu (pc := 244) (ns := [((j % 3 + 4294967294) % 4294967296), ((j % 3) + 1), (ind (j % 3 = 2))]) (w := ((j + 1) % 3)) (h.text t) rfl rfl rfl rfl rfl st_sel ?_
  refine Go.alu (pc := 245) (ns := [1, 0, (ind (j % 3 = 2))]) (w := (ind (j % 3 = 2))) (h.text t) rfl rfl rfl rfl rfl pa_sel ?_
  refine Go.alu (pc := 246) (ns := [(j / 3 % 2), (ind (j % 3 = 2))]) (w := ((j + 1) / 3 % 2)) (h.text t) rfl rfl rfl rfl rfl pa_xor ?_
  refine Go.alu (pc := 247) (ns := [(j % 3), 3]) (w := (8 * (j % 3))) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 248) (ns := [0 + 1024]) (w := (adr 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 249) (ns := [(adr 0), (8 * (j % 3))]) (w := (adr (8 * (j % 3)))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 250) (ns := [(adr (8 * (j % 3))), 203592]) (w := (adr (8 * (j % 3) + 203592))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 251) (ns := [10000000]) (w := 10000000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 252) (o := (8 * (j % 3) + 203592)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) rfl rfl (by unfold smBytes; omega) (by simp only [qF, sfqF, qE, kvF, sfkF, kvE, tF, tE] <;> omega) (odd_not (by omega)) ?_
  refine Go.alu (pc := 253) (ns := [(j % 3), 3072, 3136]) (w := (3072 * (j % 3) + 3136)) (h.text t) rfl rfl rfl rfl rfl ((a_mad ..).trans (by omega)) ?_
  refine Go.alu (pc := 254) (ns := [(j % 3), 12, 396]) (w := (12 * (j % 3) + 396)) (h.text t) rfl rfl rfl rfl rfl ((a_mad ..).trans (by omega)) ?_
  refine Go.alu (pc := 255) (ns := [(j % 2), 1]) (w := ((j + 1) % 2)) (h.text t) rfl rfl rfl rfl rfl pa_flip ?_
  refine Go.alu (pc := 256) (ns := [(j % 3), 1528, (adr (8 * (j % 3)))]) (w := (adr (1536 * (j % 3)))) (h.text t) rfl rfl rfl rfl rfl (sMad (by omega) (by omega)) ?_
  refine Go.sel (b' := [(199, (adr (1536 * (j % 3)))), (126, ((j + 1) % 2)), (198, (12 * (j % 3) + 396)), (197, (3072 * (j % 3) + 3136)), (195, 10000000), (193, (adr (8 * (j % 3)))), (192, (adr 0)), (129, ((j + 1) / 3 % 2)), (130, ((j + 1) % 3)), (184, q), (183, (((1024 * (i % 3) + 70) + 2 ^ 32 * hiDesc))), (181, (((1024 * (i % 3) + 68) + 2 ^ 32 * hiDesc))), (179, (((1024 * (i % 3) + 66) + 2 ^ 32 * hiDesc))), (177, (((1024 * (i % 3) + 64) + 2 ^ 32 * hiDesc))), (175, (sp k t.1 i)), (164, (4 * (i % 3) + 384)), (159, (adr (8 * (i % 3)))), (131, (B + 148)), (4, (keys k)), (102, v102), (111, (pairs k)), (113, (k.arg 3)), (114, (k.arg 4)), (115, (rows k - 1)), (116, 384), (117, 396), (118, 128), (119, 256), (122, 64), (125, 3136), (127, (i / 3 % 2)), (128, (i % 3))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 257) (ns := [(adr (1536 * (j % 3))), 198144]) (w := (adr (1536 * (j % 3) + 198144))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 258) (ns := [(adr 0), 203688]) (w := (adr 203688)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.wait (pc := 259) (o := 203688) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) rfl rfl (by unfold smBytes; omega) (by simp only [qF, sfqF, qE, kvF, sfkF, kvE, tF, tE] <;> omega) (odd_not (by omega)) ?_
  refine Go.fence (pc := 260) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 261) (ns := [(adr (1536 * (j % 3) + 198144)), 4]) (w := (96 * (j % 3) + 12448)) (h.text t) rfl rfl rfl rfl rfl (sShr (by omega) (by omega)) ?_
  refine Go.alu (pc := 262) (ns := [(96 * (j % 3) + 12448), 16352]) (w := (96 * (j % 3) + 12448)) (h.text t) rfl rfl rfl rfl rfl (aLow5 (z := (3 * (j % 3) + 389)) (by omega) (by omega)) ?_
  refine Go.alu (pc := 263) (ns := [(96 * (j % 3) + 12448)]) (w := (96 * (j % 3) + 12448)) (h.text t) rfl rfl rfl rfl rfl (cvt_small (by omega)) ?_
  refine Go.alu (pc := 264) (ns := [(96 * (j % 3) + 12448), 70403103916032]) (w := (((96 * (j % 3) + 12448) + cpHi))) (h.text t) rfl rfl rfl rfl rfl (orHi (by omega)) ?_
  refine Go.cp (pc := 265) (o := 198144 + 1536 * (j % 3) + 512 * 0) (st := 16 * (12448 + 96 * (j % 3) + 32 * 0)) (V := 12448 + 96 * (j % 3) + 32 * 0 + cpHi) (col := 396 + 12 * (j % 3)) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) (vEq rfl (by omega)) (sfk_desc (s := j % 3) (a := 0) (by omega) (by omega)) (by omega) (by omega) (by omega) (by simp only [qAt, kvAt, sfqAt, sfkAt, wtAt] <;> omega) (by omega) ?_
  refine Go.alu (pc := 266) (ns := [(adr (1536 * (j % 3))), 198656]) (w := (adr (1536 * (j % 3) + 198656))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 267) (ns := [(adr (1536 * (j % 3) + 198656)), 4]) (w := (96 * (j % 3) + 12480)) (h.text t) rfl rfl rfl rfl rfl (sShr (by omega) (by omega)) ?_
  refine Go.alu (pc := 268) (ns := [(96 * (j % 3) + 12480), 16383]) (w := (96 * (j % 3) + 12480)) (h.text t) rfl rfl rfl rfl rfl (aLow14 (by omega)) ?_
  refine Go.alu (pc := 269) (ns := [(96 * (j % 3) + 12480)]) (w := (96 * (j % 3) + 12480)) (h.text t) rfl rfl rfl rfl rfl (cvt_small (by omega)) ?_
  refine Go.alu (pc := 270) (ns := [(96 * (j % 3) + 12480), 70403103916032]) (w := (((96 * (j % 3) + 12480) + cpHi))) (h.text t) rfl rfl rfl rfl rfl (orHi (by omega)) ?_
  refine Go.alu (pc := 271) (ns := [(12 * (j % 3) + 396), 4]) (w := (12 * (j % 3) + 400)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.cp (pc := 272) (o := 198144 + 1536 * (j % 3) + 512 * 1) (st := 16 * (12448 + 96 * (j % 3) + 32 * 1)) (V := 12448 + 96 * (j % 3) + 32 * 1 + cpHi) (col := 400 + 12 * (j % 3)) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) (vEq rfl (by omega)) (sfk_desc (s := j % 3) (a := 1) (by omega) (by omega)) (by omega) (by omega) (by omega) (by simp only [qAt, kvAt, sfqAt, sfkAt, wtAt] <;> omega) (by omega) ?_
  refine Go.sel (b' := [(212, (12 * (j % 3) + 400)), (199, (adr (1536 * (j % 3)))), (126, ((j + 1) % 2)), (198, (12 * (j % 3) + 396)), (197, (3072 * (j % 3) + 3136)), (195, 10000000), (193, (adr (8 * (j % 3)))), (192, (adr 0)), (129, ((j + 1) / 3 % 2)), (130, ((j + 1) % 3)), (184, q), (183, (((1024 * (i % 3) + 70) + 2 ^ 32 * hiDesc))), (181, (((1024 * (i % 3) + 68) + 2 ^ 32 * hiDesc))), (179, (((1024 * (i % 3) + 66) + 2 ^ 32 * hiDesc))), (177, (((1024 * (i % 3) + 64) + 2 ^ 32 * hiDesc))), (175, (sp k t.1 i)), (164, (4 * (i % 3) + 384)), (159, (adr (8 * (i % 3)))), (131, (B + 148)), (4, (keys k)), (102, v102), (111, (pairs k)), (113, (k.arg 3)), (114, (k.arg 4)), (115, (rows k - 1)), (116, 384), (117, 396), (118, 128), (119, 256), (122, 64), (125, 3136), (127, (i / 3 % 2)), (128, (i % 3))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 273) (ns := [(adr (1536 * (j % 3))), 199168]) (w := (adr (1536 * (j % 3) + 199168))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 274) (ns := [(adr (1536 * (j % 3) + 199168)), 4]) (w := (96 * (j % 3) + 12512)) (h.text t) rfl rfl rfl rfl rfl (sShr (by omega) (by omega)) ?_
  refine Go.alu (pc := 275) (ns := [(96 * (j % 3) + 12512), 16383]) (w := (96 * (j % 3) + 12512)) (h.text t) rfl rfl rfl rfl rfl (aLow14 (by omega)) ?_
  refine Go.alu (pc := 276) (ns := [(96 * (j % 3) + 12512)]) (w := (96 * (j % 3) + 12512)) (h.text t) rfl rfl rfl rfl rfl (cvt_small (by omega)) ?_
  refine Go.alu (pc := 277) (ns := [(96 * (j % 3) + 12512), 70403103916032]) (w := (((96 * (j % 3) + 12512) + cpHi))) (h.text t) rfl rfl rfl rfl rfl (orHi (by omega)) ?_
  refine Go.alu (pc := 278) (ns := [(12 * (j % 3) + 396), 8]) (w := (12 * (j % 3) + 404)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.cp (pc := 279) (o := 198144 + 1536 * (j % 3) + 512 * 2) (st := 16 * (12448 + 96 * (j % 3) + 32 * 2)) (V := 12448 + 96 * (j % 3) + 32 * 2 + cpHi) (col := 404 + 12 * (j % 3)) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) (vEq rfl (by omega)) (sfk_desc (s := j % 3) (a := 2) (by omega) (by omega)) (by omega) (by omega) (by omega) (by simp only [qAt, kvAt, sfqAt, sfkAt, wtAt] <;> omega) (by omega) ?_
  refine Go.alu (pc := 280) (ns := [1073758272]) (w := 1073758272) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 281) (ns := [(3072 * (j % 3) + 3136), 1073758272]) (w := (((3072 * (j % 3) + 3136) + 2 ^ 32 * hiDesc))) (h.text t) rfl rfl rfl rfl rfl (packHi (by omega)) ?_
  refine Go.alu (pc := 282) (ns := [144703488]) (w := 144703488) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 283) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 284) (ns := [0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 285) (sq := (i % 3)) (sk := (j % 3)) (g := 0) (i := 0) (e := 0) h rfl rfl (by first | rfl | omega) rfl (by omega) rfl rfl rfl rfl (vEq rfl (by omega)) (vEq rfl (by omega)) (by omega) (by omega) (by omega) rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 286) (ns := [(3072 * (j % 3) + 3136), 2]) (w := (3072 * (j % 3) + 3138)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 287) (ns := [(3072 * (j % 3) + 3138), 1073758272]) (w := (((3072 * (j % 3) + 3138) + 2 ^ 32 * hiDesc))) (h.text t) rfl rfl rfl rfl rfl (packHi (by omega)) ?_
  refine Go.alu (pc := 288) (ns := [681574416]) (w := 681574416) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(226, 681574416), (225, (((3072 * (j % 3) + 3138) + 2 ^ 32 * hiDesc))), (222, 0), (221, 144703488), (219, 1073758272), (218, (12 * (j % 3) + 404)), (212, (12 * (j % 3) + 400)), (126, ((j + 1) % 2)), (198, (12 * (j % 3) + 396)), (197, (3072 * (j % 3) + 3136)), (195, 10000000), (193, (adr (8 * (j % 3)))), (192, (adr 0)), (129, ((j + 1) / 3 % 2)), (130, ((j + 1) % 3)), (184, q), (183, (((1024 * (i % 3) + 70) + 2 ^ 32 * hiDesc))), (181, (((1024 * (i % 3) + 68) + 2 ^ 32 * hiDesc))), (179, (((1024 * (i % 3) + 66) + 2 ^ 32 * hiDesc))), (177, (((1024 * (i % 3) + 64) + 2 ^ 32 * hiDesc))), (175, (sp k t.1 i)), (164, (4 * (i % 3) + 384)), (159, (adr (8 * (i % 3)))), (131, (B + 148)), (4, (keys k)), (102, v102), (111, (pairs k)), (113, (k.arg 3)), (114, (k.arg 4)), (115, (rows k - 1)), (116, 384), (117, 396), (118, 128), (119, 256), (122, 64), (125, 3136), (127, (i / 3 % 2)), (128, (i % 3))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 289) (ns := [1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 290) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 291) (sq := (i % 3)) (sk := (j % 3)) (g := 0) (i := 1) (e := 1) h rfl rfl (by first | rfl | omega) rfl (by omega) rfl rfl rfl rfl (vEq rfl (by omega)) (vEq rfl (by omega)) (by omega) (by omega) (by omega) rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 292) (ns := [(3072 * (j % 3) + 3136), 4]) (w := (3072 * (j % 3) + 3140)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 293) (ns := [(3072 * (j % 3) + 3140), 1073758272]) (w := (((3072 * (j % 3) + 3140) + 2 ^ 32 * hiDesc))) (h.text t) rfl rfl rfl rfl rfl (packHi (by omega)) ?_
  refine Go.alu (pc := 294) (ns := [1218445344]) (w := 1218445344) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 295) (ns := [2]) (w := 2) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 296) (ns := [2, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 297) (sq := (i % 3)) (sk := (j % 3)) (g := 0) (i := 2) (e := 1) h rfl rfl (by first | rfl | omega) rfl (by omega) rfl rfl rfl rfl (vEq rfl (by omega)) (vEq rfl (by omega)) (by omega) (by omega) (by omega) rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 298) (ns := [(3072 * (j % 3) + 3136), 6]) (w := (3072 * (j % 3) + 3142)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 299) (ns := [(3072 * (j % 3) + 3142), 1073758272]) (w := (((3072 * (j % 3) + 3142) + 2 ^ 32 * hiDesc))) (h.text t) rfl rfl rfl rfl rfl (packHi (by omega)) ?_
  refine Go.alu (pc := 300) (ns := [1755316272]) (w := 1755316272) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 301) (ns := [3]) (w := 3) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 302) (ns := [3, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 303) (sq := (i % 3)) (sk := (j % 3)) (g := 0) (i := 3) (e := 1) h rfl rfl (by first | rfl | omega) rfl (by omega) rfl rfl rfl rfl (vEq rfl (by omega)) (vEq rfl (by omega)) (by omega) (by omega) (by omega) rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 304) (ns := [(adr 0), 203664]) (w := (adr 203664)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.sel (b' := [(239, (adr 203664)), (237, 3), (236, 1755316272), (232, 2), (231, 1218445344), (227, 1), (226, 681574416), (222, 0), (221, 144703488), (219, 1073758272), (218, (12 * (j % 3) + 404)), (212, (12 * (j % 3) + 400)), (126, ((j + 1) % 2)), (197, (3072 * (j % 3) + 3136)), (195, 10000000), (193, (adr (8 * (j % 3)))), (192, (adr 0)), (129, ((j + 1) / 3 % 2)), (130, ((j + 1) % 3)), (184, q), (183, (((1024 * (i % 3) + 70) + 2 ^ 32 * hiDesc))), (181, (((1024 * (i % 3) + 68) + 2 ^ 32 * hiDesc))), (179, (((1024 * (i % 3) + 66) + 2 ^ 32 * hiDesc))), (177, (((1024 * (i % 3) + 64) + 2 ^ 32 * hiDesc))), (175, (sp k t.1 i)), (164, (4 * (i % 3) + 384)), (159, (adr (8 * (i % 3)))), (131, (B + 148)), (4, (keys k)), (102, v102), (111, (pairs k)), (113, (k.arg 3)), (114, (k.arg 4)), (115, (rows k - 1)), (116, 384), (117, 396), (118, 128), (119, 256), (122, 64), (125, 3136), (127, (i / 3 % 2)), (128, (i % 3))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.commit (pc := 305) (o := 203664) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) (by unfold smBytes; omega) (by simp only [qF, sfqF, qE, kvF, sfkF, kvE, tF, tE] <;> omega) ?_
  refine Go.alu (pc := 306) (ns := [(adr 0), 203696]) (w := (adr 203696)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.wait (pc := 307) (o := 203696) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) rfl rfl (by unfold smBytes; omega) (by simp only [qF, sfqF, qE, kvF, sfkF, kvE, tF, tE] <;> omega) (odd_not (by omega)) ?_
  refine Go.fence (pc := 308) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 309) (ns := [(3072 * (j % 3) + 3136), 1024]) (w := (3072 * (j % 3) + 4160)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 310) (ns := [(3072 * (j % 3) + 4160), 1073758272]) (w := (((3072 * (j % 3) + 4160) + 2 ^ 32 * hiDesc))) (h.text t) rfl rfl rfl rfl rfl (packHi (by omega)) ?_
  refine Go.alu (pc := 311) (ns := [0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 312) (sq := (i % 3)) (sk := (j % 3)) (g := 1) (i := 0) (e := 0) h rfl rfl (by first | rfl | omega) rfl (by omega) rfl rfl rfl rfl (vEq rfl (by omega)) (vEq rfl (by omega)) (by omega) (by omega) (by omega) rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 313) (ns := [(3072 * (j % 3) + 3136), 1026]) (w := (3072 * (j % 3) + 4162)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 314) (ns := [(3072 * (j % 3) + 4162), 1073758272]) (w := (((3072 * (j % 3) + 4162) + 2 ^ 32 * hiDesc))) (h.text t) rfl rfl rfl rfl rfl (packHi (by omega)) ?_
  refine Go.alu (pc := 315) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 316) (sq := (i % 3)) (sk := (j % 3)) (g := 1) (i := 1) (e := 1) h rfl rfl (by first | rfl | omega) rfl (by omega) rfl rfl rfl rfl (vEq rfl (by omega)) (vEq rfl (by omega)) (by omega) (by omega) (by omega) rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 317) (ns := [(3072 * (j % 3) + 3136), 1028]) (w := (3072 * (j % 3) + 4164)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 318) (ns := [(3072 * (j % 3) + 4164), 1073758272]) (w := (((3072 * (j % 3) + 4164) + 2 ^ 32 * hiDesc))) (h.text t) rfl rfl rfl rfl rfl (packHi (by omega)) ?_
  refine Go.alu (pc := 319) (ns := [2, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 320) (sq := (i % 3)) (sk := (j % 3)) (g := 1) (i := 2) (e := 1) h rfl rfl (by first | rfl | omega) rfl (by omega) rfl rfl rfl rfl (vEq rfl (by omega)) (vEq rfl (by omega)) (by omega) (by omega) (by omega) rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(237, 3), (236, 1755316272), (232, 2), (231, 1218445344), (227, 1), (226, 681574416), (222, 0), (221, 144703488), (219, 1073758272), (218, (12 * (j % 3) + 404)), (212, (12 * (j % 3) + 400)), (126, ((j + 1) % 2)), (197, (3072 * (j % 3) + 3136)), (195, 10000000), (193, (adr (8 * (j % 3)))), (192, (adr 0)), (129, ((j + 1) / 3 % 2)), (130, ((j + 1) % 3)), (184, q), (183, (((1024 * (i % 3) + 70) + 2 ^ 32 * hiDesc))), (181, (((1024 * (i % 3) + 68) + 2 ^ 32 * hiDesc))), (179, (((1024 * (i % 3) + 66) + 2 ^ 32 * hiDesc))), (177, (((1024 * (i % 3) + 64) + 2 ^ 32 * hiDesc))), (175, (sp k t.1 i)), (164, (4 * (i % 3) + 384)), (159, (adr (8 * (i % 3)))), (131, (B + 148)), (4, (keys k)), (102, v102), (111, (pairs k)), (113, (k.arg 3)), (114, (k.arg 4)), (115, (rows k - 1)), (116, 384), (117, 396), (118, 128), (119, 256), (122, 64), (125, 3136), (127, (i / 3 % 2)), (128, (i % 3))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 321) (ns := [(3072 * (j % 3) + 3136), 1030]) (w := (3072 * (j % 3) + 4166)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 322) (ns := [(3072 * (j % 3) + 4166), 1073758272]) (w := (((3072 * (j % 3) + 4166) + 2 ^ 32 * hiDesc))) (h.text t) rfl rfl rfl rfl rfl (packHi (by omega)) ?_
  refine Go.alu (pc := 323) (ns := [3, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 324) (sq := (i % 3)) (sk := (j % 3)) (g := 1) (i := 3) (e := 1) h rfl rfl (by first | rfl | omega) rfl (by omega) rfl rfl rfl rfl (vEq rfl (by omega)) (vEq rfl (by omega)) (by omega) (by omega) (by omega) rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 325) (ns := [(adr 0), 203672]) (w := (adr 203672)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.commit (pc := 326) (o := 203672) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) (by unfold smBytes; omega) (by simp only [qF, sfqF, qE, kvF, sfkF, kvE, tF, tE] <;> omega) ?_
  refine Go.alu (pc := 327) (ns := [(adr 0), 203704]) (w := (adr 203704)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.wait (pc := 328) (o := 203704) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) rfl rfl (by unfold smBytes; omega) (by simp only [qF, sfqF, qE, kvF, sfkF, kvE, tF, tE] <;> omega) (odd_not (by omega)) ?_
  refine Go.fence (pc := 329) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 330) (ns := [(3072 * (j % 3) + 3136), 2048]) (w := (3072 * (j % 3) + 5184)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 331) (ns := [(3072 * (j % 3) + 5184), 1073758272]) (w := (((3072 * (j % 3) + 5184) + 2 ^ 32 * hiDesc))) (h.text t) rfl rfl rfl rfl rfl (packHi (by omega)) ?_
  refine Go.alu (pc := 332) (ns := [0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 333) (sq := (i % 3)) (sk := (j % 3)) (g := 2) (i := 0) (e := 0) h rfl rfl (by first | rfl | omega) rfl (by omega) rfl rfl rfl rfl (vEq rfl (by omega)) (vEq rfl (by omega)) (by omega) (by omega) (by omega) rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 334) (ns := [(3072 * (j % 3) + 3136), 2050]) (w := (3072 * (j % 3) + 5186)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 335) (ns := [(3072 * (j % 3) + 5186), 1073758272]) (w := (((3072 * (j % 3) + 5186) + 2 ^ 32 * hiDesc))) (h.text t) rfl rfl rfl rfl rfl (packHi (by omega)) ?_
  refine Go.alu (pc := 336) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(262, 1), (261, (((3072 * (j % 3) + 5186) + 2 ^ 32 * hiDesc))), (237, 3), (236, 1755316272), (232, 2), (231, 1218445344), (226, 681574416), (219, 1073758272), (218, (12 * (j % 3) + 404)), (126, ((j + 1) % 2)), (197, (3072 * (j % 3) + 3136)), (193, (adr (8 * (j % 3)))), (192, (adr 0)), (129, ((j + 1) / 3 % 2)), (130, ((j + 1) % 3)), (184, q), (183, (((1024 * (i % 3) + 70) + 2 ^ 32 * hiDesc))), (181, (((1024 * (i % 3) + 68) + 2 ^ 32 * hiDesc))), (179, (((1024 * (i % 3) + 66) + 2 ^ 32 * hiDesc))), (177, (((1024 * (i % 3) + 64) + 2 ^ 32 * hiDesc))), (175, (sp k t.1 i)), (164, (4 * (i % 3) + 384)), (159, (adr (8 * (i % 3)))), (131, (B + 148)), (4, (keys k)), (102, v102), (111, (pairs k)), (113, (k.arg 3)), (114, (k.arg 4)), (115, (rows k - 1)), (116, 384), (117, 396), (118, 128), (119, 256), (122, 64), (125, 3136), (127, (i / 3 % 2)), (128, (i % 3))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.mma (pc := 337) (sq := (i % 3)) (sk := (j % 3)) (g := 2) (i := 1) (e := 1) h rfl rfl (by first | rfl | omega) rfl (by omega) rfl rfl rfl rfl (vEq rfl (by omega)) (vEq rfl (by omega)) (by omega) (by omega) (by omega) rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 338) (ns := [(3072 * (j % 3) + 3136), 2052]) (w := (3072 * (j % 3) + 5188)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 339) (ns := [(3072 * (j % 3) + 5188), 1073758272]) (w := (((3072 * (j % 3) + 5188) + 2 ^ 32 * hiDesc))) (h.text t) rfl rfl rfl rfl rfl (packHi (by omega)) ?_
  refine Go.alu (pc := 340) (ns := [2, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 341) (sq := (i % 3)) (sk := (j % 3)) (g := 2) (i := 2) (e := 1) h rfl rfl (by first | rfl | omega) rfl (by omega) rfl rfl rfl rfl (vEq rfl (by omega)) (vEq rfl (by omega)) (by omega) (by omega) (by omega) rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 342) (ns := [(3072 * (j % 3) + 3136), 2054]) (w := (3072 * (j % 3) + 5190)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 343) (ns := [(3072 * (j % 3) + 5190), 1073758272]) (w := (((3072 * (j % 3) + 5190) + 2 ^ 32 * hiDesc))) (h.text t) rfl rfl rfl rfl rfl (packHi (by omega)) ?_
  refine Go.alu (pc := 344) (ns := [3, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 345) (sq := (i % 3)) (sk := (j % 3)) (g := 2) (i := 3) (e := 1) h rfl rfl (by first | rfl | omega) rfl (by omega) rfl rfl rfl rfl (vEq rfl (by omega)) (vEq rfl (by omega)) (by omega) (by omega) (by omega) rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 346) (ns := [(adr 0), 203680]) (w := (adr 203680)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.commit (pc := 347) (o := 203680) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) (by unfold smBytes; omega) (by simp only [qF, sfqF, qE, kvF, sfkF, kvE, tF, tE] <;> omega) ?_
  refine Go.alu (pc := 348) (ns := [(adr (8 * (j % 3))), 203640]) (w := (adr (8 * (j % 3) + 203640))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.commit (pc := 349) (o := (8 * (j % 3) + 203640)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) (by unfold smBytes; omega) (by simp only [qF, sfqF, qE, kvF, sfkF, kvE, tF, tE] <;> omega) ?_
  refine Go.sel (b' := [(126, ((j + 1) % 2)), (129, ((j + 1) / 3 % 2)), (130, ((j + 1) % 3)), (184, q), (183, (((1024 * (i % 3) + 70) + 2 ^ 32 * hiDesc))), (181, (((1024 * (i % 3) + 68) + 2 ^ 32 * hiDesc))), (179, (((1024 * (i % 3) + 66) + 2 ^ 32 * hiDesc))), (177, (((1024 * (i % 3) + 64) + 2 ^ 32 * hiDesc))), (175, (sp k t.1 i)), (164, (4 * (i % 3) + 384)), (159, (adr (8 * (i % 3)))), (131, (B + 148)), (4, (keys k)), (102, v102), (111, (pairs k)), (113, (k.arg 3)), (114, (k.arg 4)), (115, (rows k - 1)), (116, 384), (117, 396), (118, 128), (119, 256), (122, 64), (125, 3136), (127, (i / 3 % 2)), (128, (i % 3))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont v102 hv

set_option maxHeartbeats 1000000 in
theorem w15_turn0 (h : Setup k d) {B i : Nat} {j q : Nat} (hq : q + 1 < sp k t.1 i)
    (cont : Gonv k d t 241 m (fun v102 => [(186, ((j + 1) % 3)), (185, ((j + 1) / 3 % 2)), (184, (q + 1)), (183, (((1024 * (i % 3) + 70) + 2 ^ 32 * hiDesc))), (181, (((1024 * (i % 3) + 68) + 2 ^ 32 * hiDesc))), (179, (((1024 * (i % 3) + 66) + 2 ^ 32 * hiDesc))), (177, (((1024 * (i % 3) + 64) + 2 ^ 32 * hiDesc))), (175, (sp k t.1 i)), (164, (4 * (i % 3) + 384)), (159, (adr (8 * (i % 3)))), (131, (B + 148)), (4, (keys k)), (102, v102), (111, (pairs k)), (113, (k.arg 3)), (114, (k.arg 4)), (115, (rows k - 1)), (116, 384), (117, 396), (118, 128), (119, 256), (122, 64), (125, 3136), (127, (i / 3 % 2)), (128, (i % 3)), (126, ((j + 1) % 2))]) F) :
    Gonv k d t 350 m (fun v102 => [(184, q), (183, (((1024 * (i % 3) + 70) + 2 ^ 32 * hiDesc))), (181, (((1024 * (i % 3) + 68) + 2 ^ 32 * hiDesc))), (179, (((1024 * (i % 3) + 66) + 2 ^ 32 * hiDesc))), (177, (((1024 * (i % 3) + 64) + 2 ^ 32 * hiDesc))), (175, (sp k t.1 i)), (164, (4 * (i % 3) + 384)), (159, (adr (8 * (i % 3)))), (131, (B + 148)), (4, (keys k)), (102, v102), (111, (pairs k)), (113, (k.arg 3)), (114, (k.arg 4)), (115, (rows k - 1)), (116, 384), (117, 396), (118, 128), (119, 256), (122, 64), (125, 3136), (127, (i / 3 % 2)), (128, (i % 3)), (126, ((j + 1) % 2)), (129, ((j + 1) / 3 % 2)), (130, ((j + 1) % 3))]) (F) := by
  obtain ⟨n, cont⟩ := cont
  have hS := sp_small h t.1 i
  refine ⟨n + 5, fun v102 hv => ?_⟩
  refine Go.alu (pc := 350) (ns := [q, 1]) (w := (q + 1)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 351) (ns := [(q + 1), (sp k t.1 i)]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.alu (pc := 352) (ns := [((j + 1) / 3 % 2)]) (w := ((j + 1) / 3 % 2)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 353) (ns := [((j + 1) % 3)]) (w := ((j + 1) % 3)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 354) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(186, ((j + 1) % 3)), (185, ((j + 1) / 3 % 2)), (184, (q + 1)), (183, (((1024 * (i % 3) + 70) + 2 ^ 32 * hiDesc))), (181, (((1024 * (i % 3) + 68) + 2 ^ 32 * hiDesc))), (179, (((1024 * (i % 3) + 66) + 2 ^ 32 * hiDesc))), (177, (((1024 * (i % 3) + 64) + 2 ^ 32 * hiDesc))), (175, (sp k t.1 i)), (164, (4 * (i % 3) + 384)), (159, (adr (8 * (i % 3)))), (131, (B + 148)), (4, (keys k)), (102, v102), (111, (pairs k)), (113, (k.arg 3)), (114, (k.arg 4)), (115, (rows k - 1)), (116, 384), (117, 396), (118, 128), (119, 256), (122, 64), (125, 3136), (127, (i / 3 % 2)), (128, (i % 3)), (126, ((j + 1) % 2))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont v102 hv

set_option maxHeartbeats 1000000 in
theorem w15_turn1 (h : Setup k d) {B i : Nat} {j q : Nat} (hq : q + 1 = sp k t.1 i)
    (cont : Gonv k d t 355 m (fun v102 => [(159, (adr (8 * (i % 3)))), (131, (B + 148)), (4, (keys k)), (102, v102), (111, (pairs k)), (113, (k.arg 3)), (114, (k.arg 4)), (115, (rows k - 1)), (116, 384), (117, 396), (118, 128), (119, 256), (122, 64), (125, 3136), (127, (i / 3 % 2)), (128, (i % 3)), (126, ((j + 1) % 2)), (129, ((j + 1) / 3 % 2)), (130, ((j + 1) % 3))]) F) :
    Gonv k d t 350 m (fun v102 => [(184, q), (183, (((1024 * (i % 3) + 70) + 2 ^ 32 * hiDesc))), (181, (((1024 * (i % 3) + 68) + 2 ^ 32 * hiDesc))), (179, (((1024 * (i % 3) + 66) + 2 ^ 32 * hiDesc))), (177, (((1024 * (i % 3) + 64) + 2 ^ 32 * hiDesc))), (175, (sp k t.1 i)), (164, (4 * (i % 3) + 384)), (159, (adr (8 * (i % 3)))), (131, (B + 148)), (4, (keys k)), (102, v102), (111, (pairs k)), (113, (k.arg 3)), (114, (k.arg 4)), (115, (rows k - 1)), (116, 384), (117, 396), (118, 128), (119, 256), (122, 64), (125, 3136), (127, (i / 3 % 2)), (128, (i % 3)), (126, ((j + 1) % 2)), (129, ((j + 1) / 3 % 2)), (130, ((j + 1) % 3))]) (F) := by
  obtain ⟨n, cont⟩ := cont
  have hS := sp_small h t.1 i
  refine ⟨n + 5, fun v102 hv => ?_⟩
  refine Go.alu (pc := 350) (ns := [q, 1]) (w := (q + 1)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 351) (ns := [(q + 1), (sp k t.1 i)]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 352) (ns := [((j + 1) / 3 % 2)]) (w := ((j + 1) / 3 % 2)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 353) (ns := [((j + 1) % 3)]) (w := ((j + 1) % 3)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 354) (h.text t) rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(159, (adr (8 * (i % 3)))), (131, (B + 148)), (4, (keys k)), (102, v102), (111, (pairs k)), (113, (k.arg 3)), (114, (k.arg 4)), (115, (rows k - 1)), (116, 384), (117, 396), (118, 128), (119, 256), (122, 64), (125, 3136), (127, (i / 3 % 2)), (128, (i % 3)), (126, ((j + 1) % 2)), (129, ((j + 1) / 3 % 2)), (130, ((j + 1) % 3))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont v102 hv

set_option maxHeartbeats 1000000 in
theorem w15_next0 (h : Setup k d) {B i : Nat} (hb : B < pairs k) {j : Nat} (hm : m = 5) (hn : B + 148 < pairs k)
    (cont : Gonv k d t 182 m (fun v102 => [(14, (B + 148)), (128, ((i + 1) % 3)), (127, ((i + 1) / 3 % 2)), (4, (keys k)), (102, v102), (111, (pairs k)), (113, (k.arg 3)), (114, (k.arg 4)), (115, (rows k - 1)), (116, 384), (117, 396), (118, 128), (119, 256), (122, 64), (125, 3136), (129, (j / 3 % 2)), (130, (j % 3)), (126, (j % 2))]) F) :
    Gonv k d t 355 m (fun v102 => [(159, (adr (8 * (i % 3)))), (131, (B + 148)), (4, (keys k)), (102, v102), (111, (pairs k)), (113, (k.arg 3)), (114, (k.arg 4)), (115, (rows k - 1)), (116, 384), (117, 396), (118, 128), (119, 256), (122, 64), (125, 3136), (127, (i / 3 % 2)), (128, (i % 3)), (129, (j / 3 % 2)), (130, (j % 3)), (126, (j % 2))]) (tail15 k t.1 i ++ F) := by
  obtain ⟨n, cont⟩ := cont
  have hsm := small h; have hpp := pairs_eq (k := k)
  simp only [tail15, List.cons_append, List.nil_append]
  refine ⟨n + 12, fun v102 hv => ?_⟩
  refine Go.alu (pc := 355) (ns := [(i % 3), 1]) (w := ((i % 3) + 1)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 356) (ns := [((i % 3) + 1), 2]) (w := (ind (i % 3 = 2))) (h.text t) rfl rfl rfl rfl rfl st_gt ?_
  refine Go.alu (pc := 357) (ns := [(adr (8 * (i % 3))), 203568]) (w := (adr (8 * (i % 3) + 203568))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 358) (ns := [32]) (w := 32) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.arrive (pc := 359) (o := (8 * (i % 3) + 203568)) (c0 := 32) (tx := 0) h rfl rfl (by first | rfl | omega) (.inl rfl) (dA rfl (by omega) (by decide) (by omega)) rfl rfl (by unfold smBytes; omega) (by decide) (by simp only [qF, sfqF, qE, kvF, sfkF, kvE, tF, tE] <;> omega) rfl rfl (by decide) fun v276 => ?_
  refine Go.alu (pc := 360) (ns := [(B + 148), (pairs k)]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_ltu ..).trans (ind_one (by omega))) ?_
  refine Go.alu (pc := 361) (ns := [1, 0, (ind (i % 3 = 2))]) (w := (ind (i % 3 = 2))) (h.text t) rfl rfl rfl rfl rfl pa_sel ?_
  refine Go.alu (pc := 362) (ns := [(i / 3 % 2), (ind (i % 3 = 2))]) (w := ((i + 1) / 3 % 2)) (h.text t) rfl rfl rfl rfl rfl pa_xor ?_
  refine Go.alu (pc := 363) (ns := [(i % 3), 4294967294]) (w := ((i % 3 + 4294967294) % 4294967296)) (h.text t) rfl rfl rfl rfl rfl (a_add ..) ?_
  refine Go.alu (pc := 364) (ns := [((i % 3 + 4294967294) % 4294967296), ((i % 3) + 1), (ind (i % 3 = 2))]) (w := ((i + 1) % 3)) (h.text t) rfl rfl rfl rfl rfl st_sel ?_
  refine Go.alu (pc := 365) (ns := [(B + 148)]) (w := (B + 148)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 366) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(14, (B + 148)), (128, ((i + 1) % 3)), (127, ((i + 1) / 3 % 2)), (4, (keys k)), (102, v102), (111, (pairs k)), (113, (k.arg 3)), (114, (k.arg 4)), (115, (rows k - 1)), (116, 384), (117, 396), (118, 128), (119, 256), (122, 64), (125, 3136), (129, (j / 3 % 2)), (130, (j % 3)), (126, (j % 2))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont v102 hv

set_option maxHeartbeats 1000000 in
theorem w15_next1 (h : Setup k d) {B i : Nat} (hb : B < pairs k) {j : Nat} (hm : m = 5) (hn : pairs k ≤ B + 148)
    (cont : Gonv k d t 1846 m (fun v102 => []) F) :
    Gonv k d t 355 m (fun v102 => [(159, (adr (8 * (i % 3)))), (131, (B + 148)), (4, (keys k)), (102, v102), (111, (pairs k)), (113, (k.arg 3)), (114, (k.arg 4)), (115, (rows k - 1)), (116, 384), (117, 396), (118, 128), (119, 256), (122, 64), (125, 3136), (127, (i / 3 % 2)), (128, (i % 3)), (129, (j / 3 % 2)), (130, (j % 3)), (126, (j % 2))]) (tail15 k t.1 i ++ F) := by
  obtain ⟨n, cont⟩ := cont
  have hsm := small h; have hpp := pairs_eq (k := k)
  simp only [tail15, List.cons_append, List.nil_append]
  refine ⟨n + 13, fun v102 hv => ?_⟩
  refine Go.alu (pc := 355) (ns := [(i % 3), 1]) (w := ((i % 3) + 1)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 356) (ns := [((i % 3) + 1), 2]) (w := (ind (i % 3 = 2))) (h.text t) rfl rfl rfl rfl rfl st_gt ?_
  refine Go.alu (pc := 357) (ns := [(adr (8 * (i % 3))), 203568]) (w := (adr (8 * (i % 3) + 203568))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 358) (ns := [32]) (w := 32) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.arrive (pc := 359) (o := (8 * (i % 3) + 203568)) (c0 := 32) (tx := 0) h rfl rfl (by first | rfl | omega) (.inl rfl) (dA rfl (by omega) (by decide) (by omega)) rfl rfl (by unfold smBytes; omega) (by decide) (by simp only [qF, sfqF, qE, kvF, sfkF, kvE, tF, tE] <;> omega) rfl rfl (by decide) fun v276 => ?_
  refine Go.alu (pc := 360) (ns := [(B + 148), (pairs k)]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_ltu ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 361) (ns := [1, 0, (ind (i % 3 = 2))]) (w := (ind (i % 3 = 2))) (h.text t) rfl rfl rfl rfl rfl pa_sel ?_
  refine Go.alu (pc := 362) (ns := [(i / 3 % 2), (ind (i % 3 = 2))]) (w := ((i + 1) / 3 % 2)) (h.text t) rfl rfl rfl rfl rfl pa_xor ?_
  refine Go.alu (pc := 363) (ns := [(i % 3), 4294967294]) (w := ((i % 3 + 4294967294) % 4294967296)) (h.text t) rfl rfl rfl rfl rfl (a_add ..) ?_
  refine Go.alu (pc := 364) (ns := [((i % 3 + 4294967294) % 4294967296), ((i % 3) + 1), (ind (i % 3 = 2))]) (w := ((i + 1) % 3)) (h.text t) rfl rfl rfl rfl rfl st_sel ?_
  refine Go.alu (pc := 365) (ns := [(B + 148)]) (w := (B + 148)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 366) (h.text t) rfl rfl rfl rfl ?_
  refine Go.jump (pc := 367) (h.text t) rfl rfl ?_
  refine Go.sel (b' := []) trivial ?_
  exact cont v102 hv

end
end Lachesis.SparseScores.Pf.Trip
