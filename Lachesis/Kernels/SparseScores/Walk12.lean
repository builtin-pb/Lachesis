import Kernels.SparseScores.Walk

/-! # Warp 12: the copies of the queries, the weights and the scales

Written by `scripts/walk12.py`. -/

namespace Lachesis.SparseScores.Pf.Trip
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {n m : Nat} {F : List Entry}

set_option maxHeartbeats 1000000 in
theorem w12_head1 (h : Setup k d) {e : Prop} [Decidable e] (hE : e) {W : Nat} (hW : W = Elected k t.1 (wp t)) (he : (if W = ln t then 1 else 0) = 1) {B i : Nat} (hB : B = t.1.val + 148 * i) (hb : B < pairs k) {j : Nat} (hm : m = 4 + 3 * i + 2 * pre k t.1 i)
    (cont : Gone k d t 475 (m + 3) [(336, ((hi k B - lo k B) + 383)), (334, (lo k B)), (14, (B + 148)), (4, (keys k)), (281, (pairs k)), (283, (k.arg 3)), (284, (k.arg 4)), (285, (rows k - 1)), (289, 4398048870400), (293, 4398048608256), (297, 4398049656832), (301, 4398049394688), (302, (i / 3 % 2)), (303, (i % 3)), (304, (j / 3 % 2)), (305, (j % 3))] F) :
    Gone k d t 404 m [(4, (keys k)), (281, (pairs k)), (283, (k.arg 3)), (284, (k.arg 4)), (285, (rows k - 1)), (289, 4398048870400), (293, 4398048608256), (297, 4398049656832), (301, 4398049394688), (302, (i / 3 % 2)), (303, (i % 3)), (304, (j / 3 % 2)), (305, (j % 3)), (14, B)] (head12 k t.1 e i ++ F) := by
  obtain ⟨n, cont⟩ := cont
  have hsm := small h; have hr0 := rowOf_lt h B 0; have hr1 := rowOf_lt h B 1; have hs0 := span_ok h B 0; have hs1 := span_ok h B 1; have hlo := lo_eq (k := k) B; have hhi := hi_eq (k := k) B; have hpp := pairs_eq (k := k); have hS := sp_small h t.1 i
  have hf : k.arg 3 + 4 * rows k ≤ 2 ^ 64 := addr_lt h .first; have hl : k.arg 4 + 4 * rows k ≤ 2 ^ 64 := addr_lt h .last
  have hsp := sp_eq (k := k) t.1 i; rw [← hB] at hsp
  simp only [head12, only, hE, ↓reduceIte, List.cons_append, List.nil_append, List.append_assoc]
  refine ⟨n + 71, ?_⟩
  refine Go.alu (pc := 404) (ns := [B]) (w := B) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 405) (ns := [B, 148]) (w := (B + 148)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 406) (ns := [B, 1]) (w := (2 * B)) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 2) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 407) (ns := [(2 * B), (rows k - 1)]) (w := (rowOf k B 0)) (h.text t) rfl rfl rfl rfl rfl ((a_min (by omega) (by omega)).trans (by unfold rowOf; omega)) ?_
  refine Go.alu (pc := 408) (ns := [(rowOf k B 0), 4]) (w := (4 * (rowOf k B 0))) (h.text t) rfl rfl rfl rfl rfl ((a_wide (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 409) (ns := [(k.arg 3), (4 * (rowOf k B 0))]) (w := ((k.arg 3) + 4 * (rowOf k B 0))) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.first_ (pc := 410) (B := B) (z := 0) h rfl rfl (dV rfl (by omega) rfl) (by omega) ?_
  refine Go.alu (pc := 411) (ns := [(first k (rowOf k B 0)), (keys k)]) (w := (first k (rowOf k B 0))) (h.text t) rfl rfl rfl rfl rfl ((a_min (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 412) (ns := [(k.arg 4), (4 * (rowOf k B 0))]) (w := ((k.arg 4) + 4 * (rowOf k B 0))) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.last_ (pc := 413) (B := B) (z := 0) h rfl rfl (dV rfl (by omega) rfl) (by omega) ?_
  refine Go.alu (pc := 414) (ns := [(last k (rowOf k B 0)), (keys k)]) (w := (last k (rowOf k B 0))) (h.text t) rfl rfl rfl rfl rfl ((a_min (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 415) (ns := [(2 * B), 1]) (w := (2 * B + 1)) (h.text t) rfl rfl rfl rfl rfl (a_or1 (by omega)) ?_
  refine Go.alu (pc := 416) (ns := [(2 * B + 1), (rows k - 1)]) (w := (rowOf k B 1)) (h.text t) rfl rfl rfl rfl rfl ((a_min (by omega) (by omega)).trans (by unfold rowOf; omega)) ?_
  refine Go.alu (pc := 417) (ns := [(rowOf k B 1), 4]) (w := (4 * (rowOf k B 1))) (h.text t) rfl rfl rfl rfl rfl ((a_wide (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 418) (ns := [(k.arg 3), (4 * (rowOf k B 1))]) (w := ((k.arg 3) + 4 * (rowOf k B 1))) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.first_ (pc := 419) (B := B) (z := 1) h rfl rfl (dV rfl (by omega) rfl) (by omega) ?_
  refine Go.sel (b' := [(325, (first k (rowOf k B 1))), (323, (4 * (rowOf k B 1))), (320, (last k (rowOf k B 0))), (317, (first k (rowOf k B 0))), (312, (2 * B)), (14, (B + 148)), (311, B), (4, (keys k)), (281, (pairs k)), (283, (k.arg 3)), (284, (k.arg 4)), (285, (rows k - 1)), (289, 4398048870400), (293, 4398048608256), (297, 4398049656832), (301, 4398049394688), (302, (i / 3 % 2)), (303, (i % 3)), (304, (j / 3 % 2)), (305, (j % 3))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 420) (ns := [(first k (rowOf k B 1)), (keys k)]) (w := (ind ((first k (rowOf k B 1)) % 2 ^ 32 < keys k % 2 ^ 32))) (h.text t) rfl rfl rfl rfl rfl (a_ltu ..) ?_
  refine Go.alu (pc := 421) (ns := [(first k (rowOf k B 0)), (first k (rowOf k B 1))]) (w := (min (first k (rowOf k B 0)) (first k (rowOf k B 1)))) (h.text t) rfl rfl rfl rfl rfl ((a_min (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 422) (ns := [(min (first k (rowOf k B 0)) (first k (rowOf k B 1))), (first k (rowOf k B 0)), (ind ((first k (rowOf k B 1)) % 2 ^ 32 < keys k % 2 ^ 32))]) (w := (min (first k (rowOf k B 0)) (first k (rowOf k B 1)))) (h.text t) rfl rfl rfl rfl rfl ((a_sel_ind ..).trans (by split <;> omega)) ?_
  refine Go.alu (pc := 423) (ns := [(k.arg 4), (4 * (rowOf k B 1))]) (w := ((k.arg 4) + 4 * (rowOf k B 1))) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.last_ (pc := 424) (B := B) (z := 1) h rfl rfl (dV rfl (by omega) rfl) (by omega) ?_
  refine Go.alu (pc := 425) (ns := [(last k (rowOf k B 1)), (keys k)]) (w := (ind ((last k (rowOf k B 1)) % 2 ^ 32 < keys k % 2 ^ 32))) (h.text t) rfl rfl rfl rfl rfl (a_ltu ..) ?_
  refine Go.alu (pc := 426) (ns := [(last k (rowOf k B 0)), (last k (rowOf k B 1))]) (w := (max (last k (rowOf k B 0)) (last k (rowOf k B 1)))) (h.text t) rfl rfl rfl rfl rfl (a_max (by omega) (by omega)) ?_
  refine Go.alu (pc := 427) (ns := [(max (last k (rowOf k B 0)) (last k (rowOf k B 1))), (keys k), (ind ((last k (rowOf k B 1)) % 2 ^ 32 < keys k % 2 ^ 32))]) (w := (hi k B)) (h.text t) rfl rfl rfl rfl rfl ((a_sel_ind ..).trans (by split <;> omega)) ?_
  refine Go.alu (pc := 428) (ns := [(min (first k (rowOf k B 0)) (first k (rowOf k B 1))), 4294967292]) (w := (lo k B)) (h.text t) rfl rfl rfl rfl rfl ((a_four (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 429) (ns := [(hi k B), (lo k B)]) (w := (hi k B - lo k B)) (h.text t) rfl rfl rfl rfl rfl (a_sub_nat (by omega) (by omega)) ?_
  refine Go.alu (pc := 430) (ns := [(hi k B - lo k B), 383]) (w := ((hi k B - lo k B) + 383)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 431) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 432) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 433) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 434) (r := 340) (p := 341) (x := W) (v := 1) h rfl rfl (by first | rfl | omega) rfl hW he ?_
  refine Go.aluYes (pc := 435) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(339, 1), (340, W), (336, ((hi k B - lo k B) + 383)), (334, (lo k B)), (312, (2 * B)), (14, (B + 148)), (311, B), (4, (keys k)), (281, (pairs k)), (283, (k.arg 3)), (284, (k.arg 4)), (285, (rows k - 1)), (289, 4398048870400), (293, 4398048608256), (297, 4398049656832), (301, 4398049394688), (302, (i / 3 % 2)), (303, (i % 3)), (304, (j / 3 % 2)), (305, (j % 3))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 436) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 437) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 438) (ns := [(i % 3), 3]) (w := (8 * (i % 3))) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 439) (ns := [0 + 1024]) (w := (adr 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 440) (ns := [(adr 0), (8 * (i % 3))]) (w := (adr (8 * (i % 3)))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.past (pc := 441) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 442) (ns := [(i / 3 % 2), 1]) (w := (1 - i / 3 % 2)) (h.text t) rfl rfl rfl rfl rfl (a_flip (by omega) (by decide)) ?_
  refine Go.alu (pc := 443) (ns := [(adr (8 * (i % 3))), 203568]) (w := (adr (8 * (i % 3) + 203568))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 444) (ns := [10000000]) (w := 10000000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 445) (o := (8 * (i % 3) + 203568)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) rfl rfl (by unfold smBytes; omega) (by simp only [qF, sfqF, qE, kvF, sfkF, kvE, tF, tE] <;> omega) (odd_not (by omega)) ?_
  refine Go.wbar (pc := 446) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 447) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 448) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 449) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 450) (r := 353) (p := 354) (x := W) (v := 1) h rfl rfl (by first | rfl | omega) rfl hW he ?_
  refine Go.aluYes (pc := 451) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(352, 1), (353, W), (345, (adr (8 * (i % 3)))), (336, ((hi k B - lo k B) + 383)), (334, (lo k B)), (312, (2 * B)), (14, (B + 148)), (311, B), (4, (keys k)), (281, (pairs k)), (283, (k.arg 3)), (284, (k.arg 4)), (285, (rows k - 1)), (289, 4398048870400), (293, 4398048608256), (297, 4398049656832), (301, 4398049394688), (302, (i / 3 % 2)), (303, (i % 3)), (304, (j / 3 % 2)), (305, (j % 3))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 452) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 453) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 454) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 455) (ns := [(adr (8 * (i % 3))), 203544]) (w := (adr (8 * (i % 3) + 203544))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 456) (ns := [(i % 3), 504, (adr (8 * (i % 3)))]) (w := (adr (512 * (i % 3)))) (h.text t) rfl rfl rfl rfl rfl (sMad (by omega) (by omega)) ?_
  refine Go.alu (pc := 457) (ns := [(adr (512 * (i % 3))), 196608]) (w := (adr (512 * (i % 3) + 196608))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 458) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 459) (ns := [1152921504606846976]) (w := 1152921504606846976) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.policy (pc := 460) h rfl rfl rfl (by decide) ?_
  refine Go.loadQS (pc := 461) (o := (512 * (i % 3) + 196608)) (o' := (8 * (i % 3) + 203544)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) rfl rfl (dA rfl (by omega) (by decide) (by omega)) rfl rfl (by omega) (by omega) (by omega) (by simp only [qAt, kvAt, sfqAt, sfkAt, wtAt] <;> omega) (by simp only [qF, sfqF, qE, kvF, sfkF, kvE, tF, tE] <;> omega) ?_
  refine Go.alu (pc := 462) (ns := [512]) (w := 512) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.arrive (pc := 463) (o := (8 * (i % 3) + 203544)) (c0 := 1) (tx := 512) h rfl rfl (by first | rfl | omega) (.inl rfl) (dA rfl (by omega) (by decide) (by omega)) rfl rfl (by unfold smBytes; omega) (by decide) (by simp only [qF, sfqF, qE, kvF, sfkF, kvE, tF, tE] <;> omega) rfl rfl (by decide) fun v362 => ?_
  refine Go.alu (pc := 464) (ns := [B, 7]) (w := (128 * B)) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 128) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 465) (ns := [(adr (8 * (i % 3))), 203520]) (w := (adr (8 * (i % 3) + 203520))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 466) (ns := [(i % 3), 16376, (adr (8 * (i % 3)))]) (w := (adr (16384 * (i % 3)))) (h.text t) rfl rfl rfl rfl rfl (sMad (by omega) (by omega)) ?_
  refine Go.policy (pc := 467) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(365, (adr (16384 * (i % 3)))), (364, (adr (8 * (i % 3) + 203520))), (363, (128 * B)), (360, 1152921504606846976), (359, 0), (345, (adr (8 * (i % 3)))), (336, ((hi k B - lo k B) + 383)), (334, (lo k B)), (312, (2 * B)), (14, (B + 148)), (4, (keys k)), (281, (pairs k)), (283, (k.arg 3)), (284, (k.arg 4)), (285, (rows k - 1)), (289, 4398048870400), (293, 4398048608256), (297, 4398049656832), (301, 4398049394688), (302, (i / 3 % 2)), (303, (i % 3)), (304, (j / 3 % 2)), (305, (j % 3))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.loadQ (pc := 468) (o := (16384 * (i % 3))) (o' := (8 * (i % 3) + 203520)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) rfl rfl (dA rfl (by omega) (by decide) (by omega)) rfl rfl (by omega) (by omega) (by omega) (by simp only [qAt, kvAt, sfqAt, sfkAt, wtAt] <;> omega) (by simp only [qF, sfqF, qE, kvF, sfkF, kvE, tF, tE] <;> omega) ?_
  refine Go.alu (pc := 469) (ns := [(i % 3), 248, (adr (8 * (i % 3)))]) (w := (adr (256 * (i % 3)))) (h.text t) rfl rfl rfl rfl rfl (sMad (by omega) (by omega)) ?_
  refine Go.alu (pc := 470) (ns := [(adr (256 * (i % 3))), 202752]) (w := (adr (256 * (i % 3) + 202752))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.policy (pc := 471) h rfl rfl rfl (by decide) ?_
  refine Go.loadW (pc := 472) (o := (256 * (i % 3) + 202752)) (o' := (8 * (i % 3) + 203520)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) rfl rfl (dA rfl (by omega) (by decide) (by omega)) rfl rfl (by omega) (by omega) (by omega) (by simp only [qAt, kvAt, sfqAt, sfkAt, wtAt] <;> omega) (by simp only [qF, sfqF, qE, kvF, sfkF, kvE, tF, tE] <;> omega) ?_
  refine Go.alu (pc := 473) (ns := [16640]) (w := 16640) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.arrive (pc := 474) (o := (8 * (i % 3) + 203520)) (c0 := 1) (tx := 16640) h rfl rfl (by first | rfl | omega) (.inl rfl) (dA rfl (by omega) (by decide) (by omega)) rfl rfl (by unfold smBytes; omega) (by decide) (by simp only [qF, sfqF, qE, kvF, sfkF, kvE, tF, tE] <;> omega) rfl rfl (by decide) fun v369 => ?_
  refine Go.sel (b' := [(336, ((hi k B - lo k B) + 383)), (334, (lo k B)), (14, (B + 148)), (4, (keys k)), (281, (pairs k)), (283, (k.arg 3)), (284, (k.arg 4)), (285, (rows k - 1)), (289, 4398048870400), (293, 4398048608256), (297, 4398049656832), (301, 4398049394688), (302, (i / 3 % 2)), (303, (i % 3)), (304, (j / 3 % 2)), (305, (j % 3))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

set_option maxHeartbeats 1000000 in
theorem w12_head0 (h : Setup k d) {e : Prop} [Decidable e] (hE : ¬e) {W : Nat} (hW : W = Elected k t.1 (wp t)) (he : (if W = ln t then 1 else 0) = 0) {B i : Nat} (hB : B = t.1.val + 148 * i) (hb : B < pairs k) {j : Nat} (hm : m = 4 + 3 * i + 2 * pre k t.1 i)
    (cont : Gone k d t 475 (m + 3) [(336, ((hi k B - lo k B) + 383)), (334, (lo k B)), (14, (B + 148)), (4, (keys k)), (281, (pairs k)), (283, (k.arg 3)), (284, (k.arg 4)), (285, (rows k - 1)), (289, 4398048870400), (293, 4398048608256), (297, 4398049656832), (301, 4398049394688), (302, (i / 3 % 2)), (303, (i % 3)), (304, (j / 3 % 2)), (305, (j % 3))] F) :
    Gone k d t 404 m [(4, (keys k)), (281, (pairs k)), (283, (k.arg 3)), (284, (k.arg 4)), (285, (rows k - 1)), (289, 4398048870400), (293, 4398048608256), (297, 4398049656832), (301, 4398049394688), (302, (i / 3 % 2)), (303, (i % 3)), (304, (j / 3 % 2)), (305, (j % 3)), (14, B)] (head12 k t.1 e i ++ F) := by
  obtain ⟨n, cont⟩ := cont
  have hsm := small h; have hr0 := rowOf_lt h B 0; have hr1 := rowOf_lt h B 1; have hs0 := span_ok h B 0; have hs1 := span_ok h B 1; have hlo := lo_eq (k := k) B; have hhi := hi_eq (k := k) B; have hpp := pairs_eq (k := k); have hS := sp_small h t.1 i
  have hf : k.arg 3 + 4 * rows k ≤ 2 ^ 64 := addr_lt h .first; have hl : k.arg 4 + 4 * rows k ≤ 2 ^ 64 := addr_lt h .last
  have hsp := sp_eq (k := k) t.1 i; rw [← hB] at hsp
  simp only [head12, only, hE, ↓reduceIte, List.cons_append, List.nil_append, List.append_assoc]
  refine ⟨n + 47, ?_⟩
  refine Go.alu (pc := 404) (ns := [B]) (w := B) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 405) (ns := [B, 148]) (w := (B + 148)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 406) (ns := [B, 1]) (w := (2 * B)) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 2) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 407) (ns := [(2 * B), (rows k - 1)]) (w := (rowOf k B 0)) (h.text t) rfl rfl rfl rfl rfl ((a_min (by omega) (by omega)).trans (by unfold rowOf; omega)) ?_
  refine Go.alu (pc := 408) (ns := [(rowOf k B 0), 4]) (w := (4 * (rowOf k B 0))) (h.text t) rfl rfl rfl rfl rfl ((a_wide (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 409) (ns := [(k.arg 3), (4 * (rowOf k B 0))]) (w := ((k.arg 3) + 4 * (rowOf k B 0))) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.first_ (pc := 410) (B := B) (z := 0) h rfl rfl (dV rfl (by omega) rfl) (by omega) ?_
  refine Go.alu (pc := 411) (ns := [(first k (rowOf k B 0)), (keys k)]) (w := (first k (rowOf k B 0))) (h.text t) rfl rfl rfl rfl rfl ((a_min (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 412) (ns := [(k.arg 4), (4 * (rowOf k B 0))]) (w := ((k.arg 4) + 4 * (rowOf k B 0))) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.last_ (pc := 413) (B := B) (z := 0) h rfl rfl (dV rfl (by omega) rfl) (by omega) ?_
  refine Go.alu (pc := 414) (ns := [(last k (rowOf k B 0)), (keys k)]) (w := (last k (rowOf k B 0))) (h.text t) rfl rfl rfl rfl rfl ((a_min (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 415) (ns := [(2 * B), 1]) (w := (2 * B + 1)) (h.text t) rfl rfl rfl rfl rfl (a_or1 (by omega)) ?_
  refine Go.alu (pc := 416) (ns := [(2 * B + 1), (rows k - 1)]) (w := (rowOf k B 1)) (h.text t) rfl rfl rfl rfl rfl ((a_min (by omega) (by omega)).trans (by unfold rowOf; omega)) ?_
  refine Go.alu (pc := 417) (ns := [(rowOf k B 1), 4]) (w := (4 * (rowOf k B 1))) (h.text t) rfl rfl rfl rfl rfl ((a_wide (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 418) (ns := [(k.arg 3), (4 * (rowOf k B 1))]) (w := ((k.arg 3) + 4 * (rowOf k B 1))) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.first_ (pc := 419) (B := B) (z := 1) h rfl rfl (dV rfl (by omega) rfl) (by omega) ?_
  refine Go.sel (b' := [(325, (first k (rowOf k B 1))), (323, (4 * (rowOf k B 1))), (320, (last k (rowOf k B 0))), (317, (first k (rowOf k B 0))), (312, (2 * B)), (14, (B + 148)), (311, B), (4, (keys k)), (281, (pairs k)), (283, (k.arg 3)), (284, (k.arg 4)), (285, (rows k - 1)), (289, 4398048870400), (293, 4398048608256), (297, 4398049656832), (301, 4398049394688), (302, (i / 3 % 2)), (303, (i % 3)), (304, (j / 3 % 2)), (305, (j % 3))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 420) (ns := [(first k (rowOf k B 1)), (keys k)]) (w := (ind ((first k (rowOf k B 1)) % 2 ^ 32 < keys k % 2 ^ 32))) (h.text t) rfl rfl rfl rfl rfl (a_ltu ..) ?_
  refine Go.alu (pc := 421) (ns := [(first k (rowOf k B 0)), (first k (rowOf k B 1))]) (w := (min (first k (rowOf k B 0)) (first k (rowOf k B 1)))) (h.text t) rfl rfl rfl rfl rfl ((a_min (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 422) (ns := [(min (first k (rowOf k B 0)) (first k (rowOf k B 1))), (first k (rowOf k B 0)), (ind ((first k (rowOf k B 1)) % 2 ^ 32 < keys k % 2 ^ 32))]) (w := (min (first k (rowOf k B 0)) (first k (rowOf k B 1)))) (h.text t) rfl rfl rfl rfl rfl ((a_sel_ind ..).trans (by split <;> omega)) ?_
  refine Go.alu (pc := 423) (ns := [(k.arg 4), (4 * (rowOf k B 1))]) (w := ((k.arg 4) + 4 * (rowOf k B 1))) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.last_ (pc := 424) (B := B) (z := 1) h rfl rfl (dV rfl (by omega) rfl) (by omega) ?_
  refine Go.alu (pc := 425) (ns := [(last k (rowOf k B 1)), (keys k)]) (w := (ind ((last k (rowOf k B 1)) % 2 ^ 32 < keys k % 2 ^ 32))) (h.text t) rfl rfl rfl rfl rfl (a_ltu ..) ?_
  refine Go.alu (pc := 426) (ns := [(last k (rowOf k B 0)), (last k (rowOf k B 1))]) (w := (max (last k (rowOf k B 0)) (last k (rowOf k B 1)))) (h.text t) rfl rfl rfl rfl rfl (a_max (by omega) (by omega)) ?_
  refine Go.alu (pc := 427) (ns := [(max (last k (rowOf k B 0)) (last k (rowOf k B 1))), (keys k), (ind ((last k (rowOf k B 1)) % 2 ^ 32 < keys k % 2 ^ 32))]) (w := (hi k B)) (h.text t) rfl rfl rfl rfl rfl ((a_sel_ind ..).trans (by split <;> omega)) ?_
  refine Go.alu (pc := 428) (ns := [(min (first k (rowOf k B 0)) (first k (rowOf k B 1))), 4294967292]) (w := (lo k B)) (h.text t) rfl rfl rfl rfl rfl ((a_four (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 429) (ns := [(hi k B), (lo k B)]) (w := (hi k B - lo k B)) (h.text t) rfl rfl rfl rfl rfl (a_sub_nat (by omega) (by omega)) ?_
  refine Go.alu (pc := 430) (ns := [(hi k B - lo k B), 383]) (w := ((hi k B - lo k B) + 383)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 431) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 432) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 433) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 434) (r := 340) (p := 341) (x := W) (v := 0) h rfl rfl (by first | rfl | omega) rfl hW he ?_
  refine Go.aluNo (pc := 435) (h.text t) rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(340, W), (339, 0), (336, ((hi k B - lo k B) + 383)), (334, (lo k B)), (312, (2 * B)), (14, (B + 148)), (311, B), (4, (keys k)), (281, (pairs k)), (283, (k.arg 3)), (284, (k.arg 4)), (285, (rows k - 1)), (289, 4398048870400), (293, 4398048608256), (297, 4398049656832), (301, 4398049394688), (302, (i / 3 % 2)), (303, (i % 3)), (304, (j / 3 % 2)), (305, (j % 3))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 436) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 437) (ns := [0, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 438) (ns := [(i % 3), 3]) (w := (8 * (i % 3))) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 439) (ns := [0 + 1024]) (w := (adr 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 440) (ns := [(adr 0), (8 * (i % 3))]) (w := (adr (8 * (i % 3)))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.taken (pc := 441) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.wbar (pc := 446) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 447) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 448) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 449) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 450) (r := 353) (p := 354) (x := W) (v := 0) h rfl rfl (by first | rfl | omega) rfl hW he ?_
  refine Go.aluNo (pc := 451) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 452) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 453) (ns := [0, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 454) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(336, ((hi k B - lo k B) + 383)), (334, (lo k B)), (14, (B + 148)), (4, (keys k)), (281, (pairs k)), (283, (k.arg 3)), (284, (k.arg 4)), (285, (rows k - 1)), (289, 4398048870400), (293, 4398048608256), (297, 4398049656832), (301, 4398049394688), (302, (i / 3 % 2)), (303, (i % 3)), (304, (j / 3 % 2)), (305, (j % 3))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

set_option maxHeartbeats 1000000 in
theorem w12_has0 (h : Setup k d) {B i : Nat} (hB : B = t.1.val + 148 * i) (hb : B < pairs k) {j : Nat} (hs : sp k t.1 i = 0)
    (cont : Gone k d t 396 m [(4, (keys k)), (281, (pairs k)), (283, (k.arg 3)), (284, (k.arg 4)), (285, (rows k - 1)), (289, 4398048870400), (293, 4398048608256), (297, 4398049656832), (301, 4398049394688), (302, (i / 3 % 2)), (303, (i % 3)), (304, (j / 3 % 2)), (305, (j % 3)), (14, (B + 148))] F) :
    Gone k d t 475 m [(4, (keys k)), (281, (pairs k)), (283, (k.arg 3)), (284, (k.arg 4)), (285, (rows k - 1)), (289, 4398048870400), (293, 4398048608256), (297, 4398049656832), (301, 4398049394688), (302, (i / 3 % 2)), (303, (i % 3)), (304, (j / 3 % 2)), (305, (j % 3)), (14, (B + 148)), (334, (lo k B)), (336, (hi k B - lo k B + 383))] (F) := by
  obtain ⟨n, cont⟩ := cont
  have hsm := small h; have hr0 := rowOf_lt h B 0; have hr1 := rowOf_lt h B 1; have hs0 := span_ok h B 0; have hs1 := span_ok h B 1; have hlo := lo_eq (k := k) B; have hhi := hi_eq (k := k) B; have hpp := pairs_eq (k := k); have hS := sp_small h t.1 i
  have hsp := sp_eq (k := k) t.1 i; rw [← hB] at hsp
  refine ⟨n + 2, ?_⟩
  refine Go.alu (pc := 475) (ns := [(hi k B - lo k B + 383), 384]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_ltu ..).trans (ind_one (by omega))) ?_
  refine Go.taken (pc := 476) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(4, (keys k)), (281, (pairs k)), (283, (k.arg 3)), (284, (k.arg 4)), (285, (rows k - 1)), (289, 4398048870400), (293, 4398048608256), (297, 4398049656832), (301, 4398049394688), (302, (i / 3 % 2)), (303, (i % 3)), (304, (j / 3 % 2)), (305, (j % 3)), (14, (B + 148))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

set_option maxHeartbeats 1000000 in
theorem w12_has1 (h : Setup k d) {B i : Nat} (hB : B = t.1.val + 148 * i) (hb : B < pairs k) {j : Nat} (hs : 0 < sp k t.1 i)
    (cont : Gone k d t 482 m [(375, (j % 3)), (374, (j / 3 % 2)), (373, 0), (372, (sp k t.1 i)), (4, (keys k)), (281, (pairs k)), (283, (k.arg 3)), (284, (k.arg 4)), (285, (rows k - 1)), (289, 4398048870400), (293, 4398048608256), (297, 4398049656832), (301, 4398049394688), (302, (i / 3 % 2)), (303, (i % 3)), (14, (B + 148)), (334, (lo k B))] F) :
    Gone k d t 475 m [(4, (keys k)), (281, (pairs k)), (283, (k.arg 3)), (284, (k.arg 4)), (285, (rows k - 1)), (289, 4398048870400), (293, 4398048608256), (297, 4398049656832), (301, 4398049394688), (302, (i / 3 % 2)), (303, (i % 3)), (304, (j / 3 % 2)), (305, (j % 3)), (14, (B + 148)), (334, (lo k B)), (336, (hi k B - lo k B + 383))] (F) := by
  obtain ⟨n, cont⟩ := cont
  have hsm := small h; have hr0 := rowOf_lt h B 0; have hr1 := rowOf_lt h B 1; have hs0 := span_ok h B 0; have hs1 := span_ok h B 1; have hlo := lo_eq (k := k) B; have hhi := hi_eq (k := k) B; have hpp := pairs_eq (k := k); have hS := sp_small h t.1 i
  have hsp := sp_eq (k := k) t.1 i; rw [← hB] at hsp
  refine ⟨n + 7, ?_⟩
  refine Go.alu (pc := 475) (ns := [(hi k B - lo k B + 383), 384]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_ltu ..).trans (ind_zero (by omega))) ?_
  refine Go.past (pc := 476) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 477) (ns := [(hi k B - lo k B + 383), 2863311531]) (w := (((hi k B - lo k B + 383) * 2863311531 / 4294967296))) (h.text t) rfl rfl rfl rfl rfl (a_hi (by omega)) ?_
  refine Go.alu (pc := 478) (ns := [(((hi k B - lo k B + 383) * 2863311531 / 4294967296)), 8]) (w := (sp k t.1 i)) (h.text t) rfl rfl rfl rfl rfl ((a_384s (by omega)).trans hsp.symm) ?_
  refine Go.alu (pc := 479) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 480) (ns := [(j / 3 % 2)]) (w := (j / 3 % 2)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 481) (ns := [(j % 3)]) (w := (j % 3)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(375, (j % 3)), (374, (j / 3 % 2)), (373, 0), (372, (sp k t.1 i)), (4, (keys k)), (281, (pairs k)), (283, (k.arg 3)), (284, (k.arg 4)), (285, (rows k - 1)), (289, 4398048870400), (293, 4398048608256), (297, 4398049656832), (301, 4398049394688), (302, (i / 3 % 2)), (303, (i % 3)), (14, (B + 148)), (334, (lo k B))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

set_option maxHeartbeats 1000000 in
theorem w12_split1 (h : Setup k d) {e : Prop} [Decidable e] (hE : e) {W : Nat} (hW : W = Elected k t.1 (wp t)) (he : (if W = ln t then 1 else 0) = 1) {B i : Nat} (hB : B = t.1.val + 148 * i) (hb : B < pairs k) {j q : Nat} (hq : q < sp k t.1 i) (hm : m = 4 + 3 * (i + 1) + 2 * j)
    (cont : Gone k d t 525 (m + 2) [(304, ((j + 1) / 3 % 2)), (305, ((j + 1) % 3)), (4, (keys k)), (281, (pairs k)), (283, (k.arg 3)), (284, (k.arg 4)), (285, (rows k - 1)), (289, 4398048870400), (293, 4398048608256), (297, 4398049656832), (301, 4398049394688), (302, (i / 3 % 2)), (303, (i % 3)), (14, (B + 148)), (334, (lo k B)), (372, (sp k t.1 i)), (373, q)] F) :
    Gone k d t 482 m [(4, (keys k)), (281, (pairs k)), (283, (k.arg 3)), (284, (k.arg 4)), (285, (rows k - 1)), (289, 4398048870400), (293, 4398048608256), (297, 4398049656832), (301, 4398049394688), (302, (i / 3 % 2)), (303, (i % 3)), (14, (B + 148)), (334, (lo k B)), (372, (sp k t.1 i)), (373, q), (374, (j / 3 % 2)), (375, (j % 3))] (split12 e i j ++ F) := by
  obtain ⟨n, cont⟩ := cont
  have hsm := small h; have hkey := key_lt h hq; rw [← hB] at hkey; have h4 : lo k B % 4 = 0 := by rw [lo_eq]; omega
  simp only [split12, only, hE, ↓reduceIte, List.cons_append, List.nil_append, List.append_assoc]
  refine ⟨n + 43, ?_⟩
  refine Go.alu (pc := 482) (ns := [(j % 3), 1]) (w := ((j % 3) + 1)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 483) (ns := [((j % 3) + 1), 2]) (w := (ind (j % 3 = 2))) (h.text t) rfl rfl rfl rfl rfl st_gt ?_
  refine Go.alu (pc := 484) (ns := [(j % 3), 4294967294]) (w := ((j % 3 + 4294967294) % 4294967296)) (h.text t) rfl rfl rfl rfl rfl (a_add ..) ?_
  refine Go.alu (pc := 485) (ns := [((j % 3 + 4294967294) % 4294967296), ((j % 3) + 1), (ind (j % 3 = 2))]) (w := ((j + 1) % 3)) (h.text t) rfl rfl rfl rfl rfl st_sel ?_
  refine Go.alu (pc := 486) (ns := [1, 0, (ind (j % 3 = 2))]) (w := (ind (j % 3 = 2))) (h.text t) rfl rfl rfl rfl rfl pa_sel ?_
  refine Go.alu (pc := 487) (ns := [(j / 3 % 2), (ind (j % 3 = 2))]) (w := ((j + 1) / 3 % 2)) (h.text t) rfl rfl rfl rfl rfl pa_xor ?_
  refine Go.alu (pc := 488) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 489) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 490) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 491) (r := 383) (p := 384) (x := W) (v := 1) h rfl rfl (by first | rfl | omega) rfl hW he ?_
  refine Go.aluYes (pc := 492) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 493) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 494) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 495) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 496) (ns := [(j / 3 % 2), 1]) (w := (1 - j / 3 % 2)) (h.text t) rfl rfl rfl rfl rfl (a_flip (by omega) (by decide)) ?_
  refine Go.alu (pc := 497) (ns := [(j % 3), 3]) (w := (8 * (j % 3))) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.sel (b' := [(387, (8 * (j % 3))), (386, (1 - j / 3 % 2)), (304, ((j + 1) / 3 % 2)), (305, ((j + 1) % 3)), (4, (keys k)), (281, (pairs k)), (283, (k.arg 3)), (284, (k.arg 4)), (285, (rows k - 1)), (289, 4398048870400), (293, 4398048608256), (297, 4398049656832), (301, 4398049394688), (302, (i / 3 % 2)), (303, (i % 3)), (14, (B + 148)), (334, (lo k B)), (372, (sp k t.1 i)), (373, q), (375, (j % 3))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 498) (ns := [0 + 1024]) (w := (adr 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 499) (ns := [(adr 0), (8 * (j % 3))]) (w := (adr (8 * (j % 3)))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 500) (ns := [(adr (8 * (j % 3))), 203640]) (w := (adr (8 * (j % 3) + 203640))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 501) (ns := [10000000]) (w := 10000000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 502) (o := (8 * (j % 3) + 203640)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) rfl rfl (by unfold smBytes; omega) (by simp only [qF, sfqF, qE, kvF, sfkF, kvE, tF, tE] <;> omega) (odd_not (by omega)) ?_
  refine Go.alu (pc := 503) (ns := [(adr (8 * (j % 3))), 203592]) (w := (adr (8 * (j % 3) + 203592))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.wait (pc := 504) (o := (8 * (j % 3) + 203592)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) rfl rfl (by unfold smBytes; omega) (by simp only [qF, sfqF, qE, kvF, sfkF, kvE, tF, tE] <;> omega) (odd_not (by omega)) ?_
  refine Go.fence (pc := 505) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 506) (ns := [q, 384, (lo k B)]) (w := (384 * q + (lo k B))) (h.text t) rfl rfl rfl rfl rfl ((a_mad ..).trans (by omega)) ?_
  refine Go.alu (pc := 507) (ns := [(j % 3), 1528, (adr (8 * (j % 3)))]) (w := (adr (1536 * (j % 3)))) (h.text t) rfl rfl rfl rfl rfl (sMad (by omega) (by omega)) ?_
  refine Go.alu (pc := 508) (ns := [(adr (1536 * (j % 3))), 198144]) (w := (adr (1536 * (j % 3) + 198144))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 509) (ns := [(adr (8 * (j % 3))), 203616]) (w := (adr (8 * (j % 3) + 203616))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 510) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 511) (ns := [1152921504606846976]) (w := 1152921504606846976) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.policy (pc := 512) h rfl rfl rfl (by decide) ?_
  refine Go.loadKS (pc := 513) (o := (1536 * (j % 3) + 198144)) (o' := (8 * (j % 3) + 203616)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) rfl rfl (dA rfl (by omega) (by decide) (by omega)) rfl rfl (by omega) (by omega) (by omega) (by simp only [qAt, kvAt, sfqAt, sfkAt, wtAt] <;> omega) (by simp only [qF, sfqF, qE, kvF, sfkF, kvE, tF, tE] <;> omega) ?_
  refine Go.sel (b' := [(400, 1152921504606846976), (399, 0), (398, (adr (8 * (j % 3) + 203616))), (396, (adr (1536 * (j % 3)))), (395, (384 * q + (lo k B))), (304, ((j + 1) / 3 % 2)), (305, ((j + 1) % 3)), (4, (keys k)), (281, (pairs k)), (283, (k.arg 3)), (284, (k.arg 4)), (285, (rows k - 1)), (289, 4398048870400), (293, 4398048608256), (297, 4398049656832), (301, 4398049394688), (302, (i / 3 % 2)), (303, (i % 3)), (14, (B + 148)), (334, (lo k B)), (372, (sp k t.1 i)), (373, q)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 514) (ns := [(384 * q + (lo k B)), 128]) (w := (384 * q + (lo k B) + 128)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 515) (ns := [(adr (1536 * (j % 3))), 198656]) (w := (adr (1536 * (j % 3) + 198656))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.policy (pc := 516) h rfl rfl rfl (by decide) ?_
  refine Go.loadKS (pc := 517) (o := (1536 * (j % 3) + 198656)) (o' := (8 * (j % 3) + 203616)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) rfl rfl (dA rfl (by omega) (by decide) (by omega)) rfl rfl (by omega) (by omega) (by omega) (by simp only [qAt, kvAt, sfqAt, sfkAt, wtAt] <;> omega) (by simp only [qF, sfqF, qE, kvF, sfkF, kvE, tF, tE] <;> omega) ?_
  refine Go.alu (pc := 518) (ns := [(384 * q + (lo k B)), 256]) (w := (384 * q + (lo k B) + 256)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 519) (ns := [(adr (1536 * (j % 3))), 199168]) (w := (adr (1536 * (j % 3) + 199168))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.policy (pc := 520) h rfl rfl rfl (by decide) ?_
  refine Go.loadKS (pc := 521) (o := (1536 * (j % 3) + 199168)) (o' := (8 * (j % 3) + 203616)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) rfl rfl (dA rfl (by omega) (by decide) (by omega)) rfl rfl (by omega) (by omega) (by omega) (by simp only [qAt, kvAt, sfqAt, sfkAt, wtAt] <;> omega) (by simp only [qF, sfqF, qE, kvF, sfkF, kvE, tF, tE] <;> omega) ?_
  refine Go.alu (pc := 522) (ns := [1536]) (w := 1536) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.arrive (pc := 523) (o := (8 * (j % 3) + 203616)) (c0 := 1) (tx := 1536) h rfl rfl (by first | rfl | omega) (.inl rfl) (dA rfl (by omega) (by decide) (by omega)) rfl rfl (by unfold smBytes; omega) (by decide) (by simp only [qF, sfqF, qE, kvF, sfkF, kvE, tF, tE] <;> omega) rfl rfl (by decide) fun v406 => ?_
  refine Go.wbar (pc := 524) h rfl rfl (by first | rfl | omega) ?_
  refine Go.sel (b' := [(304, ((j + 1) / 3 % 2)), (305, ((j + 1) % 3)), (4, (keys k)), (281, (pairs k)), (283, (k.arg 3)), (284, (k.arg 4)), (285, (rows k - 1)), (289, 4398048870400), (293, 4398048608256), (297, 4398049656832), (301, 4398049394688), (302, (i / 3 % 2)), (303, (i % 3)), (14, (B + 148)), (334, (lo k B)), (372, (sp k t.1 i)), (373, q)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

set_option maxHeartbeats 1000000 in
theorem w12_split0 (h : Setup k d) {e : Prop} [Decidable e] (hE : ¬e) {W : Nat} (hW : W = Elected k t.1 (wp t)) (he : (if W = ln t then 1 else 0) = 0) {B i : Nat} (hB : B = t.1.val + 148 * i) (hb : B < pairs k) {j q : Nat} (hq : q < sp k t.1 i) (hm : m = 4 + 3 * (i + 1) + 2 * j)
    (cont : Gone k d t 525 (m + 2) [(304, ((j + 1) / 3 % 2)), (305, ((j + 1) % 3)), (4, (keys k)), (281, (pairs k)), (283, (k.arg 3)), (284, (k.arg 4)), (285, (rows k - 1)), (289, 4398048870400), (293, 4398048608256), (297, 4398049656832), (301, 4398049394688), (302, (i / 3 % 2)), (303, (i % 3)), (14, (B + 148)), (334, (lo k B)), (372, (sp k t.1 i)), (373, q)] F) :
    Gone k d t 482 m [(4, (keys k)), (281, (pairs k)), (283, (k.arg 3)), (284, (k.arg 4)), (285, (rows k - 1)), (289, 4398048870400), (293, 4398048608256), (297, 4398049656832), (301, 4398049394688), (302, (i / 3 % 2)), (303, (i % 3)), (14, (B + 148)), (334, (lo k B)), (372, (sp k t.1 i)), (373, q), (374, (j / 3 % 2)), (375, (j % 3))] (split12 e i j ++ F) := by
  obtain ⟨n, cont⟩ := cont
  have hsm := small h; have hkey := key_lt h hq; rw [← hB] at hkey; have h4 : lo k B % 4 = 0 := by rw [lo_eq]; omega
  simp only [split12, only, hE, ↓reduceIte, List.cons_append, List.nil_append, List.append_assoc]
  refine ⟨n + 15, ?_⟩
  refine Go.alu (pc := 482) (ns := [(j % 3), 1]) (w := ((j % 3) + 1)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 483) (ns := [((j % 3) + 1), 2]) (w := (ind (j % 3 = 2))) (h.text t) rfl rfl rfl rfl rfl st_gt ?_
  refine Go.alu (pc := 484) (ns := [(j % 3), 4294967294]) (w := ((j % 3 + 4294967294) % 4294967296)) (h.text t) rfl rfl rfl rfl rfl (a_add ..) ?_
  refine Go.alu (pc := 485) (ns := [((j % 3 + 4294967294) % 4294967296), ((j % 3) + 1), (ind (j % 3 = 2))]) (w := ((j + 1) % 3)) (h.text t) rfl rfl rfl rfl rfl st_sel ?_
  refine Go.alu (pc := 486) (ns := [1, 0, (ind (j % 3 = 2))]) (w := (ind (j % 3 = 2))) (h.text t) rfl rfl rfl rfl rfl pa_sel ?_
  refine Go.alu (pc := 487) (ns := [(j / 3 % 2), (ind (j % 3 = 2))]) (w := ((j + 1) / 3 % 2)) (h.text t) rfl rfl rfl rfl rfl pa_xor ?_
  refine Go.alu (pc := 488) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 489) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 490) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 491) (r := 383) (p := 384) (x := W) (v := 0) h rfl rfl (by first | rfl | omega) rfl hW he ?_
  refine Go.aluNo (pc := 492) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 493) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 494) (ns := [0, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 495) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.wbar (pc := 524) h rfl rfl (by first | rfl | omega) ?_
  refine Go.sel (b' := [(304, ((j + 1) / 3 % 2)), (305, ((j + 1) % 3)), (4, (keys k)), (281, (pairs k)), (283, (k.arg 3)), (284, (k.arg 4)), (285, (rows k - 1)), (289, 4398048870400), (293, 4398048608256), (297, 4398049656832), (301, 4398049394688), (302, (i / 3 % 2)), (303, (i % 3)), (14, (B + 148)), (334, (lo k B)), (372, (sp k t.1 i)), (373, q)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

set_option maxHeartbeats 1000000 in
theorem w12_turn0 (h : Setup k d) {B i : Nat} (hB : B = t.1.val + 148 * i) (hb : B < pairs k) {j q : Nat} (hq : q + 1 < sp k t.1 i)
    (cont : Gone k d t 482 m [(375, ((j + 1) % 3)), (374, ((j + 1) / 3 % 2)), (373, (q + 1)), (4, (keys k)), (281, (pairs k)), (283, (k.arg 3)), (284, (k.arg 4)), (285, (rows k - 1)), (289, 4398048870400), (293, 4398048608256), (297, 4398049656832), (301, 4398049394688), (302, (i / 3 % 2)), (303, (i % 3)), (14, (B + 148)), (334, (lo k B)), (372, (sp k t.1 i))] F) :
    Gone k d t 525 m [(4, (keys k)), (281, (pairs k)), (283, (k.arg 3)), (284, (k.arg 4)), (285, (rows k - 1)), (289, 4398048870400), (293, 4398048608256), (297, 4398049656832), (301, 4398049394688), (302, (i / 3 % 2)), (303, (i % 3)), (304, ((j + 1) / 3 % 2)), (305, ((j + 1) % 3)), (14, (B + 148)), (334, (lo k B)), (372, (sp k t.1 i)), (373, q)] (F) := by
  obtain ⟨n, cont⟩ := cont
  have hS := sp_small h t.1 i
  refine ⟨n + 6, ?_⟩
  refine Go.alu (pc := 525) (ns := [q, 1]) (w := (q + 1)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 526) (ns := [(q + 1), (sp k t.1 i)]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_eq ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 527) (ns := [((j + 1) / 3 % 2)]) (w := ((j + 1) / 3 % 2)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 528) (ns := [((j + 1) % 3)]) (w := ((j + 1) % 3)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 529) (h.text t) rfl rfl rfl rfl ?_
  refine Go.jump (pc := 530) (h.text t) rfl rfl ?_
  refine Go.sel (b' := [(375, ((j + 1) % 3)), (374, ((j + 1) / 3 % 2)), (373, (q + 1)), (4, (keys k)), (281, (pairs k)), (283, (k.arg 3)), (284, (k.arg 4)), (285, (rows k - 1)), (289, 4398048870400), (293, 4398048608256), (297, 4398049656832), (301, 4398049394688), (302, (i / 3 % 2)), (303, (i % 3)), (14, (B + 148)), (334, (lo k B)), (372, (sp k t.1 i))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

set_option maxHeartbeats 1000000 in
theorem w12_turn1 (h : Setup k d) {B i : Nat} (hB : B = t.1.val + 148 * i) (hb : B < pairs k) {j q : Nat} (hq : q + 1 = sp k t.1 i)
    (cont : Gone k d t 396 m [(4, (keys k)), (281, (pairs k)), (283, (k.arg 3)), (284, (k.arg 4)), (285, (rows k - 1)), (289, 4398048870400), (293, 4398048608256), (297, 4398049656832), (301, 4398049394688), (302, (i / 3 % 2)), (303, (i % 3)), (304, ((j + 1) / 3 % 2)), (305, ((j + 1) % 3)), (14, (B + 148))] F) :
    Gone k d t 525 m [(4, (keys k)), (281, (pairs k)), (283, (k.arg 3)), (284, (k.arg 4)), (285, (rows k - 1)), (289, 4398048870400), (293, 4398048608256), (297, 4398049656832), (301, 4398049394688), (302, (i / 3 % 2)), (303, (i % 3)), (304, ((j + 1) / 3 % 2)), (305, ((j + 1) % 3)), (14, (B + 148)), (334, (lo k B)), (372, (sp k t.1 i)), (373, q)] (F) := by
  obtain ⟨n, cont⟩ := cont
  have hS := sp_small h t.1 i
  refine ⟨n + 5, ?_⟩
  refine Go.alu (pc := 525) (ns := [q, 1]) (w := (q + 1)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 526) (ns := [(q + 1), (sp k t.1 i)]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_eq ..).trans (ind_one (by omega))) ?_
  refine Go.alu (pc := 527) (ns := [((j + 1) / 3 % 2)]) (w := ((j + 1) / 3 % 2)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 528) (ns := [((j + 1) % 3)]) (w := ((j + 1) % 3)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 529) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(4, (keys k)), (281, (pairs k)), (283, (k.arg 3)), (284, (k.arg 4)), (285, (rows k - 1)), (289, 4398048870400), (293, 4398048608256), (297, 4398049656832), (301, 4398049394688), (302, (i / 3 % 2)), (303, (i % 3)), (304, ((j + 1) / 3 % 2)), (305, ((j + 1) % 3)), (14, (B + 148))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

set_option maxHeartbeats 1000000 in
theorem w12_next0 (h : Setup k d) {B i : Nat} (hB : B = t.1.val + 148 * i) (hb : B < pairs k) {j : Nat} (hn : B + 148 < pairs k)
    (cont : Gone k d t 404 m [(303, ((i + 1) % 3)), (302, ((i + 1) / 3 % 2)), (4, (keys k)), (281, (pairs k)), (283, (k.arg 3)), (284, (k.arg 4)), (285, (rows k - 1)), (289, 4398048870400), (293, 4398048608256), (297, 4398049656832), (301, 4398049394688), (304, (j / 3 % 2)), (305, (j % 3)), (14, (B + 148))] F) :
    Gone k d t 396 m [(4, (keys k)), (281, (pairs k)), (283, (k.arg 3)), (284, (k.arg 4)), (285, (rows k - 1)), (289, 4398048870400), (293, 4398048608256), (297, 4398049656832), (301, 4398049394688), (302, (i / 3 % 2)), (303, (i % 3)), (304, (j / 3 % 2)), (305, (j % 3)), (14, (B + 148))] (F) := by
  obtain ⟨n, cont⟩ := cont
  have hsm := small h; have hpp := pairs_eq (k := k)
  refine ⟨n + 8, ?_⟩
  refine Go.alu (pc := 396) (ns := [(i % 3), 1]) (w := ((i % 3) + 1)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 397) (ns := [((i % 3) + 1), 2]) (w := (ind (i % 3 = 2))) (h.text t) rfl rfl rfl rfl rfl st_gt ?_
  refine Go.alu (pc := 398) (ns := [(B + 148), (pairs k)]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_geu ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 399) (ns := [1, 0, (ind (i % 3 = 2))]) (w := (ind (i % 3 = 2))) (h.text t) rfl rfl rfl rfl rfl pa_sel ?_
  refine Go.alu (pc := 400) (ns := [(i / 3 % 2), (ind (i % 3 = 2))]) (w := ((i + 1) / 3 % 2)) (h.text t) rfl rfl rfl rfl rfl pa_xor ?_
  refine Go.alu (pc := 401) (ns := [(i % 3), 4294967294]) (w := ((i % 3 + 4294967294) % 4294967296)) (h.text t) rfl rfl rfl rfl rfl (a_add ..) ?_
  refine Go.alu (pc := 402) (ns := [((i % 3 + 4294967294) % 4294967296), ((i % 3) + 1), (ind (i % 3 = 2))]) (w := ((i + 1) % 3)) (h.text t) rfl rfl rfl rfl rfl st_sel ?_
  refine Go.past (pc := 403) (h.text t) rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(303, ((i + 1) % 3)), (302, ((i + 1) / 3 % 2)), (4, (keys k)), (281, (pairs k)), (283, (k.arg 3)), (284, (k.arg 4)), (285, (rows k - 1)), (289, 4398048870400), (293, 4398048608256), (297, 4398049656832), (301, 4398049394688), (304, (j / 3 % 2)), (305, (j % 3)), (14, (B + 148))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

set_option maxHeartbeats 1000000 in
theorem w12_next1 (h : Setup k d) {B i : Nat} (hB : B = t.1.val + 148 * i) (hb : B < pairs k) {j : Nat} (hn : pairs k ≤ B + 148)
    (cont : Gone k d t 1846 m [] F) :
    Gone k d t 396 m [(4, (keys k)), (281, (pairs k)), (283, (k.arg 3)), (284, (k.arg 4)), (285, (rows k - 1)), (289, 4398048870400), (293, 4398048608256), (297, 4398049656832), (301, 4398049394688), (302, (i / 3 % 2)), (303, (i % 3)), (304, (j / 3 % 2)), (305, (j % 3)), (14, (B + 148))] (F) := by
  obtain ⟨n, cont⟩ := cont
  have hsm := small h; have hpp := pairs_eq (k := k)
  refine ⟨n + 8, ?_⟩
  refine Go.alu (pc := 396) (ns := [(i % 3), 1]) (w := ((i % 3) + 1)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 397) (ns := [((i % 3) + 1), 2]) (w := (ind (i % 3 = 2))) (h.text t) rfl rfl rfl rfl rfl st_gt ?_
  refine Go.alu (pc := 398) (ns := [(B + 148), (pairs k)]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_geu ..).trans (ind_one (by omega))) ?_
  refine Go.alu (pc := 399) (ns := [1, 0, (ind (i % 3 = 2))]) (w := (ind (i % 3 = 2))) (h.text t) rfl rfl rfl rfl rfl pa_sel ?_
  refine Go.alu (pc := 400) (ns := [(i / 3 % 2), (ind (i % 3 = 2))]) (w := ((i + 1) / 3 % 2)) (h.text t) rfl rfl rfl rfl rfl pa_xor ?_
  refine Go.alu (pc := 401) (ns := [(i % 3), 4294967294]) (w := ((i % 3 + 4294967294) % 4294967296)) (h.text t) rfl rfl rfl rfl rfl (a_add ..) ?_
  refine Go.alu (pc := 402) (ns := [((i % 3 + 4294967294) % 4294967296), ((i % 3) + 1), (ind (i % 3 = 2))]) (w := ((i + 1) % 3)) (h.text t) rfl rfl rfl rfl rfl st_sel ?_
  refine Go.taken (pc := 403) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := []) trivial ?_
  exact cont

end
end Lachesis.SparseScores.Pf.Trip
