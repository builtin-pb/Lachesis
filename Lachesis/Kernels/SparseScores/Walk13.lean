import Kernels.SparseScores.Walk

/-! # Warp 13: the copies of the keys

Written by `scripts/walk13.py`. -/

namespace Lachesis.SparseScores.Pf.Trip
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {n m : Nat} {F : List Entry}

set_option maxHeartbeats 1000000 in
theorem w13_head0 (h : Setup k d) {B i : Nat} (hB : B = t.1.val + 148 * i) (hb : B < pairs k) {j : Nat} (hs : sp k t.1 i = 0)
    (cont : Gone k d t 531 m [(14, (B + 148)), (4, (keys k)), (86, (pairs k)), (88, (k.arg 3)), (89, (k.arg 4)), (90, (rows k - 1)), (94, 4398049132544), (95, (j / 3 % 2)), (96, (j % 3))] F) :
    Gone k d t 533 m [(4, (keys k)), (14, B), (86, (pairs k)), (88, (k.arg 3)), (89, (k.arg 4)), (90, (rows k - 1)), (94, 4398049132544), (95, (j / 3 % 2)), (96, (j % 3))] (F) := by
  obtain ⟨n, cont⟩ := cont
  have hsm := small h; have hr0 := rowOf_lt h B 0; have hr1 := rowOf_lt h B 1; have hs0 := span_ok h B 0; have hs1 := span_ok h B 1; have hlo := lo_eq (k := k) B; have hhi := hi_eq (k := k) B; have hpp := pairs_eq (k := k); have hS := sp_small h t.1 i
  have hf : k.arg 3 + 4 * rows k ≤ 2 ^ 64 := addr_lt h .first; have hl : k.arg 4 + 4 * rows k ≤ 2 ^ 64 := addr_lt h .last
  have hsp := sp_eq (k := k) t.1 i; rw [← hB] at hsp
  refine ⟨n + 29, ?_⟩
  refine Go.alu (pc := 533) (ns := [B]) (w := B) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 534) (ns := [B, 148]) (w := (B + 148)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 535) (ns := [B, 1]) (w := (2 * B)) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 2) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 536) (ns := [(2 * B), (rows k - 1)]) (w := (rowOf k B 0)) (h.text t) rfl rfl rfl rfl rfl ((a_min (by omega) (by omega)).trans (by unfold rowOf; omega)) ?_
  refine Go.alu (pc := 537) (ns := [(rowOf k B 0), 4]) (w := (4 * (rowOf k B 0))) (h.text t) rfl rfl rfl rfl rfl ((a_wide (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 538) (ns := [(k.arg 3), (4 * (rowOf k B 0))]) (w := ((k.arg 3) + 4 * (rowOf k B 0))) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.first_ (pc := 539) (B := B) (z := 0) h rfl rfl (dV rfl (by omega) rfl) (by omega) ?_
  refine Go.alu (pc := 540) (ns := [(first k (rowOf k B 0)), (keys k)]) (w := (first k (rowOf k B 0))) (h.text t) rfl rfl rfl rfl rfl ((a_min (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 541) (ns := [(k.arg 4), (4 * (rowOf k B 0))]) (w := ((k.arg 4) + 4 * (rowOf k B 0))) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.last_ (pc := 542) (B := B) (z := 0) h rfl rfl (dV rfl (by omega) rfl) (by omega) ?_
  refine Go.alu (pc := 543) (ns := [(last k (rowOf k B 0)), (keys k)]) (w := (last k (rowOf k B 0))) (h.text t) rfl rfl rfl rfl rfl ((a_min (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 544) (ns := [(2 * B), 1]) (w := (2 * B + 1)) (h.text t) rfl rfl rfl rfl rfl (a_or1 (by omega)) ?_
  refine Go.alu (pc := 545) (ns := [(2 * B + 1), (rows k - 1)]) (w := (rowOf k B 1)) (h.text t) rfl rfl rfl rfl rfl ((a_min (by omega) (by omega)).trans (by unfold rowOf; omega)) ?_
  refine Go.alu (pc := 546) (ns := [(rowOf k B 1), 4]) (w := (4 * (rowOf k B 1))) (h.text t) rfl rfl rfl rfl rfl ((a_wide (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 547) (ns := [(k.arg 3), (4 * (rowOf k B 1))]) (w := ((k.arg 3) + 4 * (rowOf k B 1))) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.first_ (pc := 548) (B := B) (z := 1) h rfl rfl (dV rfl (by omega) rfl) (by omega) ?_
  refine Go.sel (b' := [(423, (first k (rowOf k B 1))), (421, (4 * (rowOf k B 1))), (418, (last k (rowOf k B 0))), (415, (first k (rowOf k B 0))), (14, (B + 148)), (4, (keys k)), (86, (pairs k)), (88, (k.arg 3)), (89, (k.arg 4)), (90, (rows k - 1)), (94, 4398049132544), (95, (j / 3 % 2)), (96, (j % 3))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 549) (ns := [(first k (rowOf k B 1)), (keys k)]) (w := (ind ((first k (rowOf k B 1)) % 2 ^ 32 < keys k % 2 ^ 32))) (h.text t) rfl rfl rfl rfl rfl (a_ltu ..) ?_
  refine Go.alu (pc := 550) (ns := [(first k (rowOf k B 0)), (first k (rowOf k B 1))]) (w := (min (first k (rowOf k B 0)) (first k (rowOf k B 1)))) (h.text t) rfl rfl rfl rfl rfl ((a_min (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 551) (ns := [(min (first k (rowOf k B 0)) (first k (rowOf k B 1))), (first k (rowOf k B 0)), (ind ((first k (rowOf k B 1)) % 2 ^ 32 < keys k % 2 ^ 32))]) (w := (min (first k (rowOf k B 0)) (first k (rowOf k B 1)))) (h.text t) rfl rfl rfl rfl rfl ((a_sel_ind ..).trans (by split <;> omega)) ?_
  refine Go.alu (pc := 552) (ns := [(k.arg 4), (4 * (rowOf k B 1))]) (w := ((k.arg 4) + 4 * (rowOf k B 1))) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.last_ (pc := 553) (B := B) (z := 1) h rfl rfl (dV rfl (by omega) rfl) (by omega) ?_
  refine Go.alu (pc := 554) (ns := [(last k (rowOf k B 1)), (keys k)]) (w := (ind ((last k (rowOf k B 1)) % 2 ^ 32 < keys k % 2 ^ 32))) (h.text t) rfl rfl rfl rfl rfl (a_ltu ..) ?_
  refine Go.alu (pc := 555) (ns := [(last k (rowOf k B 0)), (last k (rowOf k B 1))]) (w := (max (last k (rowOf k B 0)) (last k (rowOf k B 1)))) (h.text t) rfl rfl rfl rfl rfl (a_max (by omega) (by omega)) ?_
  refine Go.alu (pc := 556) (ns := [(max (last k (rowOf k B 0)) (last k (rowOf k B 1))), (keys k), (ind ((last k (rowOf k B 1)) % 2 ^ 32 < keys k % 2 ^ 32))]) (w := (hi k B)) (h.text t) rfl rfl rfl rfl rfl ((a_sel_ind ..).trans (by split <;> omega)) ?_
  refine Go.alu (pc := 557) (ns := [(min (first k (rowOf k B 0)) (first k (rowOf k B 1))), 4294967292]) (w := (lo k B)) (h.text t) rfl rfl rfl rfl rfl ((a_four (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 558) (ns := [(hi k B), (lo k B)]) (w := (hi k B - lo k B)) (h.text t) rfl rfl rfl rfl rfl (a_sub_nat (by omega) (by omega)) ?_
  refine Go.alu (pc := 559) (ns := [(hi k B - lo k B), 383]) (w := ((hi k B - lo k B) + 383)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 560) (ns := [((hi k B - lo k B) + 383), 384]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_ltu ..).trans (ind_one (by omega))) ?_
  refine Go.taken (pc := 561) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(14, (B + 148)), (4, (keys k)), (86, (pairs k)), (88, (k.arg 3)), (89, (k.arg 4)), (90, (rows k - 1)), (94, 4398049132544), (95, (j / 3 % 2)), (96, (j % 3))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

set_option maxHeartbeats 1000000 in
theorem w13_head1 (h : Setup k d) {B i : Nat} (hB : B = t.1.val + 148 * i) (hb : B < pairs k) {j : Nat} (hs : 0 < sp k t.1 i)
    (cont : Gone k d t 567 m [(440, (j % 3)), (439, (j / 3 % 2)), (438, 0), (437, (sp k t.1 i)), (432, (lo k B)), (14, (B + 148)), (4, (keys k)), (86, (pairs k)), (88, (k.arg 3)), (89, (k.arg 4)), (90, (rows k - 1)), (94, 4398049132544)] F) :
    Gone k d t 533 m [(4, (keys k)), (14, B), (86, (pairs k)), (88, (k.arg 3)), (89, (k.arg 4)), (90, (rows k - 1)), (94, 4398049132544), (95, (j / 3 % 2)), (96, (j % 3))] (F) := by
  obtain ⟨n, cont⟩ := cont
  have hsm := small h; have hr0 := rowOf_lt h B 0; have hr1 := rowOf_lt h B 1; have hs0 := span_ok h B 0; have hs1 := span_ok h B 1; have hlo := lo_eq (k := k) B; have hhi := hi_eq (k := k) B; have hpp := pairs_eq (k := k); have hS := sp_small h t.1 i
  have hf : k.arg 3 + 4 * rows k ≤ 2 ^ 64 := addr_lt h .first; have hl : k.arg 4 + 4 * rows k ≤ 2 ^ 64 := addr_lt h .last
  have hsp := sp_eq (k := k) t.1 i; rw [← hB] at hsp
  refine ⟨n + 34, ?_⟩
  refine Go.alu (pc := 533) (ns := [B]) (w := B) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 534) (ns := [B, 148]) (w := (B + 148)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 535) (ns := [B, 1]) (w := (2 * B)) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 2) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 536) (ns := [(2 * B), (rows k - 1)]) (w := (rowOf k B 0)) (h.text t) rfl rfl rfl rfl rfl ((a_min (by omega) (by omega)).trans (by unfold rowOf; omega)) ?_
  refine Go.alu (pc := 537) (ns := [(rowOf k B 0), 4]) (w := (4 * (rowOf k B 0))) (h.text t) rfl rfl rfl rfl rfl ((a_wide (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 538) (ns := [(k.arg 3), (4 * (rowOf k B 0))]) (w := ((k.arg 3) + 4 * (rowOf k B 0))) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.first_ (pc := 539) (B := B) (z := 0) h rfl rfl (dV rfl (by omega) rfl) (by omega) ?_
  refine Go.alu (pc := 540) (ns := [(first k (rowOf k B 0)), (keys k)]) (w := (first k (rowOf k B 0))) (h.text t) rfl rfl rfl rfl rfl ((a_min (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 541) (ns := [(k.arg 4), (4 * (rowOf k B 0))]) (w := ((k.arg 4) + 4 * (rowOf k B 0))) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.last_ (pc := 542) (B := B) (z := 0) h rfl rfl (dV rfl (by omega) rfl) (by omega) ?_
  refine Go.alu (pc := 543) (ns := [(last k (rowOf k B 0)), (keys k)]) (w := (last k (rowOf k B 0))) (h.text t) rfl rfl rfl rfl rfl ((a_min (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 544) (ns := [(2 * B), 1]) (w := (2 * B + 1)) (h.text t) rfl rfl rfl rfl rfl (a_or1 (by omega)) ?_
  refine Go.alu (pc := 545) (ns := [(2 * B + 1), (rows k - 1)]) (w := (rowOf k B 1)) (h.text t) rfl rfl rfl rfl rfl ((a_min (by omega) (by omega)).trans (by unfold rowOf; omega)) ?_
  refine Go.alu (pc := 546) (ns := [(rowOf k B 1), 4]) (w := (4 * (rowOf k B 1))) (h.text t) rfl rfl rfl rfl rfl ((a_wide (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 547) (ns := [(k.arg 3), (4 * (rowOf k B 1))]) (w := ((k.arg 3) + 4 * (rowOf k B 1))) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.first_ (pc := 548) (B := B) (z := 1) h rfl rfl (dV rfl (by omega) rfl) (by omega) ?_
  refine Go.sel (b' := [(423, (first k (rowOf k B 1))), (421, (4 * (rowOf k B 1))), (418, (last k (rowOf k B 0))), (415, (first k (rowOf k B 0))), (14, (B + 148)), (4, (keys k)), (86, (pairs k)), (88, (k.arg 3)), (89, (k.arg 4)), (90, (rows k - 1)), (94, 4398049132544), (95, (j / 3 % 2)), (96, (j % 3))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 549) (ns := [(first k (rowOf k B 1)), (keys k)]) (w := (ind ((first k (rowOf k B 1)) % 2 ^ 32 < keys k % 2 ^ 32))) (h.text t) rfl rfl rfl rfl rfl (a_ltu ..) ?_
  refine Go.alu (pc := 550) (ns := [(first k (rowOf k B 0)), (first k (rowOf k B 1))]) (w := (min (first k (rowOf k B 0)) (first k (rowOf k B 1)))) (h.text t) rfl rfl rfl rfl rfl ((a_min (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 551) (ns := [(min (first k (rowOf k B 0)) (first k (rowOf k B 1))), (first k (rowOf k B 0)), (ind ((first k (rowOf k B 1)) % 2 ^ 32 < keys k % 2 ^ 32))]) (w := (min (first k (rowOf k B 0)) (first k (rowOf k B 1)))) (h.text t) rfl rfl rfl rfl rfl ((a_sel_ind ..).trans (by split <;> omega)) ?_
  refine Go.alu (pc := 552) (ns := [(k.arg 4), (4 * (rowOf k B 1))]) (w := ((k.arg 4) + 4 * (rowOf k B 1))) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.last_ (pc := 553) (B := B) (z := 1) h rfl rfl (dV rfl (by omega) rfl) (by omega) ?_
  refine Go.alu (pc := 554) (ns := [(last k (rowOf k B 1)), (keys k)]) (w := (ind ((last k (rowOf k B 1)) % 2 ^ 32 < keys k % 2 ^ 32))) (h.text t) rfl rfl rfl rfl rfl (a_ltu ..) ?_
  refine Go.alu (pc := 555) (ns := [(last k (rowOf k B 0)), (last k (rowOf k B 1))]) (w := (max (last k (rowOf k B 0)) (last k (rowOf k B 1)))) (h.text t) rfl rfl rfl rfl rfl (a_max (by omega) (by omega)) ?_
  refine Go.alu (pc := 556) (ns := [(max (last k (rowOf k B 0)) (last k (rowOf k B 1))), (keys k), (ind ((last k (rowOf k B 1)) % 2 ^ 32 < keys k % 2 ^ 32))]) (w := (hi k B)) (h.text t) rfl rfl rfl rfl rfl ((a_sel_ind ..).trans (by split <;> omega)) ?_
  refine Go.alu (pc := 557) (ns := [(min (first k (rowOf k B 0)) (first k (rowOf k B 1))), 4294967292]) (w := (lo k B)) (h.text t) rfl rfl rfl rfl rfl ((a_four (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 558) (ns := [(hi k B), (lo k B)]) (w := (hi k B - lo k B)) (h.text t) rfl rfl rfl rfl rfl (a_sub_nat (by omega) (by omega)) ?_
  refine Go.alu (pc := 559) (ns := [(hi k B - lo k B), 383]) (w := ((hi k B - lo k B) + 383)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 560) (ns := [((hi k B - lo k B) + 383), 384]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_ltu ..).trans (ind_zero (by omega))) ?_
  refine Go.past (pc := 561) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 562) (ns := [((hi k B - lo k B) + 383), 2863311531]) (w := (((hi k B - lo k B + 383) * 2863311531 / 4294967296))) (h.text t) rfl rfl rfl rfl rfl (a_hi (by omega)) ?_
  refine Go.alu (pc := 563) (ns := [(((hi k B - lo k B + 383) * 2863311531 / 4294967296)), 8]) (w := (sp k t.1 i)) (h.text t) rfl rfl rfl rfl rfl ((a_384s (by omega)).trans hsp.symm) ?_
  refine Go.alu (pc := 564) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(438, 0), (437, (sp k t.1 i)), (432, (lo k B)), (14, (B + 148)), (4, (keys k)), (86, (pairs k)), (88, (k.arg 3)), (89, (k.arg 4)), (90, (rows k - 1)), (94, 4398049132544), (95, (j / 3 % 2)), (96, (j % 3))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 565) (ns := [(j / 3 % 2)]) (w := (j / 3 % 2)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 566) (ns := [(j % 3)]) (w := (j % 3)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(440, (j % 3)), (439, (j / 3 % 2)), (438, 0), (437, (sp k t.1 i)), (432, (lo k B)), (14, (B + 148)), (4, (keys k)), (86, (pairs k)), (88, (k.arg 3)), (89, (k.arg 4)), (90, (rows k - 1)), (94, 4398049132544)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

set_option maxHeartbeats 1000000 in
theorem w13_split1 (h : Setup k d) {e : Prop} [Decidable e] (hE : e) {W : Nat} (hW : W = Elected k t.1 (wp t)) (he : (if W = ln t then 1 else 0) = 1) {B i : Nat} (hB : B = t.1.val + 148 * i) (hb : B < pairs k) {j q : Nat} (hq : q < sp k t.1 i) (hm : m = 5 + 2 * j)
    (cont : Gone k d t 608 (m + 2) [(95, ((j + 1) / 3 % 2)), (96, ((j + 1) % 3)), (4, (keys k)), (14, (B + 148)), (86, (pairs k)), (88, (k.arg 3)), (89, (k.arg 4)), (90, (rows k - 1)), (94, 4398049132544), (432, (lo k B)), (437, (sp k t.1 i)), (438, q)] F) :
    Gone k d t 567 m [(4, (keys k)), (14, (B + 148)), (86, (pairs k)), (88, (k.arg 3)), (89, (k.arg 4)), (90, (rows k - 1)), (94, 4398049132544), (432, (lo k B)), (437, (sp k t.1 i)), (438, q), (439, (j / 3 % 2)), (440, (j % 3))] (split13 e i j ++ F) := by
  obtain ⟨n, cont⟩ := cont
  have hsm := small h; have hkey := key_lt h hq; rw [← hB] at hkey; have h4 : lo k B % 4 = 0 := by rw [lo_eq]; omega
  simp only [split13, only, hE, ↓reduceIte, List.cons_append, List.nil_append, List.append_assoc]
  refine ⟨n + 41, ?_⟩
  refine Go.alu (pc := 567) (ns := [(j % 3), 1]) (w := ((j % 3) + 1)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 568) (ns := [((j % 3) + 1), 2]) (w := (ind (j % 3 = 2))) (h.text t) rfl rfl rfl rfl rfl st_gt ?_
  refine Go.alu (pc := 569) (ns := [(j % 3), 4294967294]) (w := ((j % 3 + 4294967294) % 4294967296)) (h.text t) rfl rfl rfl rfl rfl (a_add ..) ?_
  refine Go.alu (pc := 570) (ns := [((j % 3 + 4294967294) % 4294967296), ((j % 3) + 1), (ind (j % 3 = 2))]) (w := ((j + 1) % 3)) (h.text t) rfl rfl rfl rfl rfl st_sel ?_
  refine Go.alu (pc := 571) (ns := [1, 0, (ind (j % 3 = 2))]) (w := (ind (j % 3 = 2))) (h.text t) rfl rfl rfl rfl rfl pa_sel ?_
  refine Go.alu (pc := 572) (ns := [(j / 3 % 2), (ind (j % 3 = 2))]) (w := ((j + 1) / 3 % 2)) (h.text t) rfl rfl rfl rfl rfl pa_xor ?_
  refine Go.alu (pc := 573) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 574) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 575) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 576) (r := 448) (p := 449) (x := W) (v := 1) h rfl rfl (by first | rfl | omega) rfl hW he ?_
  refine Go.aluYes (pc := 577) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 578) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 579) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 580) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 581) (ns := [(j / 3 % 2), 1]) (w := (1 - j / 3 % 2)) (h.text t) rfl rfl rfl rfl rfl (a_flip (by omega) (by decide)) ?_
  refine Go.alu (pc := 582) (ns := [(j % 3), 3]) (w := (8 * (j % 3))) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.sel (b' := [(452, (8 * (j % 3))), (451, (1 - j / 3 % 2)), (95, ((j + 1) / 3 % 2)), (96, ((j + 1) % 3)), (4, (keys k)), (14, (B + 148)), (86, (pairs k)), (88, (k.arg 3)), (89, (k.arg 4)), (90, (rows k - 1)), (94, 4398049132544), (432, (lo k B)), (437, (sp k t.1 i)), (438, q), (440, (j % 3))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 583) (ns := [0 + 1024]) (w := (adr 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 584) (ns := [(adr 0), (8 * (j % 3))]) (w := (adr (8 * (j % 3)))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 585) (ns := [(adr (8 * (j % 3))), 203640]) (w := (adr (8 * (j % 3) + 203640))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 586) (ns := [10000000]) (w := 10000000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 587) (o := (8 * (j % 3) + 203640)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) rfl rfl (by unfold smBytes; omega) (by simp only [qF, sfqF, qE, kvF, sfkF, kvE, tF, tE] <;> omega) (odd_not (by omega)) ?_
  refine Go.alu (pc := 588) (ns := [(adr (8 * (j % 3))), 203592]) (w := (adr (8 * (j % 3) + 203592))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.wait (pc := 589) (o := (8 * (j % 3) + 203592)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) rfl rfl (by unfold smBytes; omega) (by simp only [qF, sfqF, qE, kvF, sfkF, kvE, tF, tE] <;> omega) (odd_not (by omega)) ?_
  refine Go.alu (pc := 590) (ns := [q, 384, (lo k B)]) (w := (384 * q + (lo k B))) (h.text t) rfl rfl rfl rfl rfl ((a_mad ..).trans (by omega)) ?_
  refine Go.alu (pc := 591) (ns := [(j % 3), 49144, (adr (8 * (j % 3)))]) (w := (adr (49152 * (j % 3)))) (h.text t) rfl rfl rfl rfl rfl (sMad (by omega) (by omega)) ?_
  refine Go.alu (pc := 592) (ns := [(adr (49152 * (j % 3))), 49152]) (w := (adr (49152 * (j % 3) + 49152))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 593) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 594) (ns := [1152921504606846976]) (w := 1152921504606846976) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.policy (pc := 595) h rfl rfl rfl (by decide) ?_
  refine Go.loadK (pc := 596) (o := (49152 * (j % 3) + 49152)) (o' := (8 * (j % 3) + 203592)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) rfl rfl (dA rfl (by omega) (by decide) (by omega)) rfl rfl (by omega) (by omega) (by omega) (by simp only [qAt, kvAt, sfqAt, sfkAt, wtAt] <;> omega) (by simp only [qF, sfqF, qE, kvF, sfkF, kvE, tF, tE] <;> omega) ?_
  refine Go.alu (pc := 597) (ns := [(384 * q + (lo k B)), 128]) (w := (384 * q + (lo k B) + 128)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 598) (ns := [(adr (49152 * (j % 3))), 65536]) (w := (adr (49152 * (j % 3) + 65536))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.sel (b' := [(466, (adr (49152 * (j % 3) + 65536))), (465, (384 * q + (lo k B) + 128)), (464, 1152921504606846976), (463, 0), (461, (adr (49152 * (j % 3)))), (460, (384 * q + (lo k B))), (458, (adr (8 * (j % 3) + 203592))), (95, ((j + 1) / 3 % 2)), (96, ((j + 1) % 3)), (4, (keys k)), (14, (B + 148)), (86, (pairs k)), (88, (k.arg 3)), (89, (k.arg 4)), (90, (rows k - 1)), (94, 4398049132544), (432, (lo k B)), (437, (sp k t.1 i)), (438, q)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.policy (pc := 599) h rfl rfl rfl (by decide) ?_
  refine Go.loadK (pc := 600) (o := (49152 * (j % 3) + 65536)) (o' := (8 * (j % 3) + 203592)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) rfl rfl (dA rfl (by omega) (by decide) (by omega)) rfl rfl (by omega) (by omega) (by omega) (by simp only [qAt, kvAt, sfqAt, sfkAt, wtAt] <;> omega) (by simp only [qF, sfqF, qE, kvF, sfkF, kvE, tF, tE] <;> omega) ?_
  refine Go.alu (pc := 601) (ns := [(384 * q + (lo k B)), 256]) (w := (384 * q + (lo k B) + 256)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 602) (ns := [(adr (49152 * (j % 3))), 81920]) (w := (adr (49152 * (j % 3) + 81920))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.policy (pc := 603) h rfl rfl rfl (by decide) ?_
  refine Go.loadK (pc := 604) (o := (49152 * (j % 3) + 81920)) (o' := (8 * (j % 3) + 203592)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) rfl rfl (dA rfl (by omega) (by decide) (by omega)) rfl rfl (by omega) (by omega) (by omega) (by simp only [qAt, kvAt, sfqAt, sfkAt, wtAt] <;> omega) (by simp only [qF, sfqF, qE, kvF, sfkF, kvE, tF, tE] <;> omega) ?_
  refine Go.alu (pc := 605) (ns := [49152]) (w := 49152) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.arrive (pc := 606) (o := (8 * (j % 3) + 203592)) (c0 := 1) (tx := 49152) h rfl rfl (by first | rfl | omega) (.inl rfl) (dA rfl (by omega) (by decide) (by omega)) rfl rfl (by unfold smBytes; omega) (by decide) (by simp only [qF, sfqF, qE, kvF, sfkF, kvE, tF, tE] <;> omega) rfl rfl (by decide) fun v470 => ?_
  refine Go.wbar (pc := 607) h rfl rfl (by first | rfl | omega) ?_
  refine Go.sel (b' := [(95, ((j + 1) / 3 % 2)), (96, ((j + 1) % 3)), (4, (keys k)), (14, (B + 148)), (86, (pairs k)), (88, (k.arg 3)), (89, (k.arg 4)), (90, (rows k - 1)), (94, 4398049132544), (432, (lo k B)), (437, (sp k t.1 i)), (438, q)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

set_option maxHeartbeats 1000000 in
theorem w13_split0 (h : Setup k d) {e : Prop} [Decidable e] (hE : ¬e) {W : Nat} (hW : W = Elected k t.1 (wp t)) (he : (if W = ln t then 1 else 0) = 0) {B i : Nat} (hB : B = t.1.val + 148 * i) (hb : B < pairs k) {j q : Nat} (hq : q < sp k t.1 i) (hm : m = 5 + 2 * j)
    (cont : Gone k d t 608 (m + 2) [(95, ((j + 1) / 3 % 2)), (96, ((j + 1) % 3)), (4, (keys k)), (14, (B + 148)), (86, (pairs k)), (88, (k.arg 3)), (89, (k.arg 4)), (90, (rows k - 1)), (94, 4398049132544), (432, (lo k B)), (437, (sp k t.1 i)), (438, q)] F) :
    Gone k d t 567 m [(4, (keys k)), (14, (B + 148)), (86, (pairs k)), (88, (k.arg 3)), (89, (k.arg 4)), (90, (rows k - 1)), (94, 4398049132544), (432, (lo k B)), (437, (sp k t.1 i)), (438, q), (439, (j / 3 % 2)), (440, (j % 3))] (split13 e i j ++ F) := by
  obtain ⟨n, cont⟩ := cont
  have hsm := small h; have hkey := key_lt h hq; rw [← hB] at hkey; have h4 : lo k B % 4 = 0 := by rw [lo_eq]; omega
  simp only [split13, only, hE, ↓reduceIte, List.cons_append, List.nil_append, List.append_assoc]
  refine ⟨n + 15, ?_⟩
  refine Go.alu (pc := 567) (ns := [(j % 3), 1]) (w := ((j % 3) + 1)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 568) (ns := [((j % 3) + 1), 2]) (w := (ind (j % 3 = 2))) (h.text t) rfl rfl rfl rfl rfl st_gt ?_
  refine Go.alu (pc := 569) (ns := [(j % 3), 4294967294]) (w := ((j % 3 + 4294967294) % 4294967296)) (h.text t) rfl rfl rfl rfl rfl (a_add ..) ?_
  refine Go.alu (pc := 570) (ns := [((j % 3 + 4294967294) % 4294967296), ((j % 3) + 1), (ind (j % 3 = 2))]) (w := ((j + 1) % 3)) (h.text t) rfl rfl rfl rfl rfl st_sel ?_
  refine Go.alu (pc := 571) (ns := [1, 0, (ind (j % 3 = 2))]) (w := (ind (j % 3 = 2))) (h.text t) rfl rfl rfl rfl rfl pa_sel ?_
  refine Go.alu (pc := 572) (ns := [(j / 3 % 2), (ind (j % 3 = 2))]) (w := ((j + 1) / 3 % 2)) (h.text t) rfl rfl rfl rfl rfl pa_xor ?_
  refine Go.alu (pc := 573) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 574) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 575) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 576) (r := 448) (p := 449) (x := W) (v := 0) h rfl rfl (by first | rfl | omega) rfl hW he ?_
  refine Go.aluNo (pc := 577) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 578) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 579) (ns := [0, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 580) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.wbar (pc := 607) h rfl rfl (by first | rfl | omega) ?_
  refine Go.sel (b' := [(95, ((j + 1) / 3 % 2)), (96, ((j + 1) % 3)), (4, (keys k)), (14, (B + 148)), (86, (pairs k)), (88, (k.arg 3)), (89, (k.arg 4)), (90, (rows k - 1)), (94, 4398049132544), (432, (lo k B)), (437, (sp k t.1 i)), (438, q)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

set_option maxHeartbeats 1000000 in
theorem w13_turn0 (h : Setup k d) {B i : Nat} (hB : B = t.1.val + 148 * i) (hb : B < pairs k) {j q : Nat} (hq : q + 1 < sp k t.1 i)
    (cont : Gone k d t 567 m [(440, ((j + 1) % 3)), (439, ((j + 1) / 3 % 2)), (438, (q + 1)), (4, (keys k)), (14, (B + 148)), (86, (pairs k)), (88, (k.arg 3)), (89, (k.arg 4)), (90, (rows k - 1)), (94, 4398049132544), (432, (lo k B)), (437, (sp k t.1 i))] F) :
    Gone k d t 608 m [(4, (keys k)), (14, (B + 148)), (86, (pairs k)), (88, (k.arg 3)), (89, (k.arg 4)), (90, (rows k - 1)), (94, 4398049132544), (432, (lo k B)), (437, (sp k t.1 i)), (438, q), (95, ((j + 1) / 3 % 2)), (96, ((j + 1) % 3))] (F) := by
  obtain ⟨n, cont⟩ := cont
  have hsm := small h; have hkey := key_lt h (q := q) (i := i) (c := t.1) (by omega); rw [← hB] at hkey; have hS := sp_small h t.1 i
  refine ⟨n + 6, ?_⟩
  refine Go.alu (pc := 608) (ns := [q, 1]) (w := (q + 1)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 609) (ns := [(q + 1), (sp k t.1 i)]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_eq ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 610) (ns := [((j + 1) / 3 % 2)]) (w := ((j + 1) / 3 % 2)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 611) (ns := [((j + 1) % 3)]) (w := ((j + 1) % 3)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 612) (h.text t) rfl rfl rfl rfl ?_
  refine Go.jump (pc := 613) (h.text t) rfl rfl ?_
  refine Go.sel (b' := [(440, ((j + 1) % 3)), (439, ((j + 1) / 3 % 2)), (438, (q + 1)), (4, (keys k)), (14, (B + 148)), (86, (pairs k)), (88, (k.arg 3)), (89, (k.arg 4)), (90, (rows k - 1)), (94, 4398049132544), (432, (lo k B)), (437, (sp k t.1 i))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

set_option maxHeartbeats 1000000 in
theorem w13_turn1 (h : Setup k d) {B i : Nat} (hB : B = t.1.val + 148 * i) (hb : B < pairs k) {j q : Nat} (hq : q + 1 = sp k t.1 i)
    (cont : Gone k d t 531 m [(4, (keys k)), (14, (B + 148)), (86, (pairs k)), (88, (k.arg 3)), (89, (k.arg 4)), (90, (rows k - 1)), (94, 4398049132544), (95, ((j + 1) / 3 % 2)), (96, ((j + 1) % 3))] F) :
    Gone k d t 608 m [(4, (keys k)), (14, (B + 148)), (86, (pairs k)), (88, (k.arg 3)), (89, (k.arg 4)), (90, (rows k - 1)), (94, 4398049132544), (432, (lo k B)), (437, (sp k t.1 i)), (438, q), (95, ((j + 1) / 3 % 2)), (96, ((j + 1) % 3))] (F) := by
  obtain ⟨n, cont⟩ := cont
  have hsm := small h; have hkey := key_lt h (q := q) (i := i) (c := t.1) (by omega); rw [← hB] at hkey; have hS := sp_small h t.1 i
  refine ⟨n + 5, ?_⟩
  refine Go.alu (pc := 608) (ns := [q, 1]) (w := (q + 1)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 609) (ns := [(q + 1), (sp k t.1 i)]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_eq ..).trans (ind_one (by omega))) ?_
  refine Go.alu (pc := 610) (ns := [((j + 1) / 3 % 2)]) (w := ((j + 1) / 3 % 2)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 611) (ns := [((j + 1) % 3)]) (w := ((j + 1) % 3)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 612) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(4, (keys k)), (14, (B + 148)), (86, (pairs k)), (88, (k.arg 3)), (89, (k.arg 4)), (90, (rows k - 1)), (94, 4398049132544), (95, ((j + 1) / 3 % 2)), (96, ((j + 1) % 3))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

set_option maxHeartbeats 1000000 in
theorem w13_next0 (h : Setup k d) {B i : Nat} (hB : B = t.1.val + 148 * i) (hb : B < pairs k) {j : Nat} (hn : B + 148 < pairs k)
    (cont : Gone k d t 533 m [(4, (keys k)), (14, (B + 148)), (86, (pairs k)), (88, (k.arg 3)), (89, (k.arg 4)), (90, (rows k - 1)), (94, 4398049132544), (95, (j / 3 % 2)), (96, (j % 3))] F) :
    Gone k d t 531 m [(4, (keys k)), (14, (B + 148)), (86, (pairs k)), (88, (k.arg 3)), (89, (k.arg 4)), (90, (rows k - 1)), (94, 4398049132544), (95, (j / 3 % 2)), (96, (j % 3))] (F) := by
  obtain ⟨n, cont⟩ := cont
  have hsm := small h; have hpp := pairs_eq (k := k)
  refine ⟨n + 2, ?_⟩
  refine Go.alu (pc := 531) (ns := [(B + 148), (pairs k)]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_geu ..).trans (ind_zero (by omega))) ?_
  refine Go.past (pc := 532) (h.text t) rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(4, (keys k)), (14, (B + 148)), (86, (pairs k)), (88, (k.arg 3)), (89, (k.arg 4)), (90, (rows k - 1)), (94, 4398049132544), (95, (j / 3 % 2)), (96, (j % 3))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

set_option maxHeartbeats 1000000 in
theorem w13_next1 (h : Setup k d) {B i : Nat} (hB : B = t.1.val + 148 * i) (hb : B < pairs k) {j : Nat} (hn : pairs k ≤ B + 148)
    (cont : Gone k d t 1846 m [] F) :
    Gone k d t 531 m [(4, (keys k)), (14, (B + 148)), (86, (pairs k)), (88, (k.arg 3)), (89, (k.arg 4)), (90, (rows k - 1)), (94, 4398049132544), (95, (j / 3 % 2)), (96, (j % 3))] (F) := by
  obtain ⟨n, cont⟩ := cont
  have hsm := small h; have hpp := pairs_eq (k := k)
  refine ⟨n + 2, ?_⟩
  refine Go.alu (pc := 531) (ns := [(B + 148), (pairs k)]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_geu ..).trans (ind_one (by omega))) ?_
  refine Go.taken (pc := 532) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := []) trivial ?_
  exact cont

end
end Lachesis.SparseScores.Pf.Trip
