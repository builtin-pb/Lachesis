import Kernels.SparseScores.Walk

/-! # Warp 14: the scales are turned

Written by `scripts/walk14.py`. -/

namespace Lachesis.SparseScores.Pf.Trip
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {n m : Nat} {F : List Entry}

set_option maxHeartbeats 1000000 in
theorem w14_head1 (h : Setup k d) {e : Prop} [Decidable e] (hE : e) {W : Nat} (hW : W = Elected k t.1 (wp t)) (he : (if W = ln t then 1 else 0) = 1) {B i : Nat} (hB : B = t.1.val + 148 * i) (hb : B < pairs k) {j : Nat} (hm : m = 5 + 3 * i + 5 * pre k t.1 i)
    (cont : Gone k d t 707 (m + 3) [(526, (4 * (ln t))), (518, ((hi k B - lo k B) + 383)), (14, (B + 148)), (4, (keys k)), (19, (ln t)), (478, (pairs k)), (480, (k.arg 3)), (481, (k.arg 4)), (482, (rows k - 1)), (483, (16 * (ln t))), (484, (i / 3 % 2)), (485, (i % 3)), (486, (j / 3 % 2)), (487, (j % 3))] F) :
    Gone k d t 642 m [(4, (keys k)), (19, (ln t)), (478, (pairs k)), (480, (k.arg 3)), (481, (k.arg 4)), (482, (rows k - 1)), (483, (16 * (ln t))), (484, (i / 3 % 2)), (485, (i % 3)), (486, (j / 3 % 2)), (487, (j % 3)), (14, B)] (head14 k t.1 e i ++ F) := by
  obtain ⟨n, cont⟩ := cont
  have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hsm := small h; have hr0 := rowOf_lt h B 0; have hr1 := rowOf_lt h B 1; have hs0 := span_ok h B 0; have hs1 := span_ok h B 1; have hlo := lo_eq (k := k) B; have hhi := hi_eq (k := k) B; have hpp := pairs_eq (k := k); have hS := sp_small h t.1 i
  have hf : k.arg 3 + 4 * rows k ≤ 2 ^ 64 := addr_lt h .first; have hl : k.arg 4 + 4 * rows k ≤ 2 ^ 64 := addr_lt h .last
  have hsp := sp_eq (k := k) t.1 i; rw [← hB] at hsp
  simp only [head14, turn, only, hE, ↓reduceIte, List.cons_append, List.nil_append, List.append_assoc]
  refine ⟨n + 65, ?_⟩
  refine Go.alu (pc := 642) (ns := [B]) (w := B) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 643) (ns := [B, 148]) (w := (B + 148)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 644) (ns := [B, 1]) (w := (2 * B)) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 2) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 645) (ns := [(2 * B), (rows k - 1)]) (w := (rowOf k B 0)) (h.text t) rfl rfl rfl rfl rfl ((a_min (by omega) (by omega)).trans (by unfold rowOf; omega)) ?_
  refine Go.alu (pc := 646) (ns := [(rowOf k B 0), 4]) (w := (4 * (rowOf k B 0))) (h.text t) rfl rfl rfl rfl rfl ((a_wide (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 647) (ns := [(k.arg 3), (4 * (rowOf k B 0))]) (w := ((k.arg 3) + 4 * (rowOf k B 0))) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.first_ (pc := 648) (B := B) (z := 0) h rfl rfl (dV rfl (by omega) rfl) (by omega) ?_
  refine Go.alu (pc := 649) (ns := [(first k (rowOf k B 0)), (keys k)]) (w := (first k (rowOf k B 0))) (h.text t) rfl rfl rfl rfl rfl ((a_min (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 650) (ns := [(k.arg 4), (4 * (rowOf k B 0))]) (w := ((k.arg 4) + 4 * (rowOf k B 0))) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.last_ (pc := 651) (B := B) (z := 0) h rfl rfl (dV rfl (by omega) rfl) (by omega) ?_
  refine Go.alu (pc := 652) (ns := [(last k (rowOf k B 0)), (keys k)]) (w := (last k (rowOf k B 0))) (h.text t) rfl rfl rfl rfl rfl ((a_min (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 653) (ns := [(2 * B), 1]) (w := (2 * B + 1)) (h.text t) rfl rfl rfl rfl rfl (a_or1 (by omega)) ?_
  refine Go.alu (pc := 654) (ns := [(2 * B + 1), (rows k - 1)]) (w := (rowOf k B 1)) (h.text t) rfl rfl rfl rfl rfl ((a_min (by omega) (by omega)).trans (by unfold rowOf; omega)) ?_
  refine Go.alu (pc := 655) (ns := [(rowOf k B 1), 4]) (w := (4 * (rowOf k B 1))) (h.text t) rfl rfl rfl rfl rfl ((a_wide (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 656) (ns := [(k.arg 3), (4 * (rowOf k B 1))]) (w := ((k.arg 3) + 4 * (rowOf k B 1))) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.first_ (pc := 657) (B := B) (z := 1) h rfl rfl (dV rfl (by omega) rfl) (by omega) ?_
  refine Go.sel (b' := [(507, (first k (rowOf k B 1))), (505, (4 * (rowOf k B 1))), (502, (last k (rowOf k B 0))), (499, (first k (rowOf k B 0))), (14, (B + 148)), (4, (keys k)), (19, (ln t)), (478, (pairs k)), (480, (k.arg 3)), (481, (k.arg 4)), (482, (rows k - 1)), (483, (16 * (ln t))), (484, (i / 3 % 2)), (485, (i % 3)), (486, (j / 3 % 2)), (487, (j % 3))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 658) (ns := [(first k (rowOf k B 1)), (keys k)]) (w := (ind ((first k (rowOf k B 1)) % 2 ^ 32 < keys k % 2 ^ 32))) (h.text t) rfl rfl rfl rfl rfl (a_ltu ..) ?_
  refine Go.alu (pc := 659) (ns := [(first k (rowOf k B 0)), (first k (rowOf k B 1))]) (w := (min (first k (rowOf k B 0)) (first k (rowOf k B 1)))) (h.text t) rfl rfl rfl rfl rfl ((a_min (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 660) (ns := [(min (first k (rowOf k B 0)) (first k (rowOf k B 1))), (first k (rowOf k B 0)), (ind ((first k (rowOf k B 1)) % 2 ^ 32 < keys k % 2 ^ 32))]) (w := (min (first k (rowOf k B 0)) (first k (rowOf k B 1)))) (h.text t) rfl rfl rfl rfl rfl ((a_sel_ind ..).trans (by split <;> omega)) ?_
  refine Go.alu (pc := 661) (ns := [(k.arg 4), (4 * (rowOf k B 1))]) (w := ((k.arg 4) + 4 * (rowOf k B 1))) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.last_ (pc := 662) (B := B) (z := 1) h rfl rfl (dV rfl (by omega) rfl) (by omega) ?_
  refine Go.alu (pc := 663) (ns := [(last k (rowOf k B 1)), (keys k)]) (w := (ind ((last k (rowOf k B 1)) % 2 ^ 32 < keys k % 2 ^ 32))) (h.text t) rfl rfl rfl rfl rfl (a_ltu ..) ?_
  refine Go.alu (pc := 664) (ns := [(last k (rowOf k B 0)), (last k (rowOf k B 1))]) (w := (max (last k (rowOf k B 0)) (last k (rowOf k B 1)))) (h.text t) rfl rfl rfl rfl rfl (a_max (by omega) (by omega)) ?_
  refine Go.alu (pc := 665) (ns := [(max (last k (rowOf k B 0)) (last k (rowOf k B 1))), (keys k), (ind ((last k (rowOf k B 1)) % 2 ^ 32 < keys k % 2 ^ 32))]) (w := (hi k B)) (h.text t) rfl rfl rfl rfl rfl ((a_sel_ind ..).trans (by split <;> omega)) ?_
  refine Go.alu (pc := 666) (ns := [(min (first k (rowOf k B 0)) (first k (rowOf k B 1))), 4294967292]) (w := (lo k B)) (h.text t) rfl rfl rfl rfl rfl ((a_four (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 667) (ns := [(hi k B), (lo k B)]) (w := (hi k B - lo k B)) (h.text t) rfl rfl rfl rfl rfl (a_sub_nat (by omega) (by omega)) ?_
  refine Go.alu (pc := 668) (ns := [(hi k B - lo k B), 383]) (w := ((hi k B - lo k B) + 383)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 669) (ns := [(i % 3), 3]) (w := (8 * (i % 3))) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 670) (ns := [0 + 1024]) (w := (adr 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 671) (ns := [(adr 0), (8 * (i % 3))]) (w := (adr (8 * (i % 3)))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 672) (ns := [(adr (8 * (i % 3))), 203544]) (w := (adr (8 * (i % 3) + 203544))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 673) (ns := [10000000]) (w := 10000000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(523, 10000000), (522, (adr (8 * (i % 3) + 203544))), (521, (adr (8 * (i % 3)))), (518, ((hi k B - lo k B) + 383)), (14, (B + 148)), (4, (keys k)), (19, (ln t)), (478, (pairs k)), (480, (k.arg 3)), (481, (k.arg 4)), (482, (rows k - 1)), (483, (16 * (ln t))), (484, (i / 3 % 2)), (485, (i % 3)), (486, (j / 3 % 2)), (487, (j % 3))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.wait (pc := 674) (o := (8 * (i % 3) + 203544)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) rfl rfl (by unfold smBytes; omega) (by simp only [qF, sfqF, qE, kvF, sfkF, kvE, tF, tE] <;> omega) (odd_not (by omega)) ?_
  refine Go.alu (pc := 675) (ns := [(i % 3), 504, (adr (8 * (i % 3)))]) (w := (adr (512 * (i % 3)))) (h.text t) rfl rfl rfl rfl rfl (sMad (by omega) (by omega)) ?_
  refine Go.alu (pc := 676) (ns := [(ln t), 2]) (w := (4 * (ln t))) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 4) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 677) (ns := [(adr (512 * (i % 3))), (4 * (ln t))]) (w := (adr (512 * (i % 3) + 4 * (ln t)))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 678) (ns := [(adr (512 * (i % 3) + 4 * (ln t))), 196608]) (w := (adr (512 * (i % 3) + 4 * (ln t) + 196608))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 679) (ns := [(adr (512 * (i % 3) + 4 * (ln t) + 196608))]) (w := (adr (512 * (i % 3) + 4 * (ln t) + 196608))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.ld (pc := 680) (o := (512 * (i % 3) + 4 * (ln t) + 196608)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) (by unfold smBytes; omega) (by simp only [qAt, kvAt, sfqAt, sfkAt, wtAt] <;> omega) fun v530 => ?_
  refine Go.alu (pc := 681) (ns := [(adr (512 * (i % 3) + 4 * (ln t))), 196736]) (w := (adr (512 * (i % 3) + 4 * (ln t) + 196736))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 682) (ns := [(adr (512 * (i % 3) + 4 * (ln t) + 196736))]) (w := (adr (512 * (i % 3) + 4 * (ln t) + 196736))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.ld (pc := 683) (o := (512 * (i % 3) + 4 * (ln t) + 196736)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) (by unfold smBytes; omega) (by simp only [qAt, kvAt, sfqAt, sfkAt, wtAt] <;> omega) fun v533 => ?_
  refine Go.alu (pc := 684) (ns := [(adr (512 * (i % 3) + 4 * (ln t))), 196864]) (w := (adr (512 * (i % 3) + 4 * (ln t) + 196864))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 685) (ns := [(adr (512 * (i % 3) + 4 * (ln t) + 196864))]) (w := (adr (512 * (i % 3) + 4 * (ln t) + 196864))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.ld (pc := 686) (o := (512 * (i % 3) + 4 * (ln t) + 196864)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) (by unfold smBytes; omega) (by simp only [qAt, kvAt, sfqAt, sfkAt, wtAt] <;> omega) fun v536 => ?_
  refine Go.alu (pc := 687) (ns := [(adr (512 * (i % 3) + 4 * (ln t))), 196992]) (w := (adr (512 * (i % 3) + 4 * (ln t) + 196992))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 688) (ns := [(adr (512 * (i % 3) + 4 * (ln t) + 196992))]) (w := (adr (512 * (i % 3) + 4 * (ln t) + 196992))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.ld (pc := 689) (o := (512 * (i % 3) + 4 * (ln t) + 196992)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) (by unfold smBytes; omega) (by simp only [qAt, kvAt, sfqAt, sfkAt, wtAt] <;> omega) fun v539 => ?_
  refine Go.sel (b' := [(539, v539), (536, v536), (533, v533), (530, v530), (526, (4 * (ln t))), (525, (adr (512 * (i % 3)))), (521, (adr (8 * (i % 3)))), (518, ((hi k B - lo k B) + 383)), (14, (B + 148)), (4, (keys k)), (19, (ln t)), (478, (pairs k)), (480, (k.arg 3)), (481, (k.arg 4)), (482, (rows k - 1)), (483, (16 * (ln t))), (484, (i / 3 % 2)), (485, (i % 3)), (486, (j / 3 % 2)), (487, (j % 3))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.wbar (pc := 690) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 691) (ns := [(adr (512 * (i % 3))), (16 * (ln t))]) (w := (adr (512 * (i % 3) + 16 * (ln t)))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 692) (ns := [(adr (512 * (i % 3) + 16 * (ln t))), 196608]) (w := (adr (512 * (i % 3) + 16 * (ln t) + 196608))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 693) (ns := [(adr (512 * (i % 3) + 16 * (ln t) + 196608))]) (w := (adr (512 * (i % 3) + 16 * (ln t) + 196608))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.stv (pc := 694) (o := (512 * (i % 3) + 16 * (ln t) + 196608)) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) (by omega)) rfl (by unfold smBytes; omega) (by simp only [qAt, kvAt, sfqAt, sfkAt, wtAt] <;> omega) ?_
  refine Go.fence (pc := 695) h rfl rfl (by first | rfl | omega) ?_
  refine Go.wbar (pc := 696) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 697) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 698) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 699) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 700) (r := 546) (p := 547) (x := W) (v := 1) h rfl rfl (by first | rfl | omega) rfl hW he ?_
  refine Go.aluYes (pc := 701) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 702) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 703) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 704) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 705) (ns := [(adr (8 * (i % 3))), 203520]) (w := (adr (8 * (i % 3) + 203520))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.sel (b' := [(549, (adr (8 * (i % 3) + 203520))), (526, (4 * (ln t))), (518, ((hi k B - lo k B) + 383)), (14, (B + 148)), (4, (keys k)), (19, (ln t)), (478, (pairs k)), (480, (k.arg 3)), (481, (k.arg 4)), (482, (rows k - 1)), (483, (16 * (ln t))), (484, (i / 3 % 2)), (485, (i % 3)), (486, (j / 3 % 2)), (487, (j % 3))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.arrive (pc := 706) (o := (8 * (i % 3) + 203520)) (c0 := 1) (tx := 0) h rfl rfl (by first | rfl | omega) (.inl rfl) (dA rfl (by omega) (by decide) (by omega)) rfl rfl (by unfold smBytes; omega) (by decide) (by simp only [qF, sfqF, qE, kvF, sfkF, kvE, tF, tE] <;> omega) rfl rfl (by decide) fun v550 => ?_
  refine Go.sel (b' := [(526, (4 * (ln t))), (518, ((hi k B - lo k B) + 383)), (14, (B + 148)), (4, (keys k)), (19, (ln t)), (478, (pairs k)), (480, (k.arg 3)), (481, (k.arg 4)), (482, (rows k - 1)), (483, (16 * (ln t))), (484, (i / 3 % 2)), (485, (i % 3)), (486, (j / 3 % 2)), (487, (j % 3))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

set_option maxHeartbeats 1000000 in
theorem w14_head0 (h : Setup k d) {e : Prop} [Decidable e] (hE : ¬e) {W : Nat} (hW : W = Elected k t.1 (wp t)) (he : (if W = ln t then 1 else 0) = 0) {B i : Nat} (hB : B = t.1.val + 148 * i) (hb : B < pairs k) {j : Nat} (hm : m = 5 + 3 * i + 5 * pre k t.1 i)
    (cont : Gone k d t 707 (m + 3) [(526, (4 * (ln t))), (518, ((hi k B - lo k B) + 383)), (14, (B + 148)), (4, (keys k)), (19, (ln t)), (478, (pairs k)), (480, (k.arg 3)), (481, (k.arg 4)), (482, (rows k - 1)), (483, (16 * (ln t))), (484, (i / 3 % 2)), (485, (i % 3)), (486, (j / 3 % 2)), (487, (j % 3))] F) :
    Gone k d t 642 m [(4, (keys k)), (19, (ln t)), (478, (pairs k)), (480, (k.arg 3)), (481, (k.arg 4)), (482, (rows k - 1)), (483, (16 * (ln t))), (484, (i / 3 % 2)), (485, (i % 3)), (486, (j / 3 % 2)), (487, (j % 3)), (14, B)] (head14 k t.1 e i ++ F) := by
  obtain ⟨n, cont⟩ := cont
  have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hsm := small h; have hr0 := rowOf_lt h B 0; have hr1 := rowOf_lt h B 1; have hs0 := span_ok h B 0; have hs1 := span_ok h B 1; have hlo := lo_eq (k := k) B; have hhi := hi_eq (k := k) B; have hpp := pairs_eq (k := k); have hS := sp_small h t.1 i
  have hf : k.arg 3 + 4 * rows k ≤ 2 ^ 64 := addr_lt h .first; have hl : k.arg 4 + 4 * rows k ≤ 2 ^ 64 := addr_lt h .last
  have hsp := sp_eq (k := k) t.1 i; rw [← hB] at hsp
  simp only [head14, turn, only, hE, ↓reduceIte, List.cons_append, List.nil_append, List.append_assoc]
  refine ⟨n + 63, ?_⟩
  refine Go.alu (pc := 642) (ns := [B]) (w := B) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 643) (ns := [B, 148]) (w := (B + 148)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 644) (ns := [B, 1]) (w := (2 * B)) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 2) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 645) (ns := [(2 * B), (rows k - 1)]) (w := (rowOf k B 0)) (h.text t) rfl rfl rfl rfl rfl ((a_min (by omega) (by omega)).trans (by unfold rowOf; omega)) ?_
  refine Go.alu (pc := 646) (ns := [(rowOf k B 0), 4]) (w := (4 * (rowOf k B 0))) (h.text t) rfl rfl rfl rfl rfl ((a_wide (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 647) (ns := [(k.arg 3), (4 * (rowOf k B 0))]) (w := ((k.arg 3) + 4 * (rowOf k B 0))) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.first_ (pc := 648) (B := B) (z := 0) h rfl rfl (dV rfl (by omega) rfl) (by omega) ?_
  refine Go.alu (pc := 649) (ns := [(first k (rowOf k B 0)), (keys k)]) (w := (first k (rowOf k B 0))) (h.text t) rfl rfl rfl rfl rfl ((a_min (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 650) (ns := [(k.arg 4), (4 * (rowOf k B 0))]) (w := ((k.arg 4) + 4 * (rowOf k B 0))) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.last_ (pc := 651) (B := B) (z := 0) h rfl rfl (dV rfl (by omega) rfl) (by omega) ?_
  refine Go.alu (pc := 652) (ns := [(last k (rowOf k B 0)), (keys k)]) (w := (last k (rowOf k B 0))) (h.text t) rfl rfl rfl rfl rfl ((a_min (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 653) (ns := [(2 * B), 1]) (w := (2 * B + 1)) (h.text t) rfl rfl rfl rfl rfl (a_or1 (by omega)) ?_
  refine Go.alu (pc := 654) (ns := [(2 * B + 1), (rows k - 1)]) (w := (rowOf k B 1)) (h.text t) rfl rfl rfl rfl rfl ((a_min (by omega) (by omega)).trans (by unfold rowOf; omega)) ?_
  refine Go.alu (pc := 655) (ns := [(rowOf k B 1), 4]) (w := (4 * (rowOf k B 1))) (h.text t) rfl rfl rfl rfl rfl ((a_wide (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 656) (ns := [(k.arg 3), (4 * (rowOf k B 1))]) (w := ((k.arg 3) + 4 * (rowOf k B 1))) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.first_ (pc := 657) (B := B) (z := 1) h rfl rfl (dV rfl (by omega) rfl) (by omega) ?_
  refine Go.sel (b' := [(507, (first k (rowOf k B 1))), (505, (4 * (rowOf k B 1))), (502, (last k (rowOf k B 0))), (499, (first k (rowOf k B 0))), (14, (B + 148)), (4, (keys k)), (19, (ln t)), (478, (pairs k)), (480, (k.arg 3)), (481, (k.arg 4)), (482, (rows k - 1)), (483, (16 * (ln t))), (484, (i / 3 % 2)), (485, (i % 3)), (486, (j / 3 % 2)), (487, (j % 3))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 658) (ns := [(first k (rowOf k B 1)), (keys k)]) (w := (ind ((first k (rowOf k B 1)) % 2 ^ 32 < keys k % 2 ^ 32))) (h.text t) rfl rfl rfl rfl rfl (a_ltu ..) ?_
  refine Go.alu (pc := 659) (ns := [(first k (rowOf k B 0)), (first k (rowOf k B 1))]) (w := (min (first k (rowOf k B 0)) (first k (rowOf k B 1)))) (h.text t) rfl rfl rfl rfl rfl ((a_min (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 660) (ns := [(min (first k (rowOf k B 0)) (first k (rowOf k B 1))), (first k (rowOf k B 0)), (ind ((first k (rowOf k B 1)) % 2 ^ 32 < keys k % 2 ^ 32))]) (w := (min (first k (rowOf k B 0)) (first k (rowOf k B 1)))) (h.text t) rfl rfl rfl rfl rfl ((a_sel_ind ..).trans (by split <;> omega)) ?_
  refine Go.alu (pc := 661) (ns := [(k.arg 4), (4 * (rowOf k B 1))]) (w := ((k.arg 4) + 4 * (rowOf k B 1))) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.last_ (pc := 662) (B := B) (z := 1) h rfl rfl (dV rfl (by omega) rfl) (by omega) ?_
  refine Go.alu (pc := 663) (ns := [(last k (rowOf k B 1)), (keys k)]) (w := (ind ((last k (rowOf k B 1)) % 2 ^ 32 < keys k % 2 ^ 32))) (h.text t) rfl rfl rfl rfl rfl (a_ltu ..) ?_
  refine Go.alu (pc := 664) (ns := [(last k (rowOf k B 0)), (last k (rowOf k B 1))]) (w := (max (last k (rowOf k B 0)) (last k (rowOf k B 1)))) (h.text t) rfl rfl rfl rfl rfl (a_max (by omega) (by omega)) ?_
  refine Go.alu (pc := 665) (ns := [(max (last k (rowOf k B 0)) (last k (rowOf k B 1))), (keys k), (ind ((last k (rowOf k B 1)) % 2 ^ 32 < keys k % 2 ^ 32))]) (w := (hi k B)) (h.text t) rfl rfl rfl rfl rfl ((a_sel_ind ..).trans (by split <;> omega)) ?_
  refine Go.alu (pc := 666) (ns := [(min (first k (rowOf k B 0)) (first k (rowOf k B 1))), 4294967292]) (w := (lo k B)) (h.text t) rfl rfl rfl rfl rfl ((a_four (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 667) (ns := [(hi k B), (lo k B)]) (w := (hi k B - lo k B)) (h.text t) rfl rfl rfl rfl rfl (a_sub_nat (by omega) (by omega)) ?_
  refine Go.alu (pc := 668) (ns := [(hi k B - lo k B), 383]) (w := ((hi k B - lo k B) + 383)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 669) (ns := [(i % 3), 3]) (w := (8 * (i % 3))) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 670) (ns := [0 + 1024]) (w := (adr 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 671) (ns := [(adr 0), (8 * (i % 3))]) (w := (adr (8 * (i % 3)))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 672) (ns := [(adr (8 * (i % 3))), 203544]) (w := (adr (8 * (i % 3) + 203544))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 673) (ns := [10000000]) (w := 10000000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(523, 10000000), (522, (adr (8 * (i % 3) + 203544))), (521, (adr (8 * (i % 3)))), (518, ((hi k B - lo k B) + 383)), (14, (B + 148)), (4, (keys k)), (19, (ln t)), (478, (pairs k)), (480, (k.arg 3)), (481, (k.arg 4)), (482, (rows k - 1)), (483, (16 * (ln t))), (484, (i / 3 % 2)), (485, (i % 3)), (486, (j / 3 % 2)), (487, (j % 3))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.wait (pc := 674) (o := (8 * (i % 3) + 203544)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) rfl rfl (by unfold smBytes; omega) (by simp only [qF, sfqF, qE, kvF, sfkF, kvE, tF, tE] <;> omega) (odd_not (by omega)) ?_
  refine Go.alu (pc := 675) (ns := [(i % 3), 504, (adr (8 * (i % 3)))]) (w := (adr (512 * (i % 3)))) (h.text t) rfl rfl rfl rfl rfl (sMad (by omega) (by omega)) ?_
  refine Go.alu (pc := 676) (ns := [(ln t), 2]) (w := (4 * (ln t))) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 4) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 677) (ns := [(adr (512 * (i % 3))), (4 * (ln t))]) (w := (adr (512 * (i % 3) + 4 * (ln t)))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 678) (ns := [(adr (512 * (i % 3) + 4 * (ln t))), 196608]) (w := (adr (512 * (i % 3) + 4 * (ln t) + 196608))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 679) (ns := [(adr (512 * (i % 3) + 4 * (ln t) + 196608))]) (w := (adr (512 * (i % 3) + 4 * (ln t) + 196608))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.ld (pc := 680) (o := (512 * (i % 3) + 4 * (ln t) + 196608)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) (by unfold smBytes; omega) (by simp only [qAt, kvAt, sfqAt, sfkAt, wtAt] <;> omega) fun v530 => ?_
  refine Go.alu (pc := 681) (ns := [(adr (512 * (i % 3) + 4 * (ln t))), 196736]) (w := (adr (512 * (i % 3) + 4 * (ln t) + 196736))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 682) (ns := [(adr (512 * (i % 3) + 4 * (ln t) + 196736))]) (w := (adr (512 * (i % 3) + 4 * (ln t) + 196736))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.ld (pc := 683) (o := (512 * (i % 3) + 4 * (ln t) + 196736)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) (by unfold smBytes; omega) (by simp only [qAt, kvAt, sfqAt, sfkAt, wtAt] <;> omega) fun v533 => ?_
  refine Go.alu (pc := 684) (ns := [(adr (512 * (i % 3) + 4 * (ln t))), 196864]) (w := (adr (512 * (i % 3) + 4 * (ln t) + 196864))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 685) (ns := [(adr (512 * (i % 3) + 4 * (ln t) + 196864))]) (w := (adr (512 * (i % 3) + 4 * (ln t) + 196864))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.ld (pc := 686) (o := (512 * (i % 3) + 4 * (ln t) + 196864)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) (by unfold smBytes; omega) (by simp only [qAt, kvAt, sfqAt, sfkAt, wtAt] <;> omega) fun v536 => ?_
  refine Go.alu (pc := 687) (ns := [(adr (512 * (i % 3) + 4 * (ln t))), 196992]) (w := (adr (512 * (i % 3) + 4 * (ln t) + 196992))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 688) (ns := [(adr (512 * (i % 3) + 4 * (ln t) + 196992))]) (w := (adr (512 * (i % 3) + 4 * (ln t) + 196992))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.ld (pc := 689) (o := (512 * (i % 3) + 4 * (ln t) + 196992)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) (by unfold smBytes; omega) (by simp only [qAt, kvAt, sfqAt, sfkAt, wtAt] <;> omega) fun v539 => ?_
  refine Go.sel (b' := [(539, v539), (536, v536), (533, v533), (530, v530), (526, (4 * (ln t))), (525, (adr (512 * (i % 3)))), (521, (adr (8 * (i % 3)))), (518, ((hi k B - lo k B) + 383)), (14, (B + 148)), (4, (keys k)), (19, (ln t)), (478, (pairs k)), (480, (k.arg 3)), (481, (k.arg 4)), (482, (rows k - 1)), (483, (16 * (ln t))), (484, (i / 3 % 2)), (485, (i % 3)), (486, (j / 3 % 2)), (487, (j % 3))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.wbar (pc := 690) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 691) (ns := [(adr (512 * (i % 3))), (16 * (ln t))]) (w := (adr (512 * (i % 3) + 16 * (ln t)))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 692) (ns := [(adr (512 * (i % 3) + 16 * (ln t))), 196608]) (w := (adr (512 * (i % 3) + 16 * (ln t) + 196608))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 693) (ns := [(adr (512 * (i % 3) + 16 * (ln t) + 196608))]) (w := (adr (512 * (i % 3) + 16 * (ln t) + 196608))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.stv (pc := 694) (o := (512 * (i % 3) + 16 * (ln t) + 196608)) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) (by omega)) rfl (by unfold smBytes; omega) (by simp only [qAt, kvAt, sfqAt, sfkAt, wtAt] <;> omega) ?_
  refine Go.fence (pc := 695) h rfl rfl (by first | rfl | omega) ?_
  refine Go.wbar (pc := 696) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 697) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 698) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 699) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 700) (r := 546) (p := 547) (x := W) (v := 0) h rfl rfl (by first | rfl | omega) rfl hW he ?_
  refine Go.aluNo (pc := 701) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 702) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 703) (ns := [0, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 704) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(526, (4 * (ln t))), (518, ((hi k B - lo k B) + 383)), (14, (B + 148)), (4, (keys k)), (19, (ln t)), (478, (pairs k)), (480, (k.arg 3)), (481, (k.arg 4)), (482, (rows k - 1)), (483, (16 * (ln t))), (484, (i / 3 % 2)), (485, (i % 3)), (486, (j / 3 % 2)), (487, (j % 3))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

set_option maxHeartbeats 1000000 in
theorem w14_has0 (h : Setup k d) {B i : Nat} (hB : B = t.1.val + 148 * i) (hb : B < pairs k) {j : Nat} (hs : sp k t.1 i = 0)
    (cont : Gone k d t 634 m [(4, (keys k)), (19, (ln t)), (478, (pairs k)), (480, (k.arg 3)), (481, (k.arg 4)), (482, (rows k - 1)), (483, (16 * (ln t))), (484, (i / 3 % 2)), (485, (i % 3)), (486, (j / 3 % 2)), (487, (j % 3)), (14, (B + 148))] F) :
    Gone k d t 707 m [(4, (keys k)), (19, (ln t)), (478, (pairs k)), (480, (k.arg 3)), (481, (k.arg 4)), (482, (rows k - 1)), (483, (16 * (ln t))), (484, (i / 3 % 2)), (485, (i % 3)), (486, (j / 3 % 2)), (487, (j % 3)), (14, (B + 148)), (518, (hi k B - lo k B + 383)), (526, (4 * (ln t)))] (F) := by
  obtain ⟨n, cont⟩ := cont
  have hsm := small h; have hr0 := rowOf_lt h B 0; have hr1 := rowOf_lt h B 1; have hs0 := span_ok h B 0; have hs1 := span_ok h B 1; have hlo := lo_eq (k := k) B; have hhi := hi_eq (k := k) B; have hpp := pairs_eq (k := k); have hS := sp_small h t.1 i
  have hsp := sp_eq (k := k) t.1 i; rw [← hB] at hsp
  refine ⟨n + 2, ?_⟩
  refine Go.alu (pc := 707) (ns := [(hi k B - lo k B + 383), 384]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_ltu ..).trans (ind_one (by omega))) ?_
  refine Go.taken (pc := 708) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(4, (keys k)), (19, (ln t)), (478, (pairs k)), (480, (k.arg 3)), (481, (k.arg 4)), (482, (rows k - 1)), (483, (16 * (ln t))), (484, (i / 3 % 2)), (485, (i % 3)), (486, (j / 3 % 2)), (487, (j % 3)), (14, (B + 148))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

set_option maxHeartbeats 1000000 in
theorem w14_has1 (h : Setup k d) {B i : Nat} (hB : B = t.1.val + 148 * i) (hb : B < pairs k) {j : Nat} (hs : 0 < sp k t.1 i)
    (cont : Gone k d t 714 m [(556, (j % 3)), (555, (j / 3 % 2)), (554, 0), (553, (sp k t.1 i)), (4, (keys k)), (19, (ln t)), (478, (pairs k)), (480, (k.arg 3)), (481, (k.arg 4)), (482, (rows k - 1)), (483, (16 * (ln t))), (484, (i / 3 % 2)), (485, (i % 3)), (14, (B + 148)), (526, (4 * (ln t)))] F) :
    Gone k d t 707 m [(4, (keys k)), (19, (ln t)), (478, (pairs k)), (480, (k.arg 3)), (481, (k.arg 4)), (482, (rows k - 1)), (483, (16 * (ln t))), (484, (i / 3 % 2)), (485, (i % 3)), (486, (j / 3 % 2)), (487, (j % 3)), (14, (B + 148)), (518, (hi k B - lo k B + 383)), (526, (4 * (ln t)))] (F) := by
  obtain ⟨n, cont⟩ := cont
  have hsm := small h; have hr0 := rowOf_lt h B 0; have hr1 := rowOf_lt h B 1; have hs0 := span_ok h B 0; have hs1 := span_ok h B 1; have hlo := lo_eq (k := k) B; have hhi := hi_eq (k := k) B; have hpp := pairs_eq (k := k); have hS := sp_small h t.1 i
  have hsp := sp_eq (k := k) t.1 i; rw [← hB] at hsp
  refine ⟨n + 7, ?_⟩
  refine Go.alu (pc := 707) (ns := [(hi k B - lo k B + 383), 384]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_ltu ..).trans (ind_zero (by omega))) ?_
  refine Go.past (pc := 708) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 709) (ns := [(hi k B - lo k B + 383), 2863311531]) (w := (((hi k B - lo k B + 383) * 2863311531 / 4294967296))) (h.text t) rfl rfl rfl rfl rfl (a_hi (by omega)) ?_
  refine Go.alu (pc := 710) (ns := [(((hi k B - lo k B + 383) * 2863311531 / 4294967296)), 8]) (w := (sp k t.1 i)) (h.text t) rfl rfl rfl rfl rfl ((a_384s (by omega)).trans hsp.symm) ?_
  refine Go.alu (pc := 711) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 712) (ns := [(j / 3 % 2)]) (w := (j / 3 % 2)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 713) (ns := [(j % 3)]) (w := (j % 3)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(556, (j % 3)), (555, (j / 3 % 2)), (554, 0), (553, (sp k t.1 i)), (4, (keys k)), (19, (ln t)), (478, (pairs k)), (480, (k.arg 3)), (481, (k.arg 4)), (482, (rows k - 1)), (483, (16 * (ln t))), (484, (i / 3 % 2)), (485, (i % 3)), (14, (B + 148)), (526, (4 * (ln t)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

set_option maxHeartbeats 1000000 in
theorem w14_split1 (h : Setup k d) {e : Prop} [Decidable e] (hE : e) {W : Nat} (hW : W = Elected k t.1 (wp t)) (he : (if W = ln t then 1 else 0) = 1) {B i : Nat} (hB : B = t.1.val + 148 * i) (hb : B < pairs k) {j q : Nat} (hq : q < sp k t.1 i) (hm : m = 5 + 3 * (i + 1) + 5 * j)
    (cont : Gone k d t 789 (m + 5) [(486, ((j + 1) / 3 % 2)), (487, ((j + 1) % 3)), (4, (keys k)), (19, (ln t)), (478, (pairs k)), (480, (k.arg 3)), (481, (k.arg 4)), (482, (rows k - 1)), (483, (16 * (ln t))), (484, (i / 3 % 2)), (485, (i % 3)), (14, (B + 148)), (526, (4 * (ln t))), (553, (sp k t.1 i)), (554, q)] F) :
    Gone k d t 714 m [(4, (keys k)), (19, (ln t)), (478, (pairs k)), (480, (k.arg 3)), (481, (k.arg 4)), (482, (rows k - 1)), (483, (16 * (ln t))), (484, (i / 3 % 2)), (485, (i % 3)), (14, (B + 148)), (526, (4 * (ln t))), (553, (sp k t.1 i)), (554, q), (555, (j / 3 % 2)), (556, (j % 3))] (split14 e i j ++ F) := by
  obtain ⟨n, cont⟩ := cont
  have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  simp only [split14, turn, only, hE, ↓reduceIte, List.cons_append, List.nil_append, List.append_assoc]
  refine ⟨n + 75, ?_⟩
  refine Go.alu (pc := 714) (ns := [(j % 3), 1]) (w := ((j % 3) + 1)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 715) (ns := [((j % 3) + 1), 2]) (w := (ind (j % 3 = 2))) (h.text t) rfl rfl rfl rfl rfl st_gt ?_
  refine Go.alu (pc := 716) (ns := [(j % 3), 4294967294]) (w := ((j % 3 + 4294967294) % 4294967296)) (h.text t) rfl rfl rfl rfl rfl (a_add ..) ?_
  refine Go.alu (pc := 717) (ns := [((j % 3 + 4294967294) % 4294967296), ((j % 3) + 1), (ind (j % 3 = 2))]) (w := ((j + 1) % 3)) (h.text t) rfl rfl rfl rfl rfl st_sel ?_
  refine Go.alu (pc := 718) (ns := [1, 0, (ind (j % 3 = 2))]) (w := (ind (j % 3 = 2))) (h.text t) rfl rfl rfl rfl rfl pa_sel ?_
  refine Go.alu (pc := 719) (ns := [(j / 3 % 2), (ind (j % 3 = 2))]) (w := ((j + 1) / 3 % 2)) (h.text t) rfl rfl rfl rfl rfl pa_xor ?_
  refine Go.alu (pc := 720) (ns := [(j % 3), 3]) (w := (8 * (j % 3))) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 721) (ns := [0 + 1024]) (w := (adr 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 722) (ns := [(adr 0), (8 * (j % 3))]) (w := (adr (8 * (j % 3)))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 723) (ns := [(adr (8 * (j % 3))), 203616]) (w := (adr (8 * (j % 3) + 203616))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 724) (ns := [10000000]) (w := 10000000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 725) (o := (8 * (j % 3) + 203616)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) rfl rfl (by unfold smBytes; omega) (by simp only [qF, sfqF, qE, kvF, sfkF, kvE, tF, tE] <;> omega) (odd_not (by omega)) ?_
  refine Go.alu (pc := 726) (ns := [(j % 3), 1528, (adr (8 * (j % 3)))]) (w := (adr (1536 * (j % 3)))) (h.text t) rfl rfl rfl rfl rfl (sMad (by omega) (by omega)) ?_
  refine Go.alu (pc := 727) (ns := [(adr (1536 * (j % 3))), (16 * (ln t))]) (w := (adr (1536 * (j % 3) + 16 * (ln t)))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 728) (ns := [(adr (1536 * (j % 3) + 16 * (ln t))), 198144]) (w := (adr (1536 * (j % 3) + 16 * (ln t) + 198144))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 729) (ns := [(adr (1536 * (j % 3))), (4 * (ln t))]) (w := (adr (1536 * (j % 3) + 4 * (ln t)))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.sel (b' := [(570, (adr (1536 * (j % 3) + 4 * (ln t)))), (569, (adr (1536 * (j % 3) + 16 * (ln t) + 198144))), (568, (adr (1536 * (j % 3) + 16 * (ln t)))), (563, (adr (8 * (j % 3)))), (486, ((j + 1) / 3 % 2)), (487, ((j + 1) % 3)), (4, (keys k)), (19, (ln t)), (478, (pairs k)), (480, (k.arg 3)), (481, (k.arg 4)), (482, (rows k - 1)), (483, (16 * (ln t))), (484, (i / 3 % 2)), (485, (i % 3)), (14, (B + 148)), (526, (4 * (ln t))), (553, (sp k t.1 i)), (554, q)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 730) (ns := [(adr (1536 * (j % 3) + 4 * (ln t))), 198144]) (w := (adr (1536 * (j % 3) + 4 * (ln t) + 198144))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 731) (ns := [(adr (1536 * (j % 3) + 4 * (ln t) + 198144))]) (w := (adr (1536 * (j % 3) + 4 * (ln t) + 198144))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.ld (pc := 732) (o := (1536 * (j % 3) + 4 * (ln t) + 198144)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) (by unfold smBytes; omega) (by simp only [qAt, kvAt, sfqAt, sfkAt, wtAt] <;> omega) fun v573 => ?_
  refine Go.alu (pc := 733) (ns := [(adr (1536 * (j % 3) + 4 * (ln t))), 198272]) (w := (adr (1536 * (j % 3) + 4 * (ln t) + 198272))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 734) (ns := [(adr (1536 * (j % 3) + 4 * (ln t) + 198272))]) (w := (adr (1536 * (j % 3) + 4 * (ln t) + 198272))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.ld (pc := 735) (o := (1536 * (j % 3) + 4 * (ln t) + 198272)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) (by unfold smBytes; omega) (by simp only [qAt, kvAt, sfqAt, sfkAt, wtAt] <;> omega) fun v576 => ?_
  refine Go.alu (pc := 736) (ns := [(adr (1536 * (j % 3) + 4 * (ln t))), 198400]) (w := (adr (1536 * (j % 3) + 4 * (ln t) + 198400))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 737) (ns := [(adr (1536 * (j % 3) + 4 * (ln t) + 198400))]) (w := (adr (1536 * (j % 3) + 4 * (ln t) + 198400))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.ld (pc := 738) (o := (1536 * (j % 3) + 4 * (ln t) + 198400)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) (by unfold smBytes; omega) (by simp only [qAt, kvAt, sfqAt, sfkAt, wtAt] <;> omega) fun v579 => ?_
  refine Go.alu (pc := 739) (ns := [(adr (1536 * (j % 3) + 4 * (ln t))), 198528]) (w := (adr (1536 * (j % 3) + 4 * (ln t) + 198528))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 740) (ns := [(adr (1536 * (j % 3) + 4 * (ln t) + 198528))]) (w := (adr (1536 * (j % 3) + 4 * (ln t) + 198528))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.ld (pc := 741) (o := (1536 * (j % 3) + 4 * (ln t) + 198528)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) (by unfold smBytes; omega) (by simp only [qAt, kvAt, sfqAt, sfkAt, wtAt] <;> omega) fun v582 => ?_
  refine Go.wbar (pc := 742) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 743) (ns := [(adr (1536 * (j % 3) + 16 * (ln t) + 198144))]) (w := (adr (1536 * (j % 3) + 16 * (ln t) + 198144))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.stv (pc := 744) (o := (1536 * (j % 3) + 16 * (ln t) + 198144)) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) (by omega)) rfl (by unfold smBytes; omega) (by simp only [qAt, kvAt, sfqAt, sfkAt, wtAt] <;> omega) ?_
  refine Go.alu (pc := 745) (ns := [(adr (1536 * (j % 3) + 4 * (ln t))), 198656]) (w := (adr (1536 * (j % 3) + 4 * (ln t) + 198656))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.sel (b' := [(584, (adr (1536 * (j % 3) + 4 * (ln t) + 198656))), (570, (adr (1536 * (j % 3) + 4 * (ln t)))), (568, (adr (1536 * (j % 3) + 16 * (ln t)))), (563, (adr (8 * (j % 3)))), (486, ((j + 1) / 3 % 2)), (487, ((j + 1) % 3)), (4, (keys k)), (19, (ln t)), (478, (pairs k)), (480, (k.arg 3)), (481, (k.arg 4)), (482, (rows k - 1)), (483, (16 * (ln t))), (484, (i / 3 % 2)), (485, (i % 3)), (14, (B + 148)), (526, (4 * (ln t))), (553, (sp k t.1 i)), (554, q)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 746) (ns := [(adr (1536 * (j % 3) + 4 * (ln t) + 198656))]) (w := (adr (1536 * (j % 3) + 4 * (ln t) + 198656))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.ld (pc := 747) (o := (1536 * (j % 3) + 4 * (ln t) + 198656)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) (by unfold smBytes; omega) (by simp only [qAt, kvAt, sfqAt, sfkAt, wtAt] <;> omega) fun v586 => ?_
  refine Go.alu (pc := 748) (ns := [(adr (1536 * (j % 3) + 4 * (ln t))), 198784]) (w := (adr (1536 * (j % 3) + 4 * (ln t) + 198784))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 749) (ns := [(adr (1536 * (j % 3) + 4 * (ln t) + 198784))]) (w := (adr (1536 * (j % 3) + 4 * (ln t) + 198784))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.ld (pc := 750) (o := (1536 * (j % 3) + 4 * (ln t) + 198784)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) (by unfold smBytes; omega) (by simp only [qAt, kvAt, sfqAt, sfkAt, wtAt] <;> omega) fun v589 => ?_
  refine Go.alu (pc := 751) (ns := [(adr (1536 * (j % 3) + 4 * (ln t))), 198912]) (w := (adr (1536 * (j % 3) + 4 * (ln t) + 198912))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 752) (ns := [(adr (1536 * (j % 3) + 4 * (ln t) + 198912))]) (w := (adr (1536 * (j % 3) + 4 * (ln t) + 198912))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.ld (pc := 753) (o := (1536 * (j % 3) + 4 * (ln t) + 198912)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) (by unfold smBytes; omega) (by simp only [qAt, kvAt, sfqAt, sfkAt, wtAt] <;> omega) fun v592 => ?_
  refine Go.alu (pc := 754) (ns := [(adr (1536 * (j % 3) + 4 * (ln t))), 199040]) (w := (adr (1536 * (j % 3) + 4 * (ln t) + 199040))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 755) (ns := [(adr (1536 * (j % 3) + 4 * (ln t) + 199040))]) (w := (adr (1536 * (j % 3) + 4 * (ln t) + 199040))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.ld (pc := 756) (o := (1536 * (j % 3) + 4 * (ln t) + 199040)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) (by unfold smBytes; omega) (by simp only [qAt, kvAt, sfqAt, sfkAt, wtAt] <;> omega) fun v595 => ?_
  refine Go.wbar (pc := 757) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 758) (ns := [(adr (1536 * (j % 3) + 16 * (ln t))), 198656]) (w := (adr (1536 * (j % 3) + 16 * (ln t) + 198656))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 759) (ns := [(adr (1536 * (j % 3) + 16 * (ln t) + 198656))]) (w := (adr (1536 * (j % 3) + 16 * (ln t) + 198656))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.stv (pc := 760) (o := (1536 * (j % 3) + 16 * (ln t) + 198656)) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) (by omega)) rfl (by unfold smBytes; omega) (by simp only [qAt, kvAt, sfqAt, sfkAt, wtAt] <;> omega) ?_
  refine Go.alu (pc := 761) (ns := [(adr (1536 * (j % 3) + 4 * (ln t))), 199168]) (w := (adr (1536 * (j % 3) + 4 * (ln t) + 199168))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.sel (b' := [(598, (adr (1536 * (j % 3) + 4 * (ln t) + 199168))), (570, (adr (1536 * (j % 3) + 4 * (ln t)))), (568, (adr (1536 * (j % 3) + 16 * (ln t)))), (563, (adr (8 * (j % 3)))), (486, ((j + 1) / 3 % 2)), (487, ((j + 1) % 3)), (4, (keys k)), (19, (ln t)), (478, (pairs k)), (480, (k.arg 3)), (481, (k.arg 4)), (482, (rows k - 1)), (483, (16 * (ln t))), (484, (i / 3 % 2)), (485, (i % 3)), (14, (B + 148)), (526, (4 * (ln t))), (553, (sp k t.1 i)), (554, q)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 762) (ns := [(adr (1536 * (j % 3) + 4 * (ln t) + 199168))]) (w := (adr (1536 * (j % 3) + 4 * (ln t) + 199168))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.ld (pc := 763) (o := (1536 * (j % 3) + 4 * (ln t) + 199168)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) (by unfold smBytes; omega) (by simp only [qAt, kvAt, sfqAt, sfkAt, wtAt] <;> omega) fun v600 => ?_
  refine Go.alu (pc := 764) (ns := [(adr (1536 * (j % 3) + 4 * (ln t))), 199296]) (w := (adr (1536 * (j % 3) + 4 * (ln t) + 199296))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 765) (ns := [(adr (1536 * (j % 3) + 4 * (ln t) + 199296))]) (w := (adr (1536 * (j % 3) + 4 * (ln t) + 199296))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.ld (pc := 766) (o := (1536 * (j % 3) + 4 * (ln t) + 199296)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) (by unfold smBytes; omega) (by simp only [qAt, kvAt, sfqAt, sfkAt, wtAt] <;> omega) fun v603 => ?_
  refine Go.alu (pc := 767) (ns := [(adr (1536 * (j % 3) + 4 * (ln t))), 199424]) (w := (adr (1536 * (j % 3) + 4 * (ln t) + 199424))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 768) (ns := [(adr (1536 * (j % 3) + 4 * (ln t) + 199424))]) (w := (adr (1536 * (j % 3) + 4 * (ln t) + 199424))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.ld (pc := 769) (o := (1536 * (j % 3) + 4 * (ln t) + 199424)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) (by unfold smBytes; omega) (by simp only [qAt, kvAt, sfqAt, sfkAt, wtAt] <;> omega) fun v606 => ?_
  refine Go.alu (pc := 770) (ns := [(adr (1536 * (j % 3) + 4 * (ln t))), 199552]) (w := (adr (1536 * (j % 3) + 4 * (ln t) + 199552))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 771) (ns := [(adr (1536 * (j % 3) + 4 * (ln t) + 199552))]) (w := (adr (1536 * (j % 3) + 4 * (ln t) + 199552))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.ld (pc := 772) (o := (1536 * (j % 3) + 4 * (ln t) + 199552)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) (by unfold smBytes; omega) (by simp only [qAt, kvAt, sfqAt, sfkAt, wtAt] <;> omega) fun v609 => ?_
  refine Go.wbar (pc := 773) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 774) (ns := [(adr (1536 * (j % 3) + 16 * (ln t))), 199168]) (w := (adr (1536 * (j % 3) + 16 * (ln t) + 199168))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 775) (ns := [(adr (1536 * (j % 3) + 16 * (ln t) + 199168))]) (w := (adr (1536 * (j % 3) + 16 * (ln t) + 199168))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.stv (pc := 776) (o := (1536 * (j % 3) + 16 * (ln t) + 199168)) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) (by omega)) rfl (by unfold smBytes; omega) (by simp only [qAt, kvAt, sfqAt, sfkAt, wtAt] <;> omega) ?_
  refine Go.fence (pc := 777) h rfl rfl (by first | rfl | omega) ?_
  refine Go.sel (b' := [(563, (adr (8 * (j % 3)))), (486, ((j + 1) / 3 % 2)), (487, ((j + 1) % 3)), (4, (keys k)), (19, (ln t)), (478, (pairs k)), (480, (k.arg 3)), (481, (k.arg 4)), (482, (rows k - 1)), (483, (16 * (ln t))), (484, (i / 3 % 2)), (485, (i % 3)), (14, (B + 148)), (526, (4 * (ln t))), (553, (sp k t.1 i)), (554, q)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.wbar (pc := 778) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 779) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 780) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 781) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 782) (r := 615) (p := 616) (x := W) (v := 1) h rfl rfl (by first | rfl | omega) rfl hW he ?_
  refine Go.aluYes (pc := 783) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 784) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 785) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 786) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 787) (ns := [(adr (8 * (j % 3))), 203592]) (w := (adr (8 * (j % 3) + 203592))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.arrive (pc := 788) (o := (8 * (j % 3) + 203592)) (c0 := 1) (tx := 0) h rfl rfl (by first | rfl | omega) (.inl rfl) (dA rfl (by omega) (by decide) (by omega)) rfl rfl (by unfold smBytes; omega) (by decide) (by simp only [qF, sfqF, qE, kvF, sfkF, kvE, tF, tE] <;> omega) rfl rfl (by decide) fun v619 => ?_
  refine Go.sel (b' := [(486, ((j + 1) / 3 % 2)), (487, ((j + 1) % 3)), (4, (keys k)), (19, (ln t)), (478, (pairs k)), (480, (k.arg 3)), (481, (k.arg 4)), (482, (rows k - 1)), (483, (16 * (ln t))), (484, (i / 3 % 2)), (485, (i % 3)), (14, (B + 148)), (526, (4 * (ln t))), (553, (sp k t.1 i)), (554, q)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

set_option maxHeartbeats 1000000 in
theorem w14_split0 (h : Setup k d) {e : Prop} [Decidable e] (hE : ¬e) {W : Nat} (hW : W = Elected k t.1 (wp t)) (he : (if W = ln t then 1 else 0) = 0) {B i : Nat} (hB : B = t.1.val + 148 * i) (hb : B < pairs k) {j q : Nat} (hq : q < sp k t.1 i) (hm : m = 5 + 3 * (i + 1) + 5 * j)
    (cont : Gone k d t 789 (m + 5) [(486, ((j + 1) / 3 % 2)), (487, ((j + 1) % 3)), (4, (keys k)), (19, (ln t)), (478, (pairs k)), (480, (k.arg 3)), (481, (k.arg 4)), (482, (rows k - 1)), (483, (16 * (ln t))), (484, (i / 3 % 2)), (485, (i % 3)), (14, (B + 148)), (526, (4 * (ln t))), (553, (sp k t.1 i)), (554, q)] F) :
    Gone k d t 714 m [(4, (keys k)), (19, (ln t)), (478, (pairs k)), (480, (k.arg 3)), (481, (k.arg 4)), (482, (rows k - 1)), (483, (16 * (ln t))), (484, (i / 3 % 2)), (485, (i % 3)), (14, (B + 148)), (526, (4 * (ln t))), (553, (sp k t.1 i)), (554, q), (555, (j / 3 % 2)), (556, (j % 3))] (split14 e i j ++ F) := by
  obtain ⟨n, cont⟩ := cont
  have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  simp only [split14, turn, only, hE, ↓reduceIte, List.cons_append, List.nil_append, List.append_assoc]
  refine ⟨n + 73, ?_⟩
  refine Go.alu (pc := 714) (ns := [(j % 3), 1]) (w := ((j % 3) + 1)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 715) (ns := [((j % 3) + 1), 2]) (w := (ind (j % 3 = 2))) (h.text t) rfl rfl rfl rfl rfl st_gt ?_
  refine Go.alu (pc := 716) (ns := [(j % 3), 4294967294]) (w := ((j % 3 + 4294967294) % 4294967296)) (h.text t) rfl rfl rfl rfl rfl (a_add ..) ?_
  refine Go.alu (pc := 717) (ns := [((j % 3 + 4294967294) % 4294967296), ((j % 3) + 1), (ind (j % 3 = 2))]) (w := ((j + 1) % 3)) (h.text t) rfl rfl rfl rfl rfl st_sel ?_
  refine Go.alu (pc := 718) (ns := [1, 0, (ind (j % 3 = 2))]) (w := (ind (j % 3 = 2))) (h.text t) rfl rfl rfl rfl rfl pa_sel ?_
  refine Go.alu (pc := 719) (ns := [(j / 3 % 2), (ind (j % 3 = 2))]) (w := ((j + 1) / 3 % 2)) (h.text t) rfl rfl rfl rfl rfl pa_xor ?_
  refine Go.alu (pc := 720) (ns := [(j % 3), 3]) (w := (8 * (j % 3))) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 721) (ns := [0 + 1024]) (w := (adr 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 722) (ns := [(adr 0), (8 * (j % 3))]) (w := (adr (8 * (j % 3)))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 723) (ns := [(adr (8 * (j % 3))), 203616]) (w := (adr (8 * (j % 3) + 203616))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 724) (ns := [10000000]) (w := 10000000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 725) (o := (8 * (j % 3) + 203616)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) rfl rfl (by unfold smBytes; omega) (by simp only [qF, sfqF, qE, kvF, sfkF, kvE, tF, tE] <;> omega) (odd_not (by omega)) ?_
  refine Go.alu (pc := 726) (ns := [(j % 3), 1528, (adr (8 * (j % 3)))]) (w := (adr (1536 * (j % 3)))) (h.text t) rfl rfl rfl rfl rfl (sMad (by omega) (by omega)) ?_
  refine Go.alu (pc := 727) (ns := [(adr (1536 * (j % 3))), (16 * (ln t))]) (w := (adr (1536 * (j % 3) + 16 * (ln t)))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 728) (ns := [(adr (1536 * (j % 3) + 16 * (ln t))), 198144]) (w := (adr (1536 * (j % 3) + 16 * (ln t) + 198144))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 729) (ns := [(adr (1536 * (j % 3))), (4 * (ln t))]) (w := (adr (1536 * (j % 3) + 4 * (ln t)))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.sel (b' := [(570, (adr (1536 * (j % 3) + 4 * (ln t)))), (569, (adr (1536 * (j % 3) + 16 * (ln t) + 198144))), (568, (adr (1536 * (j % 3) + 16 * (ln t)))), (563, (adr (8 * (j % 3)))), (486, ((j + 1) / 3 % 2)), (487, ((j + 1) % 3)), (4, (keys k)), (19, (ln t)), (478, (pairs k)), (480, (k.arg 3)), (481, (k.arg 4)), (482, (rows k - 1)), (483, (16 * (ln t))), (484, (i / 3 % 2)), (485, (i % 3)), (14, (B + 148)), (526, (4 * (ln t))), (553, (sp k t.1 i)), (554, q)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 730) (ns := [(adr (1536 * (j % 3) + 4 * (ln t))), 198144]) (w := (adr (1536 * (j % 3) + 4 * (ln t) + 198144))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 731) (ns := [(adr (1536 * (j % 3) + 4 * (ln t) + 198144))]) (w := (adr (1536 * (j % 3) + 4 * (ln t) + 198144))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.ld (pc := 732) (o := (1536 * (j % 3) + 4 * (ln t) + 198144)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) (by unfold smBytes; omega) (by simp only [qAt, kvAt, sfqAt, sfkAt, wtAt] <;> omega) fun v573 => ?_
  refine Go.alu (pc := 733) (ns := [(adr (1536 * (j % 3) + 4 * (ln t))), 198272]) (w := (adr (1536 * (j % 3) + 4 * (ln t) + 198272))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 734) (ns := [(adr (1536 * (j % 3) + 4 * (ln t) + 198272))]) (w := (adr (1536 * (j % 3) + 4 * (ln t) + 198272))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.ld (pc := 735) (o := (1536 * (j % 3) + 4 * (ln t) + 198272)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) (by unfold smBytes; omega) (by simp only [qAt, kvAt, sfqAt, sfkAt, wtAt] <;> omega) fun v576 => ?_
  refine Go.alu (pc := 736) (ns := [(adr (1536 * (j % 3) + 4 * (ln t))), 198400]) (w := (adr (1536 * (j % 3) + 4 * (ln t) + 198400))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 737) (ns := [(adr (1536 * (j % 3) + 4 * (ln t) + 198400))]) (w := (adr (1536 * (j % 3) + 4 * (ln t) + 198400))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.ld (pc := 738) (o := (1536 * (j % 3) + 4 * (ln t) + 198400)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) (by unfold smBytes; omega) (by simp only [qAt, kvAt, sfqAt, sfkAt, wtAt] <;> omega) fun v579 => ?_
  refine Go.alu (pc := 739) (ns := [(adr (1536 * (j % 3) + 4 * (ln t))), 198528]) (w := (adr (1536 * (j % 3) + 4 * (ln t) + 198528))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 740) (ns := [(adr (1536 * (j % 3) + 4 * (ln t) + 198528))]) (w := (adr (1536 * (j % 3) + 4 * (ln t) + 198528))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.ld (pc := 741) (o := (1536 * (j % 3) + 4 * (ln t) + 198528)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) (by unfold smBytes; omega) (by simp only [qAt, kvAt, sfqAt, sfkAt, wtAt] <;> omega) fun v582 => ?_
  refine Go.wbar (pc := 742) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 743) (ns := [(adr (1536 * (j % 3) + 16 * (ln t) + 198144))]) (w := (adr (1536 * (j % 3) + 16 * (ln t) + 198144))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.stv (pc := 744) (o := (1536 * (j % 3) + 16 * (ln t) + 198144)) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) (by omega)) rfl (by unfold smBytes; omega) (by simp only [qAt, kvAt, sfqAt, sfkAt, wtAt] <;> omega) ?_
  refine Go.alu (pc := 745) (ns := [(adr (1536 * (j % 3) + 4 * (ln t))), 198656]) (w := (adr (1536 * (j % 3) + 4 * (ln t) + 198656))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.sel (b' := [(584, (adr (1536 * (j % 3) + 4 * (ln t) + 198656))), (570, (adr (1536 * (j % 3) + 4 * (ln t)))), (568, (adr (1536 * (j % 3) + 16 * (ln t)))), (563, (adr (8 * (j % 3)))), (486, ((j + 1) / 3 % 2)), (487, ((j + 1) % 3)), (4, (keys k)), (19, (ln t)), (478, (pairs k)), (480, (k.arg 3)), (481, (k.arg 4)), (482, (rows k - 1)), (483, (16 * (ln t))), (484, (i / 3 % 2)), (485, (i % 3)), (14, (B + 148)), (526, (4 * (ln t))), (553, (sp k t.1 i)), (554, q)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 746) (ns := [(adr (1536 * (j % 3) + 4 * (ln t) + 198656))]) (w := (adr (1536 * (j % 3) + 4 * (ln t) + 198656))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.ld (pc := 747) (o := (1536 * (j % 3) + 4 * (ln t) + 198656)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) (by unfold smBytes; omega) (by simp only [qAt, kvAt, sfqAt, sfkAt, wtAt] <;> omega) fun v586 => ?_
  refine Go.alu (pc := 748) (ns := [(adr (1536 * (j % 3) + 4 * (ln t))), 198784]) (w := (adr (1536 * (j % 3) + 4 * (ln t) + 198784))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 749) (ns := [(adr (1536 * (j % 3) + 4 * (ln t) + 198784))]) (w := (adr (1536 * (j % 3) + 4 * (ln t) + 198784))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.ld (pc := 750) (o := (1536 * (j % 3) + 4 * (ln t) + 198784)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) (by unfold smBytes; omega) (by simp only [qAt, kvAt, sfqAt, sfkAt, wtAt] <;> omega) fun v589 => ?_
  refine Go.alu (pc := 751) (ns := [(adr (1536 * (j % 3) + 4 * (ln t))), 198912]) (w := (adr (1536 * (j % 3) + 4 * (ln t) + 198912))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 752) (ns := [(adr (1536 * (j % 3) + 4 * (ln t) + 198912))]) (w := (adr (1536 * (j % 3) + 4 * (ln t) + 198912))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.ld (pc := 753) (o := (1536 * (j % 3) + 4 * (ln t) + 198912)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) (by unfold smBytes; omega) (by simp only [qAt, kvAt, sfqAt, sfkAt, wtAt] <;> omega) fun v592 => ?_
  refine Go.alu (pc := 754) (ns := [(adr (1536 * (j % 3) + 4 * (ln t))), 199040]) (w := (adr (1536 * (j % 3) + 4 * (ln t) + 199040))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 755) (ns := [(adr (1536 * (j % 3) + 4 * (ln t) + 199040))]) (w := (adr (1536 * (j % 3) + 4 * (ln t) + 199040))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.ld (pc := 756) (o := (1536 * (j % 3) + 4 * (ln t) + 199040)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) (by unfold smBytes; omega) (by simp only [qAt, kvAt, sfqAt, sfkAt, wtAt] <;> omega) fun v595 => ?_
  refine Go.wbar (pc := 757) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 758) (ns := [(adr (1536 * (j % 3) + 16 * (ln t))), 198656]) (w := (adr (1536 * (j % 3) + 16 * (ln t) + 198656))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 759) (ns := [(adr (1536 * (j % 3) + 16 * (ln t) + 198656))]) (w := (adr (1536 * (j % 3) + 16 * (ln t) + 198656))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.stv (pc := 760) (o := (1536 * (j % 3) + 16 * (ln t) + 198656)) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) (by omega)) rfl (by unfold smBytes; omega) (by simp only [qAt, kvAt, sfqAt, sfkAt, wtAt] <;> omega) ?_
  refine Go.alu (pc := 761) (ns := [(adr (1536 * (j % 3) + 4 * (ln t))), 199168]) (w := (adr (1536 * (j % 3) + 4 * (ln t) + 199168))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.sel (b' := [(598, (adr (1536 * (j % 3) + 4 * (ln t) + 199168))), (570, (adr (1536 * (j % 3) + 4 * (ln t)))), (568, (adr (1536 * (j % 3) + 16 * (ln t)))), (563, (adr (8 * (j % 3)))), (486, ((j + 1) / 3 % 2)), (487, ((j + 1) % 3)), (4, (keys k)), (19, (ln t)), (478, (pairs k)), (480, (k.arg 3)), (481, (k.arg 4)), (482, (rows k - 1)), (483, (16 * (ln t))), (484, (i / 3 % 2)), (485, (i % 3)), (14, (B + 148)), (526, (4 * (ln t))), (553, (sp k t.1 i)), (554, q)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 762) (ns := [(adr (1536 * (j % 3) + 4 * (ln t) + 199168))]) (w := (adr (1536 * (j % 3) + 4 * (ln t) + 199168))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.ld (pc := 763) (o := (1536 * (j % 3) + 4 * (ln t) + 199168)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) (by unfold smBytes; omega) (by simp only [qAt, kvAt, sfqAt, sfkAt, wtAt] <;> omega) fun v600 => ?_
  refine Go.alu (pc := 764) (ns := [(adr (1536 * (j % 3) + 4 * (ln t))), 199296]) (w := (adr (1536 * (j % 3) + 4 * (ln t) + 199296))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 765) (ns := [(adr (1536 * (j % 3) + 4 * (ln t) + 199296))]) (w := (adr (1536 * (j % 3) + 4 * (ln t) + 199296))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.ld (pc := 766) (o := (1536 * (j % 3) + 4 * (ln t) + 199296)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) (by unfold smBytes; omega) (by simp only [qAt, kvAt, sfqAt, sfkAt, wtAt] <;> omega) fun v603 => ?_
  refine Go.alu (pc := 767) (ns := [(adr (1536 * (j % 3) + 4 * (ln t))), 199424]) (w := (adr (1536 * (j % 3) + 4 * (ln t) + 199424))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 768) (ns := [(adr (1536 * (j % 3) + 4 * (ln t) + 199424))]) (w := (adr (1536 * (j % 3) + 4 * (ln t) + 199424))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.ld (pc := 769) (o := (1536 * (j % 3) + 4 * (ln t) + 199424)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) (by unfold smBytes; omega) (by simp only [qAt, kvAt, sfqAt, sfkAt, wtAt] <;> omega) fun v606 => ?_
  refine Go.alu (pc := 770) (ns := [(adr (1536 * (j % 3) + 4 * (ln t))), 199552]) (w := (adr (1536 * (j % 3) + 4 * (ln t) + 199552))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 771) (ns := [(adr (1536 * (j % 3) + 4 * (ln t) + 199552))]) (w := (adr (1536 * (j % 3) + 4 * (ln t) + 199552))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.ld (pc := 772) (o := (1536 * (j % 3) + 4 * (ln t) + 199552)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) (by unfold smBytes; omega) (by simp only [qAt, kvAt, sfqAt, sfkAt, wtAt] <;> omega) fun v609 => ?_
  refine Go.wbar (pc := 773) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 774) (ns := [(adr (1536 * (j % 3) + 16 * (ln t))), 199168]) (w := (adr (1536 * (j % 3) + 16 * (ln t) + 199168))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 775) (ns := [(adr (1536 * (j % 3) + 16 * (ln t) + 199168))]) (w := (adr (1536 * (j % 3) + 16 * (ln t) + 199168))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.stv (pc := 776) (o := (1536 * (j % 3) + 16 * (ln t) + 199168)) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) (by omega)) rfl (by unfold smBytes; omega) (by simp only [qAt, kvAt, sfqAt, sfkAt, wtAt] <;> omega) ?_
  refine Go.fence (pc := 777) h rfl rfl (by first | rfl | omega) ?_
  refine Go.sel (b' := [(563, (adr (8 * (j % 3)))), (486, ((j + 1) / 3 % 2)), (487, ((j + 1) % 3)), (4, (keys k)), (19, (ln t)), (478, (pairs k)), (480, (k.arg 3)), (481, (k.arg 4)), (482, (rows k - 1)), (483, (16 * (ln t))), (484, (i / 3 % 2)), (485, (i % 3)), (14, (B + 148)), (526, (4 * (ln t))), (553, (sp k t.1 i)), (554, q)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.wbar (pc := 778) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 779) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 780) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 781) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 782) (r := 615) (p := 616) (x := W) (v := 0) h rfl rfl (by first | rfl | omega) rfl hW he ?_
  refine Go.aluNo (pc := 783) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 784) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 785) (ns := [0, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 786) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(486, ((j + 1) / 3 % 2)), (487, ((j + 1) % 3)), (4, (keys k)), (19, (ln t)), (478, (pairs k)), (480, (k.arg 3)), (481, (k.arg 4)), (482, (rows k - 1)), (483, (16 * (ln t))), (484, (i / 3 % 2)), (485, (i % 3)), (14, (B + 148)), (526, (4 * (ln t))), (553, (sp k t.1 i)), (554, q)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

set_option maxHeartbeats 1000000 in
theorem w14_turn0 (h : Setup k d) {B i : Nat} (hB : B = t.1.val + 148 * i) (hb : B < pairs k) {j q : Nat} (hq : q + 1 < sp k t.1 i)
    (cont : Gone k d t 714 m [(556, ((j + 1) % 3)), (555, ((j + 1) / 3 % 2)), (554, (q + 1)), (4, (keys k)), (19, (ln t)), (478, (pairs k)), (480, (k.arg 3)), (481, (k.arg 4)), (482, (rows k - 1)), (483, (16 * (ln t))), (484, (i / 3 % 2)), (485, (i % 3)), (14, (B + 148)), (526, (4 * (ln t))), (553, (sp k t.1 i))] F) :
    Gone k d t 789 m [(4, (keys k)), (19, (ln t)), (478, (pairs k)), (480, (k.arg 3)), (481, (k.arg 4)), (482, (rows k - 1)), (483, (16 * (ln t))), (484, (i / 3 % 2)), (485, (i % 3)), (486, ((j + 1) / 3 % 2)), (487, ((j + 1) % 3)), (14, (B + 148)), (526, (4 * (ln t))), (553, (sp k t.1 i)), (554, q)] (F) := by
  obtain ⟨n, cont⟩ := cont
  have hS := sp_small h t.1 i
  refine ⟨n + 6, ?_⟩
  refine Go.alu (pc := 789) (ns := [q, 1]) (w := (q + 1)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 790) (ns := [(q + 1), (sp k t.1 i)]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_eq ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 791) (ns := [((j + 1) / 3 % 2)]) (w := ((j + 1) / 3 % 2)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 792) (ns := [((j + 1) % 3)]) (w := ((j + 1) % 3)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 793) (h.text t) rfl rfl rfl rfl ?_
  refine Go.jump (pc := 794) (h.text t) rfl rfl ?_
  refine Go.sel (b' := [(556, ((j + 1) % 3)), (555, ((j + 1) / 3 % 2)), (554, (q + 1)), (4, (keys k)), (19, (ln t)), (478, (pairs k)), (480, (k.arg 3)), (481, (k.arg 4)), (482, (rows k - 1)), (483, (16 * (ln t))), (484, (i / 3 % 2)), (485, (i % 3)), (14, (B + 148)), (526, (4 * (ln t))), (553, (sp k t.1 i))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

set_option maxHeartbeats 1000000 in
theorem w14_turn1 (h : Setup k d) {B i : Nat} (hB : B = t.1.val + 148 * i) (hb : B < pairs k) {j q : Nat} (hq : q + 1 = sp k t.1 i)
    (cont : Gone k d t 634 m [(4, (keys k)), (19, (ln t)), (478, (pairs k)), (480, (k.arg 3)), (481, (k.arg 4)), (482, (rows k - 1)), (483, (16 * (ln t))), (484, (i / 3 % 2)), (485, (i % 3)), (486, ((j + 1) / 3 % 2)), (487, ((j + 1) % 3)), (14, (B + 148))] F) :
    Gone k d t 789 m [(4, (keys k)), (19, (ln t)), (478, (pairs k)), (480, (k.arg 3)), (481, (k.arg 4)), (482, (rows k - 1)), (483, (16 * (ln t))), (484, (i / 3 % 2)), (485, (i % 3)), (486, ((j + 1) / 3 % 2)), (487, ((j + 1) % 3)), (14, (B + 148)), (526, (4 * (ln t))), (553, (sp k t.1 i)), (554, q)] (F) := by
  obtain ⟨n, cont⟩ := cont
  have hS := sp_small h t.1 i
  refine ⟨n + 5, ?_⟩
  refine Go.alu (pc := 789) (ns := [q, 1]) (w := (q + 1)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 790) (ns := [(q + 1), (sp k t.1 i)]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_eq ..).trans (ind_one (by omega))) ?_
  refine Go.alu (pc := 791) (ns := [((j + 1) / 3 % 2)]) (w := ((j + 1) / 3 % 2)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 792) (ns := [((j + 1) % 3)]) (w := ((j + 1) % 3)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 793) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(4, (keys k)), (19, (ln t)), (478, (pairs k)), (480, (k.arg 3)), (481, (k.arg 4)), (482, (rows k - 1)), (483, (16 * (ln t))), (484, (i / 3 % 2)), (485, (i % 3)), (486, ((j + 1) / 3 % 2)), (487, ((j + 1) % 3)), (14, (B + 148))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

set_option maxHeartbeats 1000000 in
theorem w14_next0 (h : Setup k d) {B i : Nat} (hB : B = t.1.val + 148 * i) (hb : B < pairs k) {j : Nat} (hn : B + 148 < pairs k)
    (cont : Gone k d t 642 m [(485, ((i + 1) % 3)), (484, ((i + 1) / 3 % 2)), (4, (keys k)), (19, (ln t)), (478, (pairs k)), (480, (k.arg 3)), (481, (k.arg 4)), (482, (rows k - 1)), (483, (16 * (ln t))), (486, (j / 3 % 2)), (487, (j % 3)), (14, (B + 148))] F) :
    Gone k d t 634 m [(4, (keys k)), (19, (ln t)), (478, (pairs k)), (480, (k.arg 3)), (481, (k.arg 4)), (482, (rows k - 1)), (483, (16 * (ln t))), (484, (i / 3 % 2)), (485, (i % 3)), (486, (j / 3 % 2)), (487, (j % 3)), (14, (B + 148))] (F) := by
  obtain ⟨n, cont⟩ := cont
  have hsm := small h; have hpp := pairs_eq (k := k)
  refine ⟨n + 8, ?_⟩
  refine Go.alu (pc := 634) (ns := [(i % 3), 1]) (w := ((i % 3) + 1)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 635) (ns := [((i % 3) + 1), 2]) (w := (ind (i % 3 = 2))) (h.text t) rfl rfl rfl rfl rfl st_gt ?_
  refine Go.alu (pc := 636) (ns := [(B + 148), (pairs k)]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_geu ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 637) (ns := [1, 0, (ind (i % 3 = 2))]) (w := (ind (i % 3 = 2))) (h.text t) rfl rfl rfl rfl rfl pa_sel ?_
  refine Go.alu (pc := 638) (ns := [(i / 3 % 2), (ind (i % 3 = 2))]) (w := ((i + 1) / 3 % 2)) (h.text t) rfl rfl rfl rfl rfl pa_xor ?_
  refine Go.alu (pc := 639) (ns := [(i % 3), 4294967294]) (w := ((i % 3 + 4294967294) % 4294967296)) (h.text t) rfl rfl rfl rfl rfl (a_add ..) ?_
  refine Go.alu (pc := 640) (ns := [((i % 3 + 4294967294) % 4294967296), ((i % 3) + 1), (ind (i % 3 = 2))]) (w := ((i + 1) % 3)) (h.text t) rfl rfl rfl rfl rfl st_sel ?_
  refine Go.past (pc := 641) (h.text t) rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(485, ((i + 1) % 3)), (484, ((i + 1) / 3 % 2)), (4, (keys k)), (19, (ln t)), (478, (pairs k)), (480, (k.arg 3)), (481, (k.arg 4)), (482, (rows k - 1)), (483, (16 * (ln t))), (486, (j / 3 % 2)), (487, (j % 3)), (14, (B + 148))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

set_option maxHeartbeats 1000000 in
theorem w14_next1 (h : Setup k d) {B i : Nat} (hB : B = t.1.val + 148 * i) (hb : B < pairs k) {j : Nat} (hn : pairs k ≤ B + 148)
    (cont : Gone k d t 1846 m [] F) :
    Gone k d t 634 m [(4, (keys k)), (19, (ln t)), (478, (pairs k)), (480, (k.arg 3)), (481, (k.arg 4)), (482, (rows k - 1)), (483, (16 * (ln t))), (484, (i / 3 % 2)), (485, (i % 3)), (486, (j / 3 % 2)), (487, (j % 3)), (14, (B + 148))] (F) := by
  obtain ⟨n, cont⟩ := cont
  have hsm := small h; have hpp := pairs_eq (k := k)
  refine ⟨n + 8, ?_⟩
  refine Go.alu (pc := 634) (ns := [(i % 3), 1]) (w := ((i % 3) + 1)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 635) (ns := [((i % 3) + 1), 2]) (w := (ind (i % 3 = 2))) (h.text t) rfl rfl rfl rfl rfl st_gt ?_
  refine Go.alu (pc := 636) (ns := [(B + 148), (pairs k)]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_geu ..).trans (ind_one (by omega))) ?_
  refine Go.alu (pc := 637) (ns := [1, 0, (ind (i % 3 = 2))]) (w := (ind (i % 3 = 2))) (h.text t) rfl rfl rfl rfl rfl pa_sel ?_
  refine Go.alu (pc := 638) (ns := [(i / 3 % 2), (ind (i % 3 = 2))]) (w := ((i + 1) / 3 % 2)) (h.text t) rfl rfl rfl rfl rfl pa_xor ?_
  refine Go.alu (pc := 639) (ns := [(i % 3), 4294967294]) (w := ((i % 3 + 4294967294) % 4294967296)) (h.text t) rfl rfl rfl rfl rfl (a_add ..) ?_
  refine Go.alu (pc := 640) (ns := [((i % 3 + 4294967294) % 4294967296), ((i % 3) + 1), (ind (i % 3 = 2))]) (w := ((i + 1) % 3)) (h.text t) rfl rfl rfl rfl rfl st_sel ?_
  refine Go.taken (pc := 641) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := []) trivial ?_
  exact cont

end
end Lachesis.SparseScores.Pf.Trip
