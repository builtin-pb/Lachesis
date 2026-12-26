import Kernels.SparseScores.Walk

/-! # The first lines

Written by `scripts/walkS.py`. -/

namespace Lachesis.SparseScores.Pf.Trip
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {n m : Nat} {F : List Entry}

set_option maxHeartbeats 4000000 in
theorem s0_0 (h : Setup k d) {e : Prop} [Decidable e] {w : Nat} (hw : t.2.val / 32 = w) (hw12 : w < 12) (hm : m = 0) (hb : pairs k ≤ t.1.val)
    (cont : Gone k d t 1838 (m + 4) [(17, w)] F) :
    Gone k d t 0 m [(0, t.1.val), (1, t.2.val), (2, (ln t))] (start w e ++ F) := by
  obtain ⟨n, cont⟩ := cont
  have hsm := small h; have hpp := pairs_eq (k := k); have hc := h.cta t; have hptr : ptrAt = 203712 := rfl; have hln : ln t = t.2.val % 32 := rfl
  have h13 : (w = 13) = False := eq_false (by omega)
  have h14 : (w = 14) = False := eq_false (by omega)
  have h15 : (w = 15) = False := eq_false (by omega)
  have h12 : (12 ≤ w) = False := eq_false (by omega)
  simp only [start, h13, h14, h15, h12, or_self, ↓reduceIte, List.append_nil, List.cons_append, List.nil_append]
  refine ⟨n + 40, ?_⟩
  refine Go.param (pc := 0) (i := 0) (w := 4) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) ?_
  refine Go.param (pc := 1) (i := 1) (w := 4) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) ?_
  refine Go.param (pc := 2) (i := 2) (w := 4) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) ?_
  refine Go.param (pc := 3) (i := 3) (w := 8) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) ?_
  refine Go.param (pc := 4) (i := 4) (w := 8) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) ?_
  refine Go.param (pc := 5) (i := 6) (w := 8) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) ?_
  refine Go.alu (pc := 6) (ns := [2097152]) (w := 2097152) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 7) (ns := [2359296]) (w := 2359296) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 8) (ns := [2621440]) (w := 2621440) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 9) (ns := [2883584]) (w := 2883584) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 10) (ns := [3145728]) (w := 3145728) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 11) (ns := [t.1.val]) (w := t.1.val) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 12) (ns := [t.2.val]) (w := t.2.val) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 13) (ns := [t.2.val, 5]) (w := w) (h.text t) rfl rfl rfl rfl rfl ((a_shr_div (P := 32) (by decide)).trans (by omega)) ?_
  refine Go.shfl (pc := 14) (v := w) (f := fun _ => w) h rfl rfl (by first | rfl | omega) (by decide) rfl (by omega) ?_
  refine Go.alu (pc := 15) (ns := [(ln t)]) (w := (ln t)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(19, (ln t)), (17, w), (14, t.1.val), (13, 3145728), (12, 2883584), (11, 2621440), (10, 2359296), (9, 2097152), (8, (Arr.out.addr k)), (7, (k.arg 4)), (6, (k.arg 3)), (5, (SparseScores.line k)), (4, (keys k)), (3, (rows k))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 16) (ns := [w, 13]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_eq ..).trans (ind_zero (by omega))) ?_
  refine Go.past (pc := 17) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 18) (ns := [w, 12]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.taken (pc := 19) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.wbar (pc := 108) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 109) (ns := [w, 14]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.taken (pc := 110) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.bar (pc := 115) (i := 0) (cnt := 0) h rfl rfl (by first | rfl | omega) rfl rfl (by decide) ?_
  refine Go.alu (pc := 116) (ns := [w, 12]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_ltu ..).trans (ind_one (by omega))) ?_
  refine Go.taken (pc := 117) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 119) (ns := [w, 13]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_gts ..).trans (ind_zero (by rw [toInt_small (by omega), toInt_small (by omega)]; omega))) ?_
  refine Go.past (pc := 120) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 121) (ns := [w, 12]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_eq ..).trans (ind_zero (by omega))) ?_
  refine Go.past (pc := 122) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 123) (ns := [w, 13]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_eq ..).trans (ind_zero (by omega))) ?_
  refine Go.past (pc := 124) (h.text t) rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(19, (ln t)), (17, w), (14, t.1.val), (8, (Arr.out.addr k)), (7, (k.arg 4)), (6, (k.arg 3)), (5, (SparseScores.line k)), (4, (keys k)), (3, (rows k))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.jump (pc := 125) (h.text t) rfl rfl ?_
  refine Go.alu (pc := 795) (ns := [w, 11]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_gtu ..).trans (ind_zero (by omega))) ?_
  refine Go.past (pc := 796) (h.text t) rfl rfl rfl rfl ?_
  refine Go.regs (pc := 797) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 798) (ns := [(rows k), 1]) (w := (rows k + 1)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 799) (ns := [(rows k + 1), 1]) (w := (pairs k)) (h.text t) rfl rfl rfl rfl rfl ((a_shr_div (P := 2) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 800) (ns := [t.1.val, (pairs k)]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_geu ..).trans (ind_one (by omega))) ?_
  refine Go.taken (pc := 801) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(17, w)]) ⟨rfl, trivial⟩ ?_
  exact cont

set_option maxHeartbeats 4000000 in
theorem s12_0 (h : Setup k d) {e : Prop} [Decidable e] (hw : t.2.val / 32 = 12) (hm : m = 0) (hb : pairs k ≤ t.1.val)
    (cont : Gone k d t 1846 (m + 4) [] F) :
    Gone k d t 0 m [(0, t.1.val), (1, t.2.val), (2, (ln t))] (start 12 e ++ F) := by
  obtain ⟨n, cont⟩ := cont
  have hsm := small h; have hpp := pairs_eq (k := k); have hc := h.cta t; have hptr : ptrAt = 203712 := rfl; have hln : ln t = t.2.val % 32 := rfl
  have hst : start 12 e = [⟨0, 0, 0, .shfl 14 (fun _ => 12) 0⟩, ⟨0, 50, 1, .wbar 108⟩, ⟨0, 52, 2, .bar 115 0 0⟩, ⟨0, 53, 3, .regs 118⟩] := by rfl
  rw [hst]; simp only [List.cons_append, List.nil_append]
  refine ⟨n + 61, ?_⟩
  refine Go.param (pc := 0) (i := 0) (w := 4) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) ?_
  refine Go.param (pc := 1) (i := 1) (w := 4) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) ?_
  refine Go.param (pc := 2) (i := 2) (w := 4) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) ?_
  refine Go.param (pc := 3) (i := 3) (w := 8) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) ?_
  refine Go.param (pc := 4) (i := 4) (w := 8) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) ?_
  refine Go.param (pc := 5) (i := 6) (w := 8) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) ?_
  refine Go.alu (pc := 6) (ns := [2097152]) (w := 2097152) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 7) (ns := [2359296]) (w := 2359296) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 8) (ns := [2621440]) (w := 2621440) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 9) (ns := [2883584]) (w := 2883584) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 10) (ns := [3145728]) (w := 3145728) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 11) (ns := [t.1.val]) (w := t.1.val) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 12) (ns := [t.2.val]) (w := t.2.val) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 13) (ns := [t.2.val, 5]) (w := 12) (h.text t) rfl rfl rfl rfl rfl ((a_shr_div (P := 32) (by decide)).trans (by omega)) ?_
  refine Go.shfl (pc := 14) (v := 12) (f := fun _ => 12) h rfl rfl (by first | rfl | omega) (by decide) rfl (by omega) ?_
  refine Go.alu (pc := 15) (ns := [(ln t)]) (w := (ln t)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(19, (ln t)), (17, 12), (14, t.1.val), (13, 3145728), (12, 2883584), (11, 2621440), (10, 2359296), (9, 2097152), (8, (Arr.out.addr k)), (7, (k.arg 4)), (6, (k.arg 3)), (5, (SparseScores.line k)), (4, (keys k)), (3, (rows k))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 16) (ns := [12, 13]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 17) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 18) (ns := [12, 12]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 19) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 20) (ns := [2097152, 0]) (w := 2097152) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 21) (ns := [2097152, 16777216]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 22) (ns := [2097152, 4398046511104]) (w := 4398048608256) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 23) (ns := [4398048608256, 18446744073709551615, 1]) (w := 4398048608256) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.prefetch (pc := 24) (v := 4398048608256) h rfl rfl (dV rfl (by decide) rfl) rfl ?_
  refine Go.alu (pc := 25) (ns := [2359296, 0]) (w := 2359296) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 26) (ns := [2359296, 16777216]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 27) (ns := [2359296, 4398046511104]) (w := 4398048870400) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 28) (ns := [4398048870400, 18446744073709551615, 1]) (w := 4398048870400) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.prefetch (pc := 29) (v := 4398048870400) h rfl rfl (dV rfl (by decide) rfl) rfl ?_
  refine Go.alu (pc := 30) (ns := [3145728, 0]) (w := 3145728) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 31) (ns := [3145728, 16777216]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(31, 1), (30, 3145728), (19, (ln t)), (17, 12), (14, t.1.val), (13, 3145728), (12, 2883584), (11, 2621440), (10, 2359296), (9, 2097152), (8, (Arr.out.addr k)), (7, (k.arg 4)), (6, (k.arg 3)), (5, (SparseScores.line k)), (4, (keys k)), (3, (rows k))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 32) (ns := [3145728, 4398046511104]) (w := 4398049656832) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 33) (ns := [4398049656832, 18446744073709551615, 1]) (w := 4398049656832) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.prefetch (pc := 34) (v := 4398049656832) h rfl rfl (dV rfl (by decide) rfl) rfl ?_
  refine Go.alu (pc := 35) (ns := [2621440, 0]) (w := 2621440) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 36) (ns := [2621440, 16777216]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 37) (ns := [2621440, 4398046511104]) (w := 4398049132544) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 38) (ns := [4398049132544, 18446744073709551615, 1]) (w := 4398049132544) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.prefetch (pc := 39) (v := 4398049132544) h rfl rfl (dV rfl (by decide) rfl) rfl ?_
  refine Go.alu (pc := 40) (ns := [2883584, 0]) (w := 2883584) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 41) (ns := [2883584, 16777216]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 42) (ns := [2883584, 4398046511104]) (w := 4398049394688) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 43) (ns := [4398049394688, 18446744073709551615, 1]) (w := 4398049394688) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.prefetch (pc := 44) (v := 4398049394688) h rfl rfl (dV rfl (by decide) rfl) rfl ?_
  refine Go.jump (pc := 45) (h.text t) rfl rfl ?_
  refine Go.wbar (pc := 108) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 109) (ns := [12, 14]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(77, 1), (19, (ln t)), (17, 12), (14, t.1.val), (13, 3145728), (12, 2883584), (11, 2621440), (10, 2359296), (9, 2097152), (8, (Arr.out.addr k)), (7, (k.arg 4)), (6, (k.arg 3)), (5, (SparseScores.line k)), (4, (keys k)), (3, (rows k))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.taken (pc := 110) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.bar (pc := 115) (i := 0) (cnt := 0) h rfl rfl (by first | rfl | omega) rfl rfl (by decide) ?_
  refine Go.alu (pc := 116) (ns := [12, 12]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 117) (h.text t) rfl rfl rfl rfl ?_
  refine Go.regs (pc := 118) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 119) (ns := [12, 13]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 120) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 121) (ns := [12, 12]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 122) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 368) (ns := [(rows k), 1]) (w := (rows k + 1)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 369) (ns := [(rows k + 1), 1]) (w := (pairs k)) (h.text t) rfl rfl rfl rfl rfl ((a_shr_div (P := 2) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 370) (ns := [t.1.val, (pairs k)]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_geu ..).trans (ind_one (by omega))) ?_
  refine Go.taken (pc := 371) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := []) trivial ?_
  exact cont

set_option maxHeartbeats 4000000 in
theorem s13e_0 (h : Setup k d) {e : Prop} [Decidable e] (hE : e) {W : Nat} (hW : W = Elected k t.1 (wp t)) (he : (if W = ln t then 1 else 0) = 1) (hw : t.2.val / 32 = 13) (hm : m = 0) (hb : pairs k ≤ t.1.val)
    (cont : Gone k d t 1846 (m + 5) [] F) :
    Gone k d t 0 m [(0, t.1.val), (1, t.2.val), (2, (ln t))] (start 13 e ++ F) := by
  obtain ⟨n, cont⟩ := cont
  have hsm := small h; have hpp := pairs_eq (k := k); have hc := h.cta t; have hptr : ptrAt = 203712 := rfl; have hln : ln t = t.2.val % 32 := rfl
  have hst : start 13 e = [⟨0, 0, 0, .shfl 14 (fun _ => 13) 0⟩, ⟨0, 1, 1, .elect 49⟩, ⟨0, 4, 2, .init 203520 2⟩, ⟨0, 5, 2, .init 203544 1⟩, ⟨0, 6, 2, .init 203568 416⟩, ⟨0, 7, 2, .init 203528 2⟩, ⟨0, 8, 2, .init 203552 1⟩, ⟨0, 9, 2, .init 203576 416⟩, ⟨0, 10, 2, .init 203536 2⟩, ⟨0, 11, 2, .init 203560 1⟩, ⟨0, 12, 2, .init 203584 416⟩, ⟨0, 13, 2, .init 203592 2⟩, ⟨0, 14, 2, .init 203616 1⟩, ⟨0, 15, 2, .init 203640 1⟩, ⟨0, 16, 2, .init 203600 2⟩, ⟨0, 17, 2, .init 203624 1⟩, ⟨0, 18, 2, .init 203648 1⟩, ⟨0, 19, 2, .init 203608 2⟩, ⟨0, 20, 2, .init 203632 1⟩, ⟨0, 21, 2, .init 203656 1⟩, ⟨0, 22, 2, .init 203664 1⟩, ⟨0, 23, 2, .init 203688 128⟩, ⟨0, 24, 2, .init 203672 1⟩, ⟨0, 25, 2, .init 203696 128⟩, ⟨0, 26, 2, .init 203680 1⟩, ⟨0, 27, 2, .init 203704 128⟩, ⟨0, 40, 2, .fence (.restricted .mbarInit)⟩, ⟨0, 50, 2, .wbar 108⟩, ⟨0, 52, 3, .bar 115 0 0⟩, ⟨0, 53, 4, .regs 118⟩] := by unfold start only; simp only [hE, ↓reduceIte]; rfl
  rw [hst]; simp only [List.cons_append, List.nil_append]
  refine ⟨n + 97, ?_⟩
  refine Go.param (pc := 0) (i := 0) (w := 4) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) ?_
  refine Go.param (pc := 1) (i := 1) (w := 4) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) ?_
  refine Go.param (pc := 2) (i := 2) (w := 4) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) ?_
  refine Go.param (pc := 3) (i := 3) (w := 8) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) ?_
  refine Go.param (pc := 4) (i := 4) (w := 8) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) ?_
  refine Go.param (pc := 5) (i := 6) (w := 8) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) ?_
  refine Go.alu (pc := 6) (ns := [2097152]) (w := 2097152) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 7) (ns := [2359296]) (w := 2359296) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 8) (ns := [2621440]) (w := 2621440) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 9) (ns := [2883584]) (w := 2883584) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 10) (ns := [3145728]) (w := 3145728) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 11) (ns := [t.1.val]) (w := t.1.val) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 12) (ns := [t.2.val]) (w := t.2.val) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 13) (ns := [t.2.val, 5]) (w := 13) (h.text t) rfl rfl rfl rfl rfl ((a_shr_div (P := 32) (by decide)).trans (by omega)) ?_
  refine Go.shfl (pc := 14) (v := 13) (f := fun _ => 13) h rfl rfl (by first | rfl | omega) (by decide) rfl (by omega) ?_
  refine Go.alu (pc := 15) (ns := [(ln t)]) (w := (ln t)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(19, (ln t)), (17, 13), (14, t.1.val), (13, 3145728), (12, 2883584), (11, 2621440), (10, 2359296), (9, 2097152), (8, (Arr.out.addr k)), (7, (k.arg 4)), (6, (k.arg 3)), (5, (SparseScores.line k)), (4, (keys k)), (3, (rows k))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 16) (ns := [13, 13]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 17) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 46) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 47) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 48) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 49) (r := 45) (p := 46) (x := W) (v := 1) h rfl rfl (by first | rfl | omega) rfl hW he ?_
  refine Go.aluYes (pc := 50) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 51) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 52) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 53) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 54) (ns := [0 + 1024]) (w := (adr 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 55) (ns := [(adr 0), 203520]) (w := (adr 203520)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 56) (ns := [2]) (w := 2) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.init (pc := 57) (o := 203520) (cnt := 2) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) rfl (by unfold smBytes; omega) (by decide) rfl rfl ?_
  refine Go.alu (pc := 58) (ns := [(adr 0), 203544]) (w := (adr 203544)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 59) (ns := [1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(52, 1), (51, (adr 203544)), (50, 2), (48, (adr 0)), (19, (ln t)), (17, 13), (14, t.1.val), (13, 3145728), (12, 2883584), (11, 2621440), (10, 2359296), (9, 2097152), (8, (Arr.out.addr k)), (7, (k.arg 4)), (6, (k.arg 3)), (5, (SparseScores.line k)), (4, (keys k)), (3, (rows k))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.init (pc := 60) (o := 203544) (cnt := 1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) rfl (by unfold smBytes; omega) (by decide) rfl rfl ?_
  refine Go.alu (pc := 61) (ns := [(adr 0), 203568]) (w := (adr 203568)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 62) (ns := [416]) (w := 416) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.init (pc := 63) (o := 203568) (cnt := 416) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) rfl (by unfold smBytes; omega) (by decide) rfl rfl ?_
  refine Go.alu (pc := 64) (ns := [(adr 0), 203528]) (w := (adr 203528)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.init (pc := 65) (o := 203528) (cnt := 2) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) rfl (by unfold smBytes; omega) (by decide) rfl rfl ?_
  refine Go.alu (pc := 66) (ns := [(adr 0), 203552]) (w := (adr 203552)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.init (pc := 67) (o := 203552) (cnt := 1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) rfl (by unfold smBytes; omega) (by decide) rfl rfl ?_
  refine Go.alu (pc := 68) (ns := [(adr 0), 203576]) (w := (adr 203576)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.init (pc := 69) (o := 203576) (cnt := 416) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) rfl (by unfold smBytes; omega) (by decide) rfl rfl ?_
  refine Go.alu (pc := 70) (ns := [(adr 0), 203536]) (w := (adr 203536)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.init (pc := 71) (o := 203536) (cnt := 2) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) rfl (by unfold smBytes; omega) (by decide) rfl rfl ?_
  refine Go.alu (pc := 72) (ns := [(adr 0), 203560]) (w := (adr 203560)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.init (pc := 73) (o := 203560) (cnt := 1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) rfl (by unfold smBytes; omega) (by decide) rfl rfl ?_
  refine Go.alu (pc := 74) (ns := [(adr 0), 203584]) (w := (adr 203584)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.init (pc := 75) (o := 203584) (cnt := 416) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) rfl (by unfold smBytes; omega) (by decide) rfl rfl ?_
  refine Go.sel (b' := [(52, 1), (50, 2), (48, (adr 0)), (19, (ln t)), (17, 13), (14, t.1.val), (13, 3145728), (12, 2883584), (11, 2621440), (10, 2359296), (9, 2097152), (8, (Arr.out.addr k)), (7, (k.arg 4)), (6, (k.arg 3)), (5, (SparseScores.line k)), (4, (keys k)), (3, (rows k))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 76) (ns := [(adr 0), 203592]) (w := (adr 203592)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.init (pc := 77) (o := 203592) (cnt := 2) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) rfl (by unfold smBytes; omega) (by decide) rfl rfl ?_
  refine Go.alu (pc := 78) (ns := [(adr 0), 203616]) (w := (adr 203616)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.init (pc := 79) (o := 203616) (cnt := 1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) rfl (by unfold smBytes; omega) (by decide) rfl rfl ?_
  refine Go.alu (pc := 80) (ns := [(adr 0), 203640]) (w := (adr 203640)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.init (pc := 81) (o := 203640) (cnt := 1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) rfl (by unfold smBytes; omega) (by decide) rfl rfl ?_
  refine Go.alu (pc := 82) (ns := [(adr 0), 203600]) (w := (adr 203600)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.init (pc := 83) (o := 203600) (cnt := 2) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) rfl (by unfold smBytes; omega) (by decide) rfl rfl ?_
  refine Go.alu (pc := 84) (ns := [(adr 0), 203624]) (w := (adr 203624)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.init (pc := 85) (o := 203624) (cnt := 1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) rfl (by unfold smBytes; omega) (by decide) rfl rfl ?_
  refine Go.alu (pc := 86) (ns := [(adr 0), 203648]) (w := (adr 203648)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.init (pc := 87) (o := 203648) (cnt := 1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) rfl (by unfold smBytes; omega) (by decide) rfl rfl ?_
  refine Go.alu (pc := 88) (ns := [(adr 0), 203608]) (w := (adr 203608)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.init (pc := 89) (o := 203608) (cnt := 2) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) rfl (by unfold smBytes; omega) (by decide) rfl rfl ?_
  refine Go.alu (pc := 90) (ns := [(adr 0), 203632]) (w := (adr 203632)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.init (pc := 91) (o := 203632) (cnt := 1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) rfl (by unfold smBytes; omega) (by decide) rfl rfl ?_
  refine Go.sel (b' := [(52, 1), (48, (adr 0)), (19, (ln t)), (17, 13), (14, t.1.val), (13, 3145728), (12, 2883584), (11, 2621440), (10, 2359296), (9, 2097152), (8, (Arr.out.addr k)), (7, (k.arg 4)), (6, (k.arg 3)), (5, (SparseScores.line k)), (4, (keys k)), (3, (rows k))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 92) (ns := [(adr 0), 203656]) (w := (adr 203656)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.init (pc := 93) (o := 203656) (cnt := 1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) rfl (by unfold smBytes; omega) (by decide) rfl rfl ?_
  refine Go.alu (pc := 94) (ns := [(adr 0), 203664]) (w := (adr 203664)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.init (pc := 95) (o := 203664) (cnt := 1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) rfl (by unfold smBytes; omega) (by decide) rfl rfl ?_
  refine Go.alu (pc := 96) (ns := [(adr 0), 203688]) (w := (adr 203688)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 97) (ns := [128]) (w := 128) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.init (pc := 98) (o := 203688) (cnt := 128) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) rfl (by unfold smBytes; omega) (by decide) rfl rfl ?_
  refine Go.alu (pc := 99) (ns := [(adr 0), 203672]) (w := (adr 203672)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.init (pc := 100) (o := 203672) (cnt := 1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) rfl (by unfold smBytes; omega) (by decide) rfl rfl ?_
  refine Go.alu (pc := 101) (ns := [(adr 0), 203696]) (w := (adr 203696)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.init (pc := 102) (o := 203696) (cnt := 128) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) rfl (by unfold smBytes; omega) (by decide) rfl rfl ?_
  refine Go.alu (pc := 103) (ns := [(adr 0), 203680]) (w := (adr 203680)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.init (pc := 104) (o := 203680) (cnt := 1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) rfl (by unfold smBytes; omega) (by decide) rfl rfl ?_
  refine Go.alu (pc := 105) (ns := [(adr 0), 203704]) (w := (adr 203704)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.init (pc := 106) (o := 203704) (cnt := 128) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) rfl (by unfold smBytes; omega) (by decide) rfl rfl ?_
  refine Go.fence (pc := 107) h rfl rfl (by first | rfl | omega) ?_
  refine Go.sel (b' := [(19, (ln t)), (17, 13), (14, t.1.val), (13, 3145728), (12, 2883584), (11, 2621440), (10, 2359296), (9, 2097152), (8, (Arr.out.addr k)), (7, (k.arg 4)), (6, (k.arg 3)), (5, (SparseScores.line k)), (4, (keys k)), (3, (rows k))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.wbar (pc := 108) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 109) (ns := [13, 14]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 110) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.bar (pc := 115) (i := 0) (cnt := 0) h rfl rfl (by first | rfl | omega) rfl rfl (by decide) ?_
  refine Go.alu (pc := 116) (ns := [13, 12]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 117) (h.text t) rfl rfl rfl rfl ?_
  refine Go.regs (pc := 118) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 119) (ns := [13, 13]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 120) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 121) (ns := [13, 12]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 122) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 123) (ns := [13, 13]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 124) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 126) (ns := [(rows k), 1]) (w := (rows k + 1)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 127) (ns := [(rows k + 1), 1]) (w := (pairs k)) (h.text t) rfl rfl rfl rfl rfl ((a_shr_div (P := 2) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 128) (ns := [t.1.val, (pairs k)]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_geu ..).trans (ind_one (by omega))) ?_
  refine Go.sel (b' := [(87, 1), (86, (pairs k)), (14, t.1.val), (11, 2621440), (7, (k.arg 4)), (6, (k.arg 3)), (4, (keys k)), (3, (rows k))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.taken (pc := 129) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := []) trivial ?_
  exact cont

set_option maxHeartbeats 4000000 in
theorem s13n_0 (h : Setup k d) {e : Prop} [Decidable e] (hE : ¬e) {W : Nat} (hW : W = Elected k t.1 (wp t)) (he : (if W = ln t then 1 else 0) = 0) (hw : t.2.val / 32 = 13) (hm : m = 0) (hb : pairs k ≤ t.1.val)
    (cont : Gone k d t 1846 (m + 5) [] F) :
    Gone k d t 0 m [(0, t.1.val), (1, t.2.val), (2, (ln t))] (start 13 e ++ F) := by
  obtain ⟨n, cont⟩ := cont
  have hsm := small h; have hpp := pairs_eq (k := k); have hc := h.cta t; have hptr : ptrAt = 203712 := rfl; have hln : ln t = t.2.val % 32 := rfl
  have hst : start 13 e = [⟨0, 0, 0, .shfl 14 (fun _ => 13) 0⟩, ⟨0, 1, 1, .elect 49⟩, ⟨0, 50, 2, .wbar 108⟩, ⟨0, 52, 3, .bar 115 0 0⟩, ⟨0, 53, 4, .regs 118⟩] := by unfold start only; simp only [hE, ↓reduceIte]; rfl
  rw [hst]; simp only [List.cons_append, List.nil_append]
  refine ⟨n + 43, ?_⟩
  refine Go.param (pc := 0) (i := 0) (w := 4) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) ?_
  refine Go.param (pc := 1) (i := 1) (w := 4) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) ?_
  refine Go.param (pc := 2) (i := 2) (w := 4) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) ?_
  refine Go.param (pc := 3) (i := 3) (w := 8) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) ?_
  refine Go.param (pc := 4) (i := 4) (w := 8) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) ?_
  refine Go.param (pc := 5) (i := 6) (w := 8) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) ?_
  refine Go.alu (pc := 6) (ns := [2097152]) (w := 2097152) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 7) (ns := [2359296]) (w := 2359296) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 8) (ns := [2621440]) (w := 2621440) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 9) (ns := [2883584]) (w := 2883584) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 10) (ns := [3145728]) (w := 3145728) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 11) (ns := [t.1.val]) (w := t.1.val) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 12) (ns := [t.2.val]) (w := t.2.val) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 13) (ns := [t.2.val, 5]) (w := 13) (h.text t) rfl rfl rfl rfl rfl ((a_shr_div (P := 32) (by decide)).trans (by omega)) ?_
  refine Go.shfl (pc := 14) (v := 13) (f := fun _ => 13) h rfl rfl (by first | rfl | omega) (by decide) rfl (by omega) ?_
  refine Go.alu (pc := 15) (ns := [(ln t)]) (w := (ln t)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(19, (ln t)), (17, 13), (14, t.1.val), (13, 3145728), (12, 2883584), (11, 2621440), (10, 2359296), (9, 2097152), (8, (Arr.out.addr k)), (7, (k.arg 4)), (6, (k.arg 3)), (5, (SparseScores.line k)), (4, (keys k)), (3, (rows k))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 16) (ns := [13, 13]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 17) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 46) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 47) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 48) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 49) (r := 45) (p := 46) (x := W) (v := 0) h rfl rfl (by first | rfl | omega) rfl hW he ?_
  refine Go.aluNo (pc := 50) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 51) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 52) (ns := [0, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 53) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.wbar (pc := 108) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 109) (ns := [13, 14]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 110) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.bar (pc := 115) (i := 0) (cnt := 0) h rfl rfl (by first | rfl | omega) rfl rfl (by decide) ?_
  refine Go.alu (pc := 116) (ns := [13, 12]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 117) (h.text t) rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(19, (ln t)), (17, 13), (14, t.1.val), (13, 3145728), (12, 2883584), (11, 2621440), (10, 2359296), (9, 2097152), (8, (Arr.out.addr k)), (7, (k.arg 4)), (6, (k.arg 3)), (5, (SparseScores.line k)), (4, (keys k)), (3, (rows k))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.regs (pc := 118) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 119) (ns := [13, 13]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 120) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 121) (ns := [13, 12]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 122) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 123) (ns := [13, 13]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 124) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 126) (ns := [(rows k), 1]) (w := (rows k + 1)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 127) (ns := [(rows k + 1), 1]) (w := (pairs k)) (h.text t) rfl rfl rfl rfl rfl ((a_shr_div (P := 2) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 128) (ns := [t.1.val, (pairs k)]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_geu ..).trans (ind_one (by omega))) ?_
  refine Go.taken (pc := 129) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := []) trivial ?_
  exact cont

set_option maxHeartbeats 4000000 in
theorem s14_0 (h : Setup k d) {e : Prop} [Decidable e] (hw : t.2.val / 32 = 14) (hm : m = 0) (hb : pairs k ≤ t.1.val)
    (cont : Gone k d t 1846 (m + 5) [] F) :
    Gone k d t 0 m [(0, t.1.val), (1, t.2.val), (2, (ln t))] (start 14 e ++ F) := by
  obtain ⟨n, cont⟩ := cont
  have hsm := small h; have hpp := pairs_eq (k := k); have hc := h.cta t; have hptr : ptrAt = 203712 := rfl; have hln : ln t = t.2.val % 32 := rfl
  have hst : start 14 e = [⟨0, 0, 0, .shfl 14 (fun _ => 14) 0⟩, ⟨0, 50, 1, .wbar 108⟩, ⟨0, 51, 2, .alloc 114⟩, ⟨0, 52, 3, .bar 115 0 0⟩, ⟨0, 53, 4, .regs 118⟩, ⟨0, 54, 5, .ptr⟩] := by rfl
  rw [hst]; simp only [List.cons_append, List.nil_append]
  refine ⟨n + 45, ?_⟩
  refine Go.param (pc := 0) (i := 0) (w := 4) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) ?_
  refine Go.param (pc := 1) (i := 1) (w := 4) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) ?_
  refine Go.param (pc := 2) (i := 2) (w := 4) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) ?_
  refine Go.param (pc := 3) (i := 3) (w := 8) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) ?_
  refine Go.param (pc := 4) (i := 4) (w := 8) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) ?_
  refine Go.param (pc := 5) (i := 6) (w := 8) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) ?_
  refine Go.alu (pc := 6) (ns := [2097152]) (w := 2097152) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 7) (ns := [2359296]) (w := 2359296) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 8) (ns := [2621440]) (w := 2621440) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 9) (ns := [2883584]) (w := 2883584) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 10) (ns := [3145728]) (w := 3145728) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 11) (ns := [t.1.val]) (w := t.1.val) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 12) (ns := [t.2.val]) (w := t.2.val) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 13) (ns := [t.2.val, 5]) (w := 14) (h.text t) rfl rfl rfl rfl rfl ((a_shr_div (P := 32) (by decide)).trans (by omega)) ?_
  refine Go.shfl (pc := 14) (v := 14) (f := fun _ => 14) h rfl rfl (by first | rfl | omega) (by decide) rfl (by omega) ?_
  refine Go.alu (pc := 15) (ns := [(ln t)]) (w := (ln t)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(19, (ln t)), (17, 14), (14, t.1.val), (13, 3145728), (12, 2883584), (11, 2621440), (10, 2359296), (9, 2097152), (8, (Arr.out.addr k)), (7, (k.arg 4)), (6, (k.arg 3)), (5, (SparseScores.line k)), (4, (keys k)), (3, (rows k))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 16) (ns := [14, 13]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 17) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 18) (ns := [14, 12]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 19) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.wbar (pc := 108) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 109) (ns := [14, 14]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 110) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 111) (ns := [0 + 1024]) (w := (adr 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 112) (ns := [(adr 0), 203712]) (w := (adr 203712)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 113) (ns := [512]) (w := 512) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alloc (pc := 114) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) rfl ?_
  refine Go.bar (pc := 115) (i := 0) (cnt := 0) h rfl rfl (by first | rfl | omega) rfl rfl (by decide) ?_
  refine Go.alu (pc := 116) (ns := [14, 12]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 117) (h.text t) rfl rfl rfl rfl ?_
  refine Go.regs (pc := 118) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 119) (ns := [14, 13]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(82, 1), (19, (ln t)), (17, 14), (14, t.1.val), (13, 3145728), (12, 2883584), (11, 2621440), (10, 2359296), (9, 2097152), (8, (Arr.out.addr k)), (7, (k.arg 4)), (6, (k.arg 3)), (5, (SparseScores.line k)), (4, (keys k)), (3, (rows k))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.taken (pc := 120) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 140) (ns := [14, 14]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 141) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 614) (ns := [0 + 1024]) (w := (adr 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 615) (ns := [(adr 0), 203712]) (w := (adr 203712)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 616) (ns := [(adr 203712)]) (w := (adr 203712)) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.ptr (pc := 617) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) (fun v hv => ptr_dead h v hv rfl rfl rfl rfl) fun v475 hv475 => ?_
  refine Go.alu (pc := 618) (ns := [v475, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_eq ..).trans (ind_one (by omega))) ?_
  refine Go.taken (pc := 619) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 621) (ns := [(rows k), 1]) (w := (rows k + 1)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 622) (ns := [(rows k + 1), 1]) (w := (pairs k)) (h.text t) rfl rfl rfl rfl rfl ((a_shr_div (P := 2) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 623) (ns := [t.1.val, (pairs k)]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_geu ..).trans (ind_one (by omega))) ?_
  refine Go.taken (pc := 624) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := []) trivial ?_
  exact cont

set_option maxHeartbeats 4000000 in
theorem s15e_0 (h : Setup k d) {e : Prop} [Decidable e] (hE : e) {W : Nat} (hW : W = Elected k t.1 (wp t)) (he : (if W = ln t then 1 else 0) = 1) (hw : t.2.val / 32 = 15) (hm : m = 0) (hb : pairs k ≤ t.1.val)
    (cont : Gone k d t 1846 (m + 5) [] F) :
    Gone k d t 0 m [(0, t.1.val), (1, t.2.val), (2, (ln t))] (start 15 e ++ F) := by
  obtain ⟨n, cont⟩ := cont
  have hsm := small h; have hpp := pairs_eq (k := k); have hc := h.cta t; have hptr : ptrAt = 203712 := rfl; have hln : ln t = t.2.val % 32 := rfl
  have hst : start 15 e = [⟨0, 0, 0, .shfl 14 (fun _ => 15) 0⟩, ⟨0, 50, 1, .wbar 108⟩, ⟨0, 52, 2, .bar 115 0 0⟩, ⟨0, 53, 3, .regs 118⟩, ⟨0, 54, 4, .ptr⟩, ⟨0, 55, 4, .elect 155⟩] := by rfl
  rw [hst]; simp only [List.cons_append, List.nil_append]
  refine ⟨n + 51, ?_⟩
  refine Go.param (pc := 0) (i := 0) (w := 4) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) ?_
  refine Go.param (pc := 1) (i := 1) (w := 4) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) ?_
  refine Go.param (pc := 2) (i := 2) (w := 4) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) ?_
  refine Go.param (pc := 3) (i := 3) (w := 8) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) ?_
  refine Go.param (pc := 4) (i := 4) (w := 8) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) ?_
  refine Go.param (pc := 5) (i := 6) (w := 8) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) ?_
  refine Go.alu (pc := 6) (ns := [2097152]) (w := 2097152) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 7) (ns := [2359296]) (w := 2359296) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 8) (ns := [2621440]) (w := 2621440) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 9) (ns := [2883584]) (w := 2883584) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 10) (ns := [3145728]) (w := 3145728) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 11) (ns := [t.1.val]) (w := t.1.val) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 12) (ns := [t.2.val]) (w := t.2.val) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 13) (ns := [t.2.val, 5]) (w := 15) (h.text t) rfl rfl rfl rfl rfl ((a_shr_div (P := 32) (by decide)).trans (by omega)) ?_
  refine Go.shfl (pc := 14) (v := 15) (f := fun _ => 15) h rfl rfl (by first | rfl | omega) (by decide) rfl (by omega) ?_
  refine Go.alu (pc := 15) (ns := [(ln t)]) (w := (ln t)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(19, (ln t)), (17, 15), (14, t.1.val), (13, 3145728), (12, 2883584), (11, 2621440), (10, 2359296), (9, 2097152), (8, (Arr.out.addr k)), (7, (k.arg 4)), (6, (k.arg 3)), (5, (SparseScores.line k)), (4, (keys k)), (3, (rows k))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 16) (ns := [15, 13]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 17) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 18) (ns := [15, 12]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 19) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.wbar (pc := 108) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 109) (ns := [15, 14]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 110) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.bar (pc := 115) (i := 0) (cnt := 0) h rfl rfl (by first | rfl | omega) rfl rfl (by decide) ?_
  refine Go.alu (pc := 116) (ns := [15, 12]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 117) (h.text t) rfl rfl rfl rfl ?_
  refine Go.regs (pc := 118) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 119) (ns := [15, 13]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 120) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 140) (ns := [15, 14]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 141) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 142) (ns := [15, 15]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(98, 1), (19, (ln t)), (17, 15), (14, t.1.val), (8, (Arr.out.addr k)), (7, (k.arg 4)), (6, (k.arg 3)), (5, (SparseScores.line k)), (4, (keys k)), (3, (rows k))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.taken (pc := 143) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 145) (ns := [0 + 1024]) (w := (adr 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 146) (ns := [(adr 0), 203712]) (w := (adr 203712)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 147) (ns := [(adr 203712)]) (w := (adr 203712)) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.ptr (pc := 148) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) (fun v hv => ptr_dead h v hv rfl rfl rfl rfl) fun v102 hv102 => ?_
  refine Go.alu (pc := 149) (ns := [v102, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_eq ..).trans (ind_one (by omega))) ?_
  refine Go.taken (pc := 150) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 152) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 153) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 154) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 155) (r := 107) (p := 108) (x := W) (v := 1) h rfl rfl (by first | rfl | omega) rfl hW he ?_
  refine Go.aluYes (pc := 156) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 157) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 158) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 159) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 160) (ns := [(rows k), 1]) (w := (rows k + 1)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.sel (b' := [(110, (rows k + 1)), (102, v102), (14, t.1.val), (7, (k.arg 4)), (6, (k.arg 3)), (4, (keys k)), (3, (rows k))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 161) (ns := [(rows k + 1), 1]) (w := (pairs k)) (h.text t) rfl rfl rfl rfl rfl ((a_shr_div (P := 2) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 162) (ns := [t.1.val, (pairs k)]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_geu ..).trans (ind_one (by omega))) ?_
  refine Go.taken (pc := 163) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := []) trivial ?_
  exact cont

set_option maxHeartbeats 4000000 in
theorem s0_1 (h : Setup k d) {e : Prop} [Decidable e] {w : Nat} (hw : t.2.val / 32 = w) (hw12 : w < 12) (hm : m = 0) (hb : t.1.val < pairs k)
    (cont : Gone k d t 827 (m + 4) [(649, 0), (648, 0), (647, 0), (646, (2097152 * (w % 4) + 128 * (w / 4) + 112)), (645, (2097152 * (w % 4) + 128 * (w / 4) + 96)), (644, (2097152 * (w % 4) + 128 * (w / 4) + 80)), (643, (2097152 * (w % 4) + 128 * (w / 4) + 64)), (642, (2097152 * (w % 4) + 128 * (w / 4) + 48)), (641, (2097152 * (w % 4) + 128 * (w / 4) + 32)), (640, (2097152 * (w % 4) + 128 * (w / 4) + 16)), (639, (adr (8 * (w / 4) + 203688))), (638, (2097152 * (w % 4) + 128 * (w / 4))), (636, (adr (8 * (w / 4) + 203664))), (632, (32 * w + (ln t))), (631, (rows k - 1)), (626, (k.arg 4)), (625, (k.arg 3)), (623, (pairs k)), (17, w), (14, t.1.val), (8, (Arr.out.addr k)), (5, (SparseScores.line k)), (4, (keys k))] F) :
    Gone k d t 0 m [(0, t.1.val), (1, t.2.val), (2, (ln t))] (start w e ++ F) := by
  obtain ⟨n, cont⟩ := cont
  have hsm := small h; have hpp := pairs_eq (k := k); have hc := h.cta t; have hptr : ptrAt = 203712 := rfl; have hln : ln t = t.2.val % 32 := rfl
  have h13 : (w = 13) = False := eq_false (by omega)
  have h14 : (w = 14) = False := eq_false (by omega)
  have h15 : (w = 15) = False := eq_false (by omega)
  have h12 : (12 ≤ w) = False := eq_false (by omega)
  simp only [start, h13, h14, h15, h12, or_self, ↓reduceIte, List.append_nil, List.cons_append, List.nil_append]
  refine ⟨n + 65, ?_⟩
  refine Go.param (pc := 0) (i := 0) (w := 4) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) ?_
  refine Go.param (pc := 1) (i := 1) (w := 4) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) ?_
  refine Go.param (pc := 2) (i := 2) (w := 4) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) ?_
  refine Go.param (pc := 3) (i := 3) (w := 8) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) ?_
  refine Go.param (pc := 4) (i := 4) (w := 8) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) ?_
  refine Go.param (pc := 5) (i := 6) (w := 8) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) ?_
  refine Go.alu (pc := 6) (ns := [2097152]) (w := 2097152) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 7) (ns := [2359296]) (w := 2359296) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 8) (ns := [2621440]) (w := 2621440) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 9) (ns := [2883584]) (w := 2883584) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 10) (ns := [3145728]) (w := 3145728) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 11) (ns := [t.1.val]) (w := t.1.val) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 12) (ns := [t.2.val]) (w := t.2.val) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 13) (ns := [t.2.val, 5]) (w := w) (h.text t) rfl rfl rfl rfl rfl ((a_shr_div (P := 32) (by decide)).trans (by omega)) ?_
  refine Go.shfl (pc := 14) (v := w) (f := fun _ => w) h rfl rfl (by first | rfl | omega) (by decide) rfl (by omega) ?_
  refine Go.alu (pc := 15) (ns := [(ln t)]) (w := (ln t)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(19, (ln t)), (17, w), (14, t.1.val), (13, 3145728), (12, 2883584), (11, 2621440), (10, 2359296), (9, 2097152), (8, (Arr.out.addr k)), (7, (k.arg 4)), (6, (k.arg 3)), (5, (SparseScores.line k)), (4, (keys k)), (3, (rows k))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 16) (ns := [w, 13]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_eq ..).trans (ind_zero (by omega))) ?_
  refine Go.past (pc := 17) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 18) (ns := [w, 12]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.taken (pc := 19) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.wbar (pc := 108) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 109) (ns := [w, 14]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.taken (pc := 110) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.bar (pc := 115) (i := 0) (cnt := 0) h rfl rfl (by first | rfl | omega) rfl rfl (by decide) ?_
  refine Go.alu (pc := 116) (ns := [w, 12]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_ltu ..).trans (ind_one (by omega))) ?_
  refine Go.taken (pc := 117) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 119) (ns := [w, 13]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_gts ..).trans (ind_zero (by rw [toInt_small (by omega), toInt_small (by omega)]; omega))) ?_
  refine Go.past (pc := 120) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 121) (ns := [w, 12]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_eq ..).trans (ind_zero (by omega))) ?_
  refine Go.past (pc := 122) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 123) (ns := [w, 13]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_eq ..).trans (ind_zero (by omega))) ?_
  refine Go.past (pc := 124) (h.text t) rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(19, (ln t)), (17, w), (14, t.1.val), (8, (Arr.out.addr k)), (7, (k.arg 4)), (6, (k.arg 3)), (5, (SparseScores.line k)), (4, (keys k)), (3, (rows k))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.jump (pc := 125) (h.text t) rfl rfl ?_
  refine Go.alu (pc := 795) (ns := [w, 11]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_gtu ..).trans (ind_zero (by omega))) ?_
  refine Go.past (pc := 796) (h.text t) rfl rfl rfl rfl ?_
  refine Go.regs (pc := 797) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 798) (ns := [(rows k), 1]) (w := (rows k + 1)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 799) (ns := [(rows k + 1), 1]) (w := (pairs k)) (h.text t) rfl rfl rfl rfl rfl ((a_shr_div (P := 2) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 800) (ns := [t.1.val, (pairs k)]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_geu ..).trans (ind_zero (by omega))) ?_
  refine Go.past (pc := 801) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 802) (ns := [(k.arg 3)]) (w := (k.arg 3)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 803) (ns := [(k.arg 4)]) (w := (k.arg 4)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 804) (ns := [w, 21]) (w := (2097152 * w)) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 2097152) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 805) (ns := [(2097152 * w), 6291456]) (w := (2097152 * (w % 4))) (h.text t) rfl rfl rfl rfl rfl (warpBits w (by omega)) ?_
  refine Go.alu (pc := 806) (ns := [w, 5]) (w := (32 * w)) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 32) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 807) (ns := [w, 2]) (w := (w / 4)) (h.text t) rfl rfl rfl rfl rfl ((a_shr_div (P := 4) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 808) (ns := [(rows k), 4294967295]) (w := (rows k - 1)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 809) (ns := [(32 * w), (ln t)]) (w := (32 * w + (ln t))) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.sel (b' := [(632, (32 * w + (ln t))), (631, (rows k - 1)), (630, (w / 4)), (628, (2097152 * (w % 4))), (626, (k.arg 4)), (625, (k.arg 3)), (623, (pairs k)), (17, w), (14, t.1.val), (8, (Arr.out.addr k)), (5, (SparseScores.line k)), (4, (keys k))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 810) (ns := [(w / 4), 3]) (w := (8 * (w / 4))) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 811) (ns := [0 + 1024]) (w := (adr 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 812) (ns := [(adr 0), (8 * (w / 4))]) (w := (adr (8 * (w / 4)))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 813) (ns := [(adr (8 * (w / 4))), 203664]) (w := (adr (8 * (w / 4) + 203664))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 814) (ns := [(w / 4), 7]) (w := (128 * (w / 4))) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 128) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 815) (ns := [(2097152 * (w % 4)), (128 * (w / 4))]) (w := (2097152 * (w % 4) + 128 * (w / 4))) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 816) (ns := [(adr (8 * (w / 4))), 203688]) (w := (adr (8 * (w / 4) + 203688))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 817) (ns := [(2097152 * (w % 4) + 128 * (w / 4)), 16]) (w := (2097152 * (w % 4) + 128 * (w / 4) + 16)) (h.text t) rfl rfl rfl rfl rfl ((a_orLow (n := 7) (z := 16384 * (w % 4) + w / 4) (by omega) (by decide) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 818) (ns := [(2097152 * (w % 4) + 128 * (w / 4)), 32]) (w := (2097152 * (w % 4) + 128 * (w / 4) + 32)) (h.text t) rfl rfl rfl rfl rfl ((a_orLow (n := 7) (z := 16384 * (w % 4) + w / 4) (by omega) (by decide) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 819) (ns := [(2097152 * (w % 4) + 128 * (w / 4)), 48]) (w := (2097152 * (w % 4) + 128 * (w / 4) + 48)) (h.text t) rfl rfl rfl rfl rfl ((a_orLow (n := 7) (z := 16384 * (w % 4) + w / 4) (by omega) (by decide) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 820) (ns := [(2097152 * (w % 4) + 128 * (w / 4)), 64]) (w := (2097152 * (w % 4) + 128 * (w / 4) + 64)) (h.text t) rfl rfl rfl rfl rfl ((a_orLow (n := 7) (z := 16384 * (w % 4) + w / 4) (by omega) (by decide) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 821) (ns := [(2097152 * (w % 4) + 128 * (w / 4)), 80]) (w := (2097152 * (w % 4) + 128 * (w / 4) + 80)) (h.text t) rfl rfl rfl rfl rfl ((a_orLow (n := 7) (z := 16384 * (w % 4) + w / 4) (by omega) (by decide) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 822) (ns := [(2097152 * (w % 4) + 128 * (w / 4)), 96]) (w := (2097152 * (w % 4) + 128 * (w / 4) + 96)) (h.text t) rfl rfl rfl rfl rfl ((a_orLow (n := 7) (z := 16384 * (w % 4) + w / 4) (by omega) (by decide) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 823) (ns := [(2097152 * (w % 4) + 128 * (w / 4)), 112]) (w := (2097152 * (w % 4) + 128 * (w / 4) + 112)) (h.text t) rfl rfl rfl rfl rfl ((a_orLow (n := 7) (z := 16384 * (w % 4) + w / 4) (by omega) (by decide) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 824) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 825) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(648, 0), (647, 0), (646, (2097152 * (w % 4) + 128 * (w / 4) + 112)), (645, (2097152 * (w % 4) + 128 * (w / 4) + 96)), (644, (2097152 * (w % 4) + 128 * (w / 4) + 80)), (643, (2097152 * (w % 4) + 128 * (w / 4) + 64)), (642, (2097152 * (w % 4) + 128 * (w / 4) + 48)), (641, (2097152 * (w % 4) + 128 * (w / 4) + 32)), (640, (2097152 * (w % 4) + 128 * (w / 4) + 16)), (639, (adr (8 * (w / 4) + 203688))), (638, (2097152 * (w % 4) + 128 * (w / 4))), (636, (adr (8 * (w / 4) + 203664))), (632, (32 * w + (ln t))), (631, (rows k - 1)), (626, (k.arg 4)), (625, (k.arg 3)), (623, (pairs k)), (17, w), (14, t.1.val), (8, (Arr.out.addr k)), (5, (SparseScores.line k)), (4, (keys k))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 826) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(649, 0), (648, 0), (647, 0), (646, (2097152 * (w % 4) + 128 * (w / 4) + 112)), (645, (2097152 * (w % 4) + 128 * (w / 4) + 96)), (644, (2097152 * (w % 4) + 128 * (w / 4) + 80)), (643, (2097152 * (w % 4) + 128 * (w / 4) + 64)), (642, (2097152 * (w % 4) + 128 * (w / 4) + 48)), (641, (2097152 * (w % 4) + 128 * (w / 4) + 32)), (640, (2097152 * (w % 4) + 128 * (w / 4) + 16)), (639, (adr (8 * (w / 4) + 203688))), (638, (2097152 * (w % 4) + 128 * (w / 4))), (636, (adr (8 * (w / 4) + 203664))), (632, (32 * w + (ln t))), (631, (rows k - 1)), (626, (k.arg 4)), (625, (k.arg 3)), (623, (pairs k)), (17, w), (14, t.1.val), (8, (Arr.out.addr k)), (5, (SparseScores.line k)), (4, (keys k))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

set_option maxHeartbeats 4000000 in
theorem s12_1 (h : Setup k d) {e : Prop} [Decidable e] (hw : t.2.val / 32 = 12) (hm : m = 0) (hb : t.1.val < pairs k)
    (cont : Gone k d t 404 (m + 4) [(305, 0), (304, 0), (303, 0), (302, 0), (301, 4398049394688), (297, 4398049656832), (293, 4398048608256), (289, 4398048870400), (285, (rows k - 1)), (284, (k.arg 4)), (283, (k.arg 3)), (281, (pairs k)), (14, t.1.val), (4, (keys k))] F) :
    Gone k d t 0 m [(0, t.1.val), (1, t.2.val), (2, (ln t))] (start 12 e ++ F) := by
  obtain ⟨n, cont⟩ := cont
  have hsm := small h; have hpp := pairs_eq (k := k); have hc := h.cta t; have hptr : ptrAt = 203712 := rfl; have hln : ln t = t.2.val % 32 := rfl
  have hst : start 12 e = [⟨0, 0, 0, .shfl 14 (fun _ => 12) 0⟩, ⟨0, 50, 1, .wbar 108⟩, ⟨0, 52, 2, .bar 115 0 0⟩, ⟨0, 53, 3, .regs 118⟩] := by rfl
  rw [hst]; simp only [List.cons_append, List.nil_append]
  refine ⟨n + 85, ?_⟩
  refine Go.param (pc := 0) (i := 0) (w := 4) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) ?_
  refine Go.param (pc := 1) (i := 1) (w := 4) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) ?_
  refine Go.param (pc := 2) (i := 2) (w := 4) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) ?_
  refine Go.param (pc := 3) (i := 3) (w := 8) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) ?_
  refine Go.param (pc := 4) (i := 4) (w := 8) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) ?_
  refine Go.param (pc := 5) (i := 6) (w := 8) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) ?_
  refine Go.alu (pc := 6) (ns := [2097152]) (w := 2097152) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 7) (ns := [2359296]) (w := 2359296) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 8) (ns := [2621440]) (w := 2621440) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 9) (ns := [2883584]) (w := 2883584) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 10) (ns := [3145728]) (w := 3145728) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 11) (ns := [t.1.val]) (w := t.1.val) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 12) (ns := [t.2.val]) (w := t.2.val) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 13) (ns := [t.2.val, 5]) (w := 12) (h.text t) rfl rfl rfl rfl rfl ((a_shr_div (P := 32) (by decide)).trans (by omega)) ?_
  refine Go.shfl (pc := 14) (v := 12) (f := fun _ => 12) h rfl rfl (by first | rfl | omega) (by decide) rfl (by omega) ?_
  refine Go.alu (pc := 15) (ns := [(ln t)]) (w := (ln t)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(19, (ln t)), (17, 12), (14, t.1.val), (13, 3145728), (12, 2883584), (11, 2621440), (10, 2359296), (9, 2097152), (8, (Arr.out.addr k)), (7, (k.arg 4)), (6, (k.arg 3)), (5, (SparseScores.line k)), (4, (keys k)), (3, (rows k))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 16) (ns := [12, 13]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 17) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 18) (ns := [12, 12]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 19) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 20) (ns := [2097152, 0]) (w := 2097152) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 21) (ns := [2097152, 16777216]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 22) (ns := [2097152, 4398046511104]) (w := 4398048608256) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 23) (ns := [4398048608256, 18446744073709551615, 1]) (w := 4398048608256) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.prefetch (pc := 24) (v := 4398048608256) h rfl rfl (dV rfl (by decide) rfl) rfl ?_
  refine Go.alu (pc := 25) (ns := [2359296, 0]) (w := 2359296) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 26) (ns := [2359296, 16777216]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 27) (ns := [2359296, 4398046511104]) (w := 4398048870400) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 28) (ns := [4398048870400, 18446744073709551615, 1]) (w := 4398048870400) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.prefetch (pc := 29) (v := 4398048870400) h rfl rfl (dV rfl (by decide) rfl) rfl ?_
  refine Go.alu (pc := 30) (ns := [3145728, 0]) (w := 3145728) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 31) (ns := [3145728, 16777216]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(31, 1), (30, 3145728), (19, (ln t)), (17, 12), (14, t.1.val), (13, 3145728), (12, 2883584), (11, 2621440), (10, 2359296), (9, 2097152), (8, (Arr.out.addr k)), (7, (k.arg 4)), (6, (k.arg 3)), (5, (SparseScores.line k)), (4, (keys k)), (3, (rows k))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 32) (ns := [3145728, 4398046511104]) (w := 4398049656832) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 33) (ns := [4398049656832, 18446744073709551615, 1]) (w := 4398049656832) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.prefetch (pc := 34) (v := 4398049656832) h rfl rfl (dV rfl (by decide) rfl) rfl ?_
  refine Go.alu (pc := 35) (ns := [2621440, 0]) (w := 2621440) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 36) (ns := [2621440, 16777216]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 37) (ns := [2621440, 4398046511104]) (w := 4398049132544) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 38) (ns := [4398049132544, 18446744073709551615, 1]) (w := 4398049132544) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.prefetch (pc := 39) (v := 4398049132544) h rfl rfl (dV rfl (by decide) rfl) rfl ?_
  refine Go.alu (pc := 40) (ns := [2883584, 0]) (w := 2883584) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 41) (ns := [2883584, 16777216]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 42) (ns := [2883584, 4398046511104]) (w := 4398049394688) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 43) (ns := [4398049394688, 18446744073709551615, 1]) (w := 4398049394688) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.prefetch (pc := 44) (v := 4398049394688) h rfl rfl (dV rfl (by decide) rfl) rfl ?_
  refine Go.jump (pc := 45) (h.text t) rfl rfl ?_
  refine Go.wbar (pc := 108) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 109) (ns := [12, 14]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(77, 1), (19, (ln t)), (17, 12), (14, t.1.val), (13, 3145728), (12, 2883584), (11, 2621440), (10, 2359296), (9, 2097152), (8, (Arr.out.addr k)), (7, (k.arg 4)), (6, (k.arg 3)), (5, (SparseScores.line k)), (4, (keys k)), (3, (rows k))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.taken (pc := 110) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.bar (pc := 115) (i := 0) (cnt := 0) h rfl rfl (by first | rfl | omega) rfl rfl (by decide) ?_
  refine Go.alu (pc := 116) (ns := [12, 12]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 117) (h.text t) rfl rfl rfl rfl ?_
  refine Go.regs (pc := 118) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 119) (ns := [12, 13]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 120) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 121) (ns := [12, 12]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 122) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 368) (ns := [(rows k), 1]) (w := (rows k + 1)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 369) (ns := [(rows k + 1), 1]) (w := (pairs k)) (h.text t) rfl rfl rfl rfl rfl ((a_shr_div (P := 2) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 370) (ns := [t.1.val, (pairs k)]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_geu ..).trans (ind_zero (by omega))) ?_
  refine Go.past (pc := 371) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 372) (ns := [(k.arg 3)]) (w := (k.arg 3)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 373) (ns := [(k.arg 4)]) (w := (k.arg 4)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 374) (ns := [(rows k), 4294967295]) (w := (rows k - 1)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.sel (b' := [(285, (rows k - 1)), (284, (k.arg 4)), (283, (k.arg 3)), (281, (pairs k)), (14, t.1.val), (13, 3145728), (12, 2883584), (10, 2359296), (9, 2097152), (4, (keys k))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 375) (ns := [2359296, 0]) (w := 2359296) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 376) (ns := [2359296, 16777216]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 377) (ns := [2359296, 4398046511104]) (w := 4398048870400) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 378) (ns := [4398048870400, 18446744073709551615, 1]) (w := 4398048870400) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 379) (ns := [2097152, 0]) (w := 2097152) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 380) (ns := [2097152, 16777216]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 381) (ns := [2097152, 4398046511104]) (w := 4398048608256) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 382) (ns := [4398048608256, 18446744073709551615, 1]) (w := 4398048608256) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 383) (ns := [3145728, 0]) (w := 3145728) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 384) (ns := [3145728, 16777216]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 385) (ns := [3145728, 4398046511104]) (w := 4398049656832) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 386) (ns := [4398049656832, 18446744073709551615, 1]) (w := 4398049656832) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 387) (ns := [2883584, 0]) (w := 2883584) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 388) (ns := [2883584, 16777216]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 389) (ns := [2883584, 4398046511104]) (w := 4398049394688) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 390) (ns := [4398049394688, 18446744073709551615, 1]) (w := 4398049394688) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(301, 4398049394688), (297, 4398049656832), (293, 4398048608256), (289, 4398048870400), (285, (rows k - 1)), (284, (k.arg 4)), (283, (k.arg 3)), (281, (pairs k)), (14, t.1.val), (4, (keys k))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 391) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 392) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 393) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 394) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.jump (pc := 395) (h.text t) rfl rfl ?_
  refine Go.sel (b' := [(305, 0), (304, 0), (303, 0), (302, 0), (301, 4398049394688), (297, 4398049656832), (293, 4398048608256), (289, 4398048870400), (285, (rows k - 1)), (284, (k.arg 4)), (283, (k.arg 3)), (281, (pairs k)), (14, t.1.val), (4, (keys k))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

set_option maxHeartbeats 4000000 in
theorem s13e_1 (h : Setup k d) {e : Prop} [Decidable e] (hE : e) {W : Nat} (hW : W = Elected k t.1 (wp t)) (he : (if W = ln t then 1 else 0) = 1) (hw : t.2.val / 32 = 13) (hm : m = 0) (hb : t.1.val < pairs k)
    (cont : Gone k d t 533 (m + 5) [(96, 0), (95, 0), (94, 4398049132544), (90, (rows k - 1)), (89, (k.arg 4)), (88, (k.arg 3)), (86, (pairs k)), (14, t.1.val), (4, (keys k))] F) :
    Gone k d t 0 m [(0, t.1.val), (1, t.2.val), (2, (ln t))] (start 13 e ++ F) := by
  obtain ⟨n, cont⟩ := cont
  have hsm := small h; have hpp := pairs_eq (k := k); have hc := h.cta t; have hptr : ptrAt = 203712 := rfl; have hln : ln t = t.2.val % 32 := rfl
  have hst : start 13 e = [⟨0, 0, 0, .shfl 14 (fun _ => 13) 0⟩, ⟨0, 1, 1, .elect 49⟩, ⟨0, 4, 2, .init 203520 2⟩, ⟨0, 5, 2, .init 203544 1⟩, ⟨0, 6, 2, .init 203568 416⟩, ⟨0, 7, 2, .init 203528 2⟩, ⟨0, 8, 2, .init 203552 1⟩, ⟨0, 9, 2, .init 203576 416⟩, ⟨0, 10, 2, .init 203536 2⟩, ⟨0, 11, 2, .init 203560 1⟩, ⟨0, 12, 2, .init 203584 416⟩, ⟨0, 13, 2, .init 203592 2⟩, ⟨0, 14, 2, .init 203616 1⟩, ⟨0, 15, 2, .init 203640 1⟩, ⟨0, 16, 2, .init 203600 2⟩, ⟨0, 17, 2, .init 203624 1⟩, ⟨0, 18, 2, .init 203648 1⟩, ⟨0, 19, 2, .init 203608 2⟩, ⟨0, 20, 2, .init 203632 1⟩, ⟨0, 21, 2, .init 203656 1⟩, ⟨0, 22, 2, .init 203664 1⟩, ⟨0, 23, 2, .init 203688 128⟩, ⟨0, 24, 2, .init 203672 1⟩, ⟨0, 25, 2, .init 203696 128⟩, ⟨0, 26, 2, .init 203680 1⟩, ⟨0, 27, 2, .init 203704 128⟩, ⟨0, 40, 2, .fence (.restricted .mbarInit)⟩, ⟨0, 50, 2, .wbar 108⟩, ⟨0, 52, 3, .bar 115 0 0⟩, ⟨0, 53, 4, .regs 118⟩] := by unfold start only; simp only [hE, ↓reduceIte]; rfl
  rw [hst]; simp only [List.cons_append, List.nil_append]
  refine ⟨n + 107, ?_⟩
  refine Go.param (pc := 0) (i := 0) (w := 4) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) ?_
  refine Go.param (pc := 1) (i := 1) (w := 4) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) ?_
  refine Go.param (pc := 2) (i := 2) (w := 4) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) ?_
  refine Go.param (pc := 3) (i := 3) (w := 8) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) ?_
  refine Go.param (pc := 4) (i := 4) (w := 8) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) ?_
  refine Go.param (pc := 5) (i := 6) (w := 8) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) ?_
  refine Go.alu (pc := 6) (ns := [2097152]) (w := 2097152) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 7) (ns := [2359296]) (w := 2359296) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 8) (ns := [2621440]) (w := 2621440) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 9) (ns := [2883584]) (w := 2883584) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 10) (ns := [3145728]) (w := 3145728) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 11) (ns := [t.1.val]) (w := t.1.val) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 12) (ns := [t.2.val]) (w := t.2.val) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 13) (ns := [t.2.val, 5]) (w := 13) (h.text t) rfl rfl rfl rfl rfl ((a_shr_div (P := 32) (by decide)).trans (by omega)) ?_
  refine Go.shfl (pc := 14) (v := 13) (f := fun _ => 13) h rfl rfl (by first | rfl | omega) (by decide) rfl (by omega) ?_
  refine Go.alu (pc := 15) (ns := [(ln t)]) (w := (ln t)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(19, (ln t)), (17, 13), (14, t.1.val), (13, 3145728), (12, 2883584), (11, 2621440), (10, 2359296), (9, 2097152), (8, (Arr.out.addr k)), (7, (k.arg 4)), (6, (k.arg 3)), (5, (SparseScores.line k)), (4, (keys k)), (3, (rows k))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 16) (ns := [13, 13]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 17) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 46) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 47) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 48) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 49) (r := 45) (p := 46) (x := W) (v := 1) h rfl rfl (by first | rfl | omega) rfl hW he ?_
  refine Go.aluYes (pc := 50) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 51) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 52) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 53) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 54) (ns := [0 + 1024]) (w := (adr 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 55) (ns := [(adr 0), 203520]) (w := (adr 203520)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 56) (ns := [2]) (w := 2) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.init (pc := 57) (o := 203520) (cnt := 2) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) rfl (by unfold smBytes; omega) (by decide) rfl rfl ?_
  refine Go.alu (pc := 58) (ns := [(adr 0), 203544]) (w := (adr 203544)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 59) (ns := [1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(52, 1), (51, (adr 203544)), (50, 2), (48, (adr 0)), (19, (ln t)), (17, 13), (14, t.1.val), (13, 3145728), (12, 2883584), (11, 2621440), (10, 2359296), (9, 2097152), (8, (Arr.out.addr k)), (7, (k.arg 4)), (6, (k.arg 3)), (5, (SparseScores.line k)), (4, (keys k)), (3, (rows k))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.init (pc := 60) (o := 203544) (cnt := 1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) rfl (by unfold smBytes; omega) (by decide) rfl rfl ?_
  refine Go.alu (pc := 61) (ns := [(adr 0), 203568]) (w := (adr 203568)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 62) (ns := [416]) (w := 416) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.init (pc := 63) (o := 203568) (cnt := 416) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) rfl (by unfold smBytes; omega) (by decide) rfl rfl ?_
  refine Go.alu (pc := 64) (ns := [(adr 0), 203528]) (w := (adr 203528)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.init (pc := 65) (o := 203528) (cnt := 2) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) rfl (by unfold smBytes; omega) (by decide) rfl rfl ?_
  refine Go.alu (pc := 66) (ns := [(adr 0), 203552]) (w := (adr 203552)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.init (pc := 67) (o := 203552) (cnt := 1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) rfl (by unfold smBytes; omega) (by decide) rfl rfl ?_
  refine Go.alu (pc := 68) (ns := [(adr 0), 203576]) (w := (adr 203576)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.init (pc := 69) (o := 203576) (cnt := 416) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) rfl (by unfold smBytes; omega) (by decide) rfl rfl ?_
  refine Go.alu (pc := 70) (ns := [(adr 0), 203536]) (w := (adr 203536)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.init (pc := 71) (o := 203536) (cnt := 2) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) rfl (by unfold smBytes; omega) (by decide) rfl rfl ?_
  refine Go.alu (pc := 72) (ns := [(adr 0), 203560]) (w := (adr 203560)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.init (pc := 73) (o := 203560) (cnt := 1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) rfl (by unfold smBytes; omega) (by decide) rfl rfl ?_
  refine Go.alu (pc := 74) (ns := [(adr 0), 203584]) (w := (adr 203584)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.init (pc := 75) (o := 203584) (cnt := 416) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) rfl (by unfold smBytes; omega) (by decide) rfl rfl ?_
  refine Go.sel (b' := [(52, 1), (50, 2), (48, (adr 0)), (19, (ln t)), (17, 13), (14, t.1.val), (13, 3145728), (12, 2883584), (11, 2621440), (10, 2359296), (9, 2097152), (8, (Arr.out.addr k)), (7, (k.arg 4)), (6, (k.arg 3)), (5, (SparseScores.line k)), (4, (keys k)), (3, (rows k))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 76) (ns := [(adr 0), 203592]) (w := (adr 203592)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.init (pc := 77) (o := 203592) (cnt := 2) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) rfl (by unfold smBytes; omega) (by decide) rfl rfl ?_
  refine Go.alu (pc := 78) (ns := [(adr 0), 203616]) (w := (adr 203616)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.init (pc := 79) (o := 203616) (cnt := 1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) rfl (by unfold smBytes; omega) (by decide) rfl rfl ?_
  refine Go.alu (pc := 80) (ns := [(adr 0), 203640]) (w := (adr 203640)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.init (pc := 81) (o := 203640) (cnt := 1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) rfl (by unfold smBytes; omega) (by decide) rfl rfl ?_
  refine Go.alu (pc := 82) (ns := [(adr 0), 203600]) (w := (adr 203600)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.init (pc := 83) (o := 203600) (cnt := 2) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) rfl (by unfold smBytes; omega) (by decide) rfl rfl ?_
  refine Go.alu (pc := 84) (ns := [(adr 0), 203624]) (w := (adr 203624)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.init (pc := 85) (o := 203624) (cnt := 1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) rfl (by unfold smBytes; omega) (by decide) rfl rfl ?_
  refine Go.alu (pc := 86) (ns := [(adr 0), 203648]) (w := (adr 203648)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.init (pc := 87) (o := 203648) (cnt := 1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) rfl (by unfold smBytes; omega) (by decide) rfl rfl ?_
  refine Go.alu (pc := 88) (ns := [(adr 0), 203608]) (w := (adr 203608)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.init (pc := 89) (o := 203608) (cnt := 2) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) rfl (by unfold smBytes; omega) (by decide) rfl rfl ?_
  refine Go.alu (pc := 90) (ns := [(adr 0), 203632]) (w := (adr 203632)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.init (pc := 91) (o := 203632) (cnt := 1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) rfl (by unfold smBytes; omega) (by decide) rfl rfl ?_
  refine Go.sel (b' := [(52, 1), (48, (adr 0)), (19, (ln t)), (17, 13), (14, t.1.val), (13, 3145728), (12, 2883584), (11, 2621440), (10, 2359296), (9, 2097152), (8, (Arr.out.addr k)), (7, (k.arg 4)), (6, (k.arg 3)), (5, (SparseScores.line k)), (4, (keys k)), (3, (rows k))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 92) (ns := [(adr 0), 203656]) (w := (adr 203656)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.init (pc := 93) (o := 203656) (cnt := 1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) rfl (by unfold smBytes; omega) (by decide) rfl rfl ?_
  refine Go.alu (pc := 94) (ns := [(adr 0), 203664]) (w := (adr 203664)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.init (pc := 95) (o := 203664) (cnt := 1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) rfl (by unfold smBytes; omega) (by decide) rfl rfl ?_
  refine Go.alu (pc := 96) (ns := [(adr 0), 203688]) (w := (adr 203688)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 97) (ns := [128]) (w := 128) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.init (pc := 98) (o := 203688) (cnt := 128) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) rfl (by unfold smBytes; omega) (by decide) rfl rfl ?_
  refine Go.alu (pc := 99) (ns := [(adr 0), 203672]) (w := (adr 203672)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.init (pc := 100) (o := 203672) (cnt := 1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) rfl (by unfold smBytes; omega) (by decide) rfl rfl ?_
  refine Go.alu (pc := 101) (ns := [(adr 0), 203696]) (w := (adr 203696)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.init (pc := 102) (o := 203696) (cnt := 128) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) rfl (by unfold smBytes; omega) (by decide) rfl rfl ?_
  refine Go.alu (pc := 103) (ns := [(adr 0), 203680]) (w := (adr 203680)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.init (pc := 104) (o := 203680) (cnt := 1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) rfl (by unfold smBytes; omega) (by decide) rfl rfl ?_
  refine Go.alu (pc := 105) (ns := [(adr 0), 203704]) (w := (adr 203704)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.init (pc := 106) (o := 203704) (cnt := 128) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) rfl (by unfold smBytes; omega) (by decide) rfl rfl ?_
  refine Go.fence (pc := 107) h rfl rfl (by first | rfl | omega) ?_
  refine Go.sel (b' := [(19, (ln t)), (17, 13), (14, t.1.val), (13, 3145728), (12, 2883584), (11, 2621440), (10, 2359296), (9, 2097152), (8, (Arr.out.addr k)), (7, (k.arg 4)), (6, (k.arg 3)), (5, (SparseScores.line k)), (4, (keys k)), (3, (rows k))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.wbar (pc := 108) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 109) (ns := [13, 14]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 110) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.bar (pc := 115) (i := 0) (cnt := 0) h rfl rfl (by first | rfl | omega) rfl rfl (by decide) ?_
  refine Go.alu (pc := 116) (ns := [13, 12]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 117) (h.text t) rfl rfl rfl rfl ?_
  refine Go.regs (pc := 118) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 119) (ns := [13, 13]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 120) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 121) (ns := [13, 12]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 122) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 123) (ns := [13, 13]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 124) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 126) (ns := [(rows k), 1]) (w := (rows k + 1)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 127) (ns := [(rows k + 1), 1]) (w := (pairs k)) (h.text t) rfl rfl rfl rfl rfl ((a_shr_div (P := 2) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 128) (ns := [t.1.val, (pairs k)]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_geu ..).trans (ind_zero (by omega))) ?_
  refine Go.sel (b' := [(87, 0), (86, (pairs k)), (14, t.1.val), (11, 2621440), (7, (k.arg 4)), (6, (k.arg 3)), (4, (keys k)), (3, (rows k))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.past (pc := 129) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 130) (ns := [(k.arg 3)]) (w := (k.arg 3)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 131) (ns := [(k.arg 4)]) (w := (k.arg 4)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 132) (ns := [(rows k), 4294967295]) (w := (rows k - 1)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 133) (ns := [2621440, 0]) (w := 2621440) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 134) (ns := [2621440, 16777216]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 135) (ns := [2621440, 4398046511104]) (w := 4398049132544) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 136) (ns := [4398049132544, 18446744073709551615, 1]) (w := 4398049132544) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 137) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 138) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.jump (pc := 139) (h.text t) rfl rfl ?_
  refine Go.sel (b' := [(96, 0), (95, 0), (94, 4398049132544), (90, (rows k - 1)), (89, (k.arg 4)), (88, (k.arg 3)), (86, (pairs k)), (14, t.1.val), (4, (keys k))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

set_option maxHeartbeats 4000000 in
theorem s13n_1 (h : Setup k d) {e : Prop} [Decidable e] (hE : ¬e) {W : Nat} (hW : W = Elected k t.1 (wp t)) (he : (if W = ln t then 1 else 0) = 0) (hw : t.2.val / 32 = 13) (hm : m = 0) (hb : t.1.val < pairs k)
    (cont : Gone k d t 533 (m + 5) [(96, 0), (95, 0), (94, 4398049132544), (90, (rows k - 1)), (89, (k.arg 4)), (88, (k.arg 3)), (86, (pairs k)), (14, t.1.val), (4, (keys k))] F) :
    Gone k d t 0 m [(0, t.1.val), (1, t.2.val), (2, (ln t))] (start 13 e ++ F) := by
  obtain ⟨n, cont⟩ := cont
  have hsm := small h; have hpp := pairs_eq (k := k); have hc := h.cta t; have hptr : ptrAt = 203712 := rfl; have hln : ln t = t.2.val % 32 := rfl
  have hst : start 13 e = [⟨0, 0, 0, .shfl 14 (fun _ => 13) 0⟩, ⟨0, 1, 1, .elect 49⟩, ⟨0, 50, 2, .wbar 108⟩, ⟨0, 52, 3, .bar 115 0 0⟩, ⟨0, 53, 4, .regs 118⟩] := by unfold start only; simp only [hE, ↓reduceIte]; rfl
  rw [hst]; simp only [List.cons_append, List.nil_append]
  refine ⟨n + 53, ?_⟩
  refine Go.param (pc := 0) (i := 0) (w := 4) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) ?_
  refine Go.param (pc := 1) (i := 1) (w := 4) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) ?_
  refine Go.param (pc := 2) (i := 2) (w := 4) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) ?_
  refine Go.param (pc := 3) (i := 3) (w := 8) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) ?_
  refine Go.param (pc := 4) (i := 4) (w := 8) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) ?_
  refine Go.param (pc := 5) (i := 6) (w := 8) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) ?_
  refine Go.alu (pc := 6) (ns := [2097152]) (w := 2097152) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 7) (ns := [2359296]) (w := 2359296) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 8) (ns := [2621440]) (w := 2621440) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 9) (ns := [2883584]) (w := 2883584) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 10) (ns := [3145728]) (w := 3145728) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 11) (ns := [t.1.val]) (w := t.1.val) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 12) (ns := [t.2.val]) (w := t.2.val) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 13) (ns := [t.2.val, 5]) (w := 13) (h.text t) rfl rfl rfl rfl rfl ((a_shr_div (P := 32) (by decide)).trans (by omega)) ?_
  refine Go.shfl (pc := 14) (v := 13) (f := fun _ => 13) h rfl rfl (by first | rfl | omega) (by decide) rfl (by omega) ?_
  refine Go.alu (pc := 15) (ns := [(ln t)]) (w := (ln t)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(19, (ln t)), (17, 13), (14, t.1.val), (13, 3145728), (12, 2883584), (11, 2621440), (10, 2359296), (9, 2097152), (8, (Arr.out.addr k)), (7, (k.arg 4)), (6, (k.arg 3)), (5, (SparseScores.line k)), (4, (keys k)), (3, (rows k))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 16) (ns := [13, 13]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 17) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 46) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 47) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 48) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 49) (r := 45) (p := 46) (x := W) (v := 0) h rfl rfl (by first | rfl | omega) rfl hW he ?_
  refine Go.aluNo (pc := 50) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 51) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 52) (ns := [0, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 53) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.wbar (pc := 108) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 109) (ns := [13, 14]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 110) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.bar (pc := 115) (i := 0) (cnt := 0) h rfl rfl (by first | rfl | omega) rfl rfl (by decide) ?_
  refine Go.alu (pc := 116) (ns := [13, 12]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 117) (h.text t) rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(19, (ln t)), (17, 13), (14, t.1.val), (13, 3145728), (12, 2883584), (11, 2621440), (10, 2359296), (9, 2097152), (8, (Arr.out.addr k)), (7, (k.arg 4)), (6, (k.arg 3)), (5, (SparseScores.line k)), (4, (keys k)), (3, (rows k))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.regs (pc := 118) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 119) (ns := [13, 13]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 120) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 121) (ns := [13, 12]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 122) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 123) (ns := [13, 13]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 124) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 126) (ns := [(rows k), 1]) (w := (rows k + 1)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 127) (ns := [(rows k + 1), 1]) (w := (pairs k)) (h.text t) rfl rfl rfl rfl rfl ((a_shr_div (P := 2) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 128) (ns := [t.1.val, (pairs k)]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_geu ..).trans (ind_zero (by omega))) ?_
  refine Go.past (pc := 129) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 130) (ns := [(k.arg 3)]) (w := (k.arg 3)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 131) (ns := [(k.arg 4)]) (w := (k.arg 4)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 132) (ns := [(rows k), 4294967295]) (w := (rows k - 1)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 133) (ns := [2621440, 0]) (w := 2621440) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 134) (ns := [2621440, 16777216]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(92, 1), (91, 2621440), (90, (rows k - 1)), (89, (k.arg 4)), (88, (k.arg 3)), (86, (pairs k)), (14, t.1.val), (4, (keys k))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 135) (ns := [2621440, 4398046511104]) (w := 4398049132544) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 136) (ns := [4398049132544, 18446744073709551615, 1]) (w := 4398049132544) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 137) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 138) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.jump (pc := 139) (h.text t) rfl rfl ?_
  refine Go.sel (b' := [(96, 0), (95, 0), (94, 4398049132544), (90, (rows k - 1)), (89, (k.arg 4)), (88, (k.arg 3)), (86, (pairs k)), (14, t.1.val), (4, (keys k))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

set_option maxHeartbeats 4000000 in
theorem s14_1 (h : Setup k d) {e : Prop} [Decidable e] (hw : t.2.val / 32 = 14) (hm : m = 0) (hb : t.1.val < pairs k)
    (cont : Gone k d t 642 (m + 5) [(487, 0), (486, 0), (485, 0), (484, 0), (483, (16 * (ln t))), (482, (rows k - 1)), (481, (k.arg 4)), (480, (k.arg 3)), (478, (pairs k)), (19, (ln t)), (14, t.1.val), (4, (keys k))] F) :
    Gone k d t 0 m [(0, t.1.val), (1, t.2.val), (2, (ln t))] (start 14 e ++ F) := by
  obtain ⟨n, cont⟩ := cont
  have hsm := small h; have hpp := pairs_eq (k := k); have hc := h.cta t; have hptr : ptrAt = 203712 := rfl; have hln : ln t = t.2.val % 32 := rfl
  have hst : start 14 e = [⟨0, 0, 0, .shfl 14 (fun _ => 14) 0⟩, ⟨0, 50, 1, .wbar 108⟩, ⟨0, 51, 2, .alloc 114⟩, ⟨0, 52, 3, .bar 115 0 0⟩, ⟨0, 53, 4, .regs 118⟩, ⟨0, 54, 5, .ptr⟩] := by rfl
  rw [hst]; simp only [List.cons_append, List.nil_append]
  refine ⟨n + 54, ?_⟩
  refine Go.param (pc := 0) (i := 0) (w := 4) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) ?_
  refine Go.param (pc := 1) (i := 1) (w := 4) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) ?_
  refine Go.param (pc := 2) (i := 2) (w := 4) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) ?_
  refine Go.param (pc := 3) (i := 3) (w := 8) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) ?_
  refine Go.param (pc := 4) (i := 4) (w := 8) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) ?_
  refine Go.param (pc := 5) (i := 6) (w := 8) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) ?_
  refine Go.alu (pc := 6) (ns := [2097152]) (w := 2097152) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 7) (ns := [2359296]) (w := 2359296) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 8) (ns := [2621440]) (w := 2621440) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 9) (ns := [2883584]) (w := 2883584) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 10) (ns := [3145728]) (w := 3145728) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 11) (ns := [t.1.val]) (w := t.1.val) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 12) (ns := [t.2.val]) (w := t.2.val) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 13) (ns := [t.2.val, 5]) (w := 14) (h.text t) rfl rfl rfl rfl rfl ((a_shr_div (P := 32) (by decide)).trans (by omega)) ?_
  refine Go.shfl (pc := 14) (v := 14) (f := fun _ => 14) h rfl rfl (by first | rfl | omega) (by decide) rfl (by omega) ?_
  refine Go.alu (pc := 15) (ns := [(ln t)]) (w := (ln t)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(19, (ln t)), (17, 14), (14, t.1.val), (13, 3145728), (12, 2883584), (11, 2621440), (10, 2359296), (9, 2097152), (8, (Arr.out.addr k)), (7, (k.arg 4)), (6, (k.arg 3)), (5, (SparseScores.line k)), (4, (keys k)), (3, (rows k))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 16) (ns := [14, 13]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 17) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 18) (ns := [14, 12]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 19) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.wbar (pc := 108) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 109) (ns := [14, 14]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 110) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 111) (ns := [0 + 1024]) (w := (adr 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 112) (ns := [(adr 0), 203712]) (w := (adr 203712)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 113) (ns := [512]) (w := 512) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alloc (pc := 114) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) rfl ?_
  refine Go.bar (pc := 115) (i := 0) (cnt := 0) h rfl rfl (by first | rfl | omega) rfl rfl (by decide) ?_
  refine Go.alu (pc := 116) (ns := [14, 12]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 117) (h.text t) rfl rfl rfl rfl ?_
  refine Go.regs (pc := 118) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 119) (ns := [14, 13]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(82, 1), (19, (ln t)), (17, 14), (14, t.1.val), (13, 3145728), (12, 2883584), (11, 2621440), (10, 2359296), (9, 2097152), (8, (Arr.out.addr k)), (7, (k.arg 4)), (6, (k.arg 3)), (5, (SparseScores.line k)), (4, (keys k)), (3, (rows k))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.taken (pc := 120) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 140) (ns := [14, 14]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 141) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 614) (ns := [0 + 1024]) (w := (adr 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 615) (ns := [(adr 0), 203712]) (w := (adr 203712)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 616) (ns := [(adr 203712)]) (w := (adr 203712)) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.ptr (pc := 617) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) (fun v hv => ptr_dead h v hv rfl rfl rfl rfl) fun v475 hv475 => ?_
  refine Go.alu (pc := 618) (ns := [v475, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_eq ..).trans (ind_one (by omega))) ?_
  refine Go.taken (pc := 619) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 621) (ns := [(rows k), 1]) (w := (rows k + 1)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 622) (ns := [(rows k + 1), 1]) (w := (pairs k)) (h.text t) rfl rfl rfl rfl rfl ((a_shr_div (P := 2) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 623) (ns := [t.1.val, (pairs k)]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_geu ..).trans (ind_zero (by omega))) ?_
  refine Go.past (pc := 624) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 625) (ns := [(k.arg 3)]) (w := (k.arg 3)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 626) (ns := [(k.arg 4)]) (w := (k.arg 4)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 627) (ns := [(rows k), 4294967295]) (w := (rows k - 1)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.sel (b' := [(482, (rows k - 1)), (481, (k.arg 4)), (480, (k.arg 3)), (478, (pairs k)), (19, (ln t)), (14, t.1.val), (4, (keys k))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 628) (ns := [(ln t), 4]) (w := (16 * (ln t))) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 16) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 629) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 630) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 631) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 632) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.jump (pc := 633) (h.text t) rfl rfl ?_
  refine Go.sel (b' := [(487, 0), (486, 0), (485, 0), (484, 0), (483, (16 * (ln t))), (482, (rows k - 1)), (481, (k.arg 4)), (480, (k.arg 3)), (478, (pairs k)), (19, (ln t)), (14, t.1.val), (4, (keys k))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

set_option maxHeartbeats 4000000 in
theorem s15e_1 (h : Setup k d) {W : Nat} (hW : W = Elected k t.1 (wp t)) (he : (if W = ln t then 1 else 0) = 1) {e : Prop} [Decidable e] (hw : t.2.val / 32 = 15) (hm : m = 0) (hb : t.1.val < pairs k)
    (cont : Gonv k d t 182 (m + 5) (fun v102 => [(130, 0), (129, 0), (128, 0), (127, 0), (126, 0), (125, 3136), (122, 64), (119, 256), (118, 128), (117, 396), (116, 384), (115, (rows k - 1)), (114, (k.arg 4)), (113, (k.arg 3)), (111, (pairs k)), (102, v102), (14, t.1.val), (4, (keys k))]) F) :
    Gone k d t 0 m [(0, t.1.val), (1, t.2.val), (2, (ln t))] (start 15 e ++ F) := by
  obtain ⟨n, cont⟩ := cont
  have hsm := small h; have hpp := pairs_eq (k := k); have hc := h.cta t; have hptr : ptrAt = 203712 := rfl; have hln : ln t = t.2.val % 32 := rfl
  have hst : start 15 e = [⟨0, 0, 0, .shfl 14 (fun _ => 15) 0⟩, ⟨0, 50, 1, .wbar 108⟩, ⟨0, 52, 2, .bar 115 0 0⟩, ⟨0, 53, 3, .regs 118⟩, ⟨0, 54, 4, .ptr⟩, ⟨0, 55, 4, .elect 155⟩] := by rfl
  rw [hst]; simp only [List.cons_append, List.nil_append]
  refine ⟨n + 69, ?_⟩
  refine Go.param (pc := 0) (i := 0) (w := 4) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) ?_
  refine Go.param (pc := 1) (i := 1) (w := 4) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) ?_
  refine Go.param (pc := 2) (i := 2) (w := 4) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) ?_
  refine Go.param (pc := 3) (i := 3) (w := 8) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) ?_
  refine Go.param (pc := 4) (i := 4) (w := 8) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) ?_
  refine Go.param (pc := 5) (i := 6) (w := 8) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) ?_
  refine Go.alu (pc := 6) (ns := [2097152]) (w := 2097152) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 7) (ns := [2359296]) (w := 2359296) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 8) (ns := [2621440]) (w := 2621440) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 9) (ns := [2883584]) (w := 2883584) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 10) (ns := [3145728]) (w := 3145728) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 11) (ns := [t.1.val]) (w := t.1.val) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 12) (ns := [t.2.val]) (w := t.2.val) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 13) (ns := [t.2.val, 5]) (w := 15) (h.text t) rfl rfl rfl rfl rfl ((a_shr_div (P := 32) (by decide)).trans (by omega)) ?_
  refine Go.shfl (pc := 14) (v := 15) (f := fun _ => 15) h rfl rfl (by first | rfl | omega) (by decide) rfl (by omega) ?_
  refine Go.alu (pc := 15) (ns := [(ln t)]) (w := (ln t)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(19, (ln t)), (17, 15), (14, t.1.val), (13, 3145728), (12, 2883584), (11, 2621440), (10, 2359296), (9, 2097152), (8, (Arr.out.addr k)), (7, (k.arg 4)), (6, (k.arg 3)), (5, (SparseScores.line k)), (4, (keys k)), (3, (rows k))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 16) (ns := [15, 13]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 17) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 18) (ns := [15, 12]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 19) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.wbar (pc := 108) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 109) (ns := [15, 14]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 110) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.bar (pc := 115) (i := 0) (cnt := 0) h rfl rfl (by first | rfl | omega) rfl rfl (by decide) ?_
  refine Go.alu (pc := 116) (ns := [15, 12]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 117) (h.text t) rfl rfl rfl rfl ?_
  refine Go.regs (pc := 118) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 119) (ns := [15, 13]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 120) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 140) (ns := [15, 14]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 141) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 142) (ns := [15, 15]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(98, 1), (19, (ln t)), (17, 15), (14, t.1.val), (8, (Arr.out.addr k)), (7, (k.arg 4)), (6, (k.arg 3)), (5, (SparseScores.line k)), (4, (keys k)), (3, (rows k))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.taken (pc := 143) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 145) (ns := [0 + 1024]) (w := (adr 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 146) (ns := [(adr 0), 203712]) (w := (adr 203712)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 147) (ns := [(adr 203712)]) (w := (adr 203712)) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.ptr (pc := 148) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) (fun v hv => ptr_dead h v hv rfl rfl rfl rfl) fun v102 hv102 => ?_
  refine Go.alu (pc := 149) (ns := [v102, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_eq ..).trans (ind_one (by omega))) ?_
  refine Go.taken (pc := 150) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 152) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 153) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 154) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 155) (r := 107) (p := 108) (x := W) (v := 1) h rfl rfl (by first | rfl | omega) rfl hW he ?_
  refine Go.aluYes (pc := 156) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 157) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 158) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 159) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 160) (ns := [(rows k), 1]) (w := (rows k + 1)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.sel (b' := [(110, (rows k + 1)), (102, v102), (14, t.1.val), (7, (k.arg 4)), (6, (k.arg 3)), (4, (keys k)), (3, (rows k))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 161) (ns := [(rows k + 1), 1]) (w := (pairs k)) (h.text t) rfl rfl rfl rfl rfl ((a_shr_div (P := 2) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 162) (ns := [t.1.val, (pairs k)]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_geu ..).trans (ind_zero (by omega))) ?_
  refine Go.past (pc := 163) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 164) (ns := [(k.arg 3)]) (w := (k.arg 3)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 165) (ns := [(k.arg 4)]) (w := (k.arg 4)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 166) (ns := [(rows k), 4294967295]) (w := (rows k - 1)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 167) (ns := [v102, 384]) (w := 384) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 168) (ns := [v102, 396]) (w := 396) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 169) (ns := [v102, 128]) (w := 128) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 170) (ns := [v102, 256]) (w := 256) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 171) (ns := [0 + 1024]) (w := (adr 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 172) (ns := [(adr 0), 4]) (w := 64) (h.text t) rfl rfl rfl rfl rfl (sShr (by omega) (by omega)) ?_
  refine Go.alu (pc := 173) (ns := [64, 16320]) (w := 64) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 174) (ns := [(adr 0), 49152]) (w := (adr 49152)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 175) (ns := [(adr 49152), 4]) (w := 3136) (h.text t) rfl rfl rfl rfl rfl (sShr (by omega) (by omega)) ?_
  refine Go.alu (pc := 176) (ns := [3136, 16320]) (w := 3136) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(125, 3136), (122, 64), (119, 256), (118, 128), (117, 396), (116, 384), (115, (rows k - 1)), (114, (k.arg 4)), (113, (k.arg 3)), (111, (pairs k)), (102, v102), (14, t.1.val), (4, (keys k))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 177) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 178) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 179) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 180) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 181) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(130, 0), (129, 0), (128, 0), (127, 0), (126, 0), (125, 3136), (122, 64), (119, 256), (118, 128), (117, 396), (116, 384), (115, (rows k - 1)), (114, (k.arg 4)), (113, (k.arg 3)), (111, (pairs k)), (102, v102), (14, t.1.val), (4, (keys k))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont v102 hv102

set_option maxHeartbeats 4000000 in
theorem s15n (h : Setup k d) {e : Prop} [Decidable e] (hE : ¬e) {W : Nat} (hW : W = Elected k t.1 (wp t)) (he : (if W = ln t then 1 else 0) = 0) (hw : t.2.val / 32 = 15) (hm : m = 0)
    (cont : Gone k d t 1846 (m + 5) [] F) :
    Gone k d t 0 m [(0, t.1.val), (1, t.2.val), (2, (ln t))] (start 15 e ++ F) := by
  obtain ⟨n, cont⟩ := cont
  have hsm := small h; have hpp := pairs_eq (k := k); have hc := h.cta t; have hptr : ptrAt = 203712 := rfl; have hln : ln t = t.2.val % 32 := rfl
  have hst : start 15 e = [⟨0, 0, 0, .shfl 14 (fun _ => 15) 0⟩, ⟨0, 50, 1, .wbar 108⟩, ⟨0, 52, 2, .bar 115 0 0⟩, ⟨0, 53, 3, .regs 118⟩, ⟨0, 54, 4, .ptr⟩, ⟨0, 55, 4, .elect 155⟩] := by rfl
  rw [hst]; simp only [List.cons_append, List.nil_append]
  refine ⟨n + 47, ?_⟩
  refine Go.param (pc := 0) (i := 0) (w := 4) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) ?_
  refine Go.param (pc := 1) (i := 1) (w := 4) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) ?_
  refine Go.param (pc := 2) (i := 2) (w := 4) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) ?_
  refine Go.param (pc := 3) (i := 3) (w := 8) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) ?_
  refine Go.param (pc := 4) (i := 4) (w := 8) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) ?_
  refine Go.param (pc := 5) (i := 6) (w := 8) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) ?_
  refine Go.alu (pc := 6) (ns := [2097152]) (w := 2097152) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 7) (ns := [2359296]) (w := 2359296) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 8) (ns := [2621440]) (w := 2621440) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 9) (ns := [2883584]) (w := 2883584) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 10) (ns := [3145728]) (w := 3145728) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 11) (ns := [t.1.val]) (w := t.1.val) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 12) (ns := [t.2.val]) (w := t.2.val) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 13) (ns := [t.2.val, 5]) (w := 15) (h.text t) rfl rfl rfl rfl rfl ((a_shr_div (P := 32) (by decide)).trans (by omega)) ?_
  refine Go.shfl (pc := 14) (v := 15) (f := fun _ => 15) h rfl rfl (by first | rfl | omega) (by decide) rfl (by omega) ?_
  refine Go.alu (pc := 15) (ns := [(ln t)]) (w := (ln t)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(19, (ln t)), (17, 15), (14, t.1.val), (13, 3145728), (12, 2883584), (11, 2621440), (10, 2359296), (9, 2097152), (8, (Arr.out.addr k)), (7, (k.arg 4)), (6, (k.arg 3)), (5, (SparseScores.line k)), (4, (keys k)), (3, (rows k))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 16) (ns := [15, 13]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 17) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 18) (ns := [15, 12]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 19) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.wbar (pc := 108) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 109) (ns := [15, 14]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 110) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.bar (pc := 115) (i := 0) (cnt := 0) h rfl rfl (by first | rfl | omega) rfl rfl (by decide) ?_
  refine Go.alu (pc := 116) (ns := [15, 12]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 117) (h.text t) rfl rfl rfl rfl ?_
  refine Go.regs (pc := 118) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 119) (ns := [15, 13]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 120) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 140) (ns := [15, 14]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 141) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 142) (ns := [15, 15]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(98, 1), (19, (ln t)), (17, 15), (14, t.1.val), (8, (Arr.out.addr k)), (7, (k.arg 4)), (6, (k.arg 3)), (5, (SparseScores.line k)), (4, (keys k)), (3, (rows k))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.taken (pc := 143) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 145) (ns := [0 + 1024]) (w := (adr 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 146) (ns := [(adr 0), 203712]) (w := (adr 203712)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 147) (ns := [(adr 203712)]) (w := (adr 203712)) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.ptr (pc := 148) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) (by omega)) (fun v hv => ptr_dead h v hv rfl rfl rfl rfl) fun v102 hv102 => ?_
  refine Go.alu (pc := 149) (ns := [v102, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_eq ..).trans (ind_one (by omega))) ?_
  refine Go.taken (pc := 150) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 152) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 153) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 154) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 155) (r := 107) (p := 108) (x := W) (v := 0) h rfl rfl (by first | rfl | omega) rfl hW he ?_
  refine Go.aluNo (pc := 156) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 157) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 158) (ns := [0, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 159) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := []) trivial ?_
  exact cont

end
end Lachesis.SparseScores.Pf.Trip
