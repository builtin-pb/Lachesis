import Kernels.MoeGemmSecond.Walk

/-! # Before the loops, and after them

Written by `scripts/walks.py`. -/

namespace Lachesis.MoeGemmSecond
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {n : Nat} {F : List Entry}

theorem initsL : (inits.zipIdx.map fun (p, i) => (⟨0, 4 + i, 4, .init p.1 p.2⟩ : Entry)) = [⟨0, 4, 4, .init 213056 1⟩, ⟨0, 5, 4, .init 213120 1⟩, ⟨0, 6, 4, .init 212992 66⟩, ⟨0, 7, 4, .init 213064 1⟩, ⟨0, 8, 4, .init 213128 1⟩, ⟨0, 9, 4, .init 213000 66⟩, ⟨0, 10, 4, .init 213072 1⟩, ⟨0, 11, 4, .init 213136 1⟩, ⟨0, 12, 4, .init 213008 66⟩, ⟨0, 13, 4, .init 213080 1⟩, ⟨0, 14, 4, .init 213144 1⟩, ⟨0, 15, 4, .init 213016 66⟩, ⟨0, 16, 4, .init 213088 1⟩, ⟨0, 17, 4, .init 213152 1⟩, ⟨0, 18, 4, .init 213024 66⟩, ⟨0, 19, 4, .init 213096 1⟩, ⟨0, 20, 4, .init 213160 1⟩, ⟨0, 21, 4, .init 213032 66⟩, ⟨0, 22, 4, .init 213104 1⟩, ⟨0, 23, 4, .init 213168 1⟩, ⟨0, 24, 4, .init 213040 66⟩, ⟨0, 25, 4, .init 213112 1⟩, ⟨0, 26, 4, .init 213176 1⟩, ⟨0, 27, 4, .init 213048 66⟩, ⟨0, 28, 4, .init 213184 1⟩, ⟨0, 29, 4, .init 213200 256⟩, ⟨0, 30, 4, .init 213216 256⟩, ⟨0, 31, 4, .init 213192 1⟩, ⟨0, 32, 4, .init 213208 256⟩, ⟨0, 33, 4, .init 213224 256⟩] := rfl

theorem s0e (h : Setup k d) {W : Nat} {e : Prop} [Decidable e] (hE : e) (he : (if W = ln t then 1 else 0) = 1) (hW : W = Elected k t.1 (wp t)) (hw : t.2.val / 32 = 0)
    (cont : Go k d t n 164 (0 + 6) (0 + 4) [(115, 0), (114, 0), (113, 0), (112, 0), (111, 4294967295), (110, 4398048346112), (106, 4398048083968), (102, 4398048870400), (98, 4398048608256), (94, t.1), (15, 0), (12, (t.1 % 2)), (11, (k.arg 0)), (5, (k.arg 1)), (0, (t.1 % 2))] F) :
    Go k d t (n + 86) 0 0 0 [(0, (t.1 % 2)), (1, t.2.val), (2, (ln t)), (3, t.1)] (start 0 e ++ ⟨0, 52, 5, .elect 137⟩ :: F) := by
  have ht := t.2.isLt; have hn := h.nthreads
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  have e0 : ((0 : Nat) = 1) = False := eq_false (by omega)
  have e1 : ((0 : Nat) = 2) = False := eq_false (by omega)
  have em : m0 0 = 5 := by rfl
  simp only [start, only, em, e0, e1, List.cons_append, List.nil_append, List.append_nil, List.append_assoc, ↓reduceIte]
  refine Go.param (pc := 0) (i := 0) (w := 8) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl ?_
  refine Go.param (pc := 1) (i := 1) (w := 4) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl ?_
  refine Go.alu (pc := 2) (ns := [1572864]) (w := 1572864) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 3) (ns := [1835008]) (w := 1835008) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 4) (ns := [2097152]) (w := 2097152) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 5) (ns := [2359296]) (w := 2359296) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 6) (ns := [2621440]) (w := 2621440) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 7) (ns := [(k.arg 0)]) (w := (k.arg 0)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.clu (pc := 8) (r := 0) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.cluW (pc := 9) (r := 0) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.alu (pc := 10) (ns := [(t.1 % 2)]) (w := (t.1 % 2)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 11) (ns := [t.2.val]) (w := t.2.val) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 12) (ns := [t.2.val, 5]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_shr_div (P := 32) (by decide)).trans (by omega)) ?_
  refine Go.shfl (pc := 13) (v := 0) (bv := 0) (arg := 0) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by omega) rfl ?_
  refine Go.alu (pc := 14) (ns := [(ln t)]) (w := (ln t)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 15) (ns := [0, 4294967292]) (w := 4294967292) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 16) (ns := [0, 2]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 17) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 18) (ns := [0, 1]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 19) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 20) (ns := [0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 21) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 22) (ns := [1572864, 0]) (w := 1572864) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 23) (ns := [1572864, 16777216]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(23, 1), (22, 1572864), (18, 4294967292), (17, (ln t)), (15, 0), (12, (t.1 % 2)), (11, (k.arg 0)), (10, 2621440), (9, 2359296), (8, 2097152), (7, 1835008), (6, 1572864), (5, (k.arg 1)), (0, (t.1 % 2)), (3, t.1)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 24) (ns := [1572864, 4398046511104]) (w := 4398048083968) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 25) (ns := [4398048083968, 18446744073709551615, 1]) (w := 4398048083968) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.prefetch (pc := 26) (mp := .tokens) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 27) (ns := [1835008, 0]) (w := 1835008) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 28) (ns := [1835008, 16777216]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 29) (ns := [1835008, 4398046511104]) (w := 4398048346112) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 30) (ns := [4398048346112, 18446744073709551615, 1]) (w := 4398048346112) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.prefetch (pc := 31) (mp := .weights) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 32) (ns := [2097152, 0]) (w := 2097152) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 33) (ns := [2097152, 16777216]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 34) (ns := [2097152, 4398046511104]) (w := 4398048608256) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 35) (ns := [4398048608256, 18446744073709551615, 1]) (w := 4398048608256) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.prefetch (pc := 36) (mp := .tokenScales) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 37) (ns := [2359296, 0]) (w := 2359296) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 38) (ns := [2359296, 16777216]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 39) (ns := [2359296, 4398046511104]) (w := 4398048870400) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 40) (ns := [4398048870400, 18446744073709551615, 1]) (w := 4398048870400) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.prefetch (pc := 41) (mp := .weightScales) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 42) (ns := [2621440, 0]) (w := 2621440) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 43) (ns := [2621440, 16777216]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 44) (ns := [2621440, 4398046511104]) (w := 4398049132544) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 45) (ns := [4398049132544, 18446744073709551615, 1]) (w := 4398049132544) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.prefetch (pc := 46) (mp := .out) h rfl rfl rfl rfl ?_
  refine Go.jump (pc := 47) (h.text t) rfl rfl ?_
  refine Go.sel (b' := [(18, 4294967292), (17, (ln t)), (15, 0), (12, (t.1 % 2)), (11, (k.arg 0)), (10, 2621440), (9, 2359296), (8, 2097152), (7, 1835008), (6, 1572864), (5, (k.arg 1)), (0, (t.1 % 2)), (3, t.1)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.clu (pc := 126) (r := 1) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.cluW (pc := 127) (r := 1) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.alu (pc := 128) (ns := [0, 2]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 129) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 130) (ns := [0, 1]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 131) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 132) (ns := [0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 133) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 134) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 135) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 136) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 137) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 138) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 139) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 140) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 141) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 142) (ns := [t.1]) (w := t.1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 143) (ns := [2097152, 0]) (w := 2097152) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 144) (ns := [2097152, 16777216]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 145) (ns := [2097152, 4398046511104]) (w := 4398048608256) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 146) (ns := [4398048608256, 18446744073709551615, 1]) (w := 4398048608256) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 147) (ns := [2359296, 0]) (w := 2359296) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 148) (ns := [2359296, 16777216]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 149) (ns := [2359296, 4398046511104]) (w := 4398048870400) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(101, 4398048870400), (100, 1), (98, 4398048608256), (94, t.1), (15, 0), (12, (t.1 % 2)), (11, (k.arg 0)), (7, 1835008), (6, 1572864), (5, (k.arg 1)), (0, (t.1 % 2))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 150) (ns := [4398048870400, 18446744073709551615, 1]) (w := 4398048870400) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 151) (ns := [1572864, 0]) (w := 1572864) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 152) (ns := [1572864, 16777216]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 153) (ns := [1572864, 4398046511104]) (w := 4398048083968) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 154) (ns := [4398048083968, 18446744073709551615, 1]) (w := 4398048083968) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 155) (ns := [1835008, 0]) (w := 1835008) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 156) (ns := [1835008, 16777216]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 157) (ns := [1835008, 4398046511104]) (w := 4398048346112) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 158) (ns := [4398048346112, 18446744073709551615, 1]) (w := 4398048346112) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 159) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 160) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 161) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 162) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 163) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(115, 0), (114, 0), (113, 0), (112, 0), (111, 4294967295), (110, 4398048346112), (106, 4398048083968), (102, 4398048870400), (98, 4398048608256), (94, t.1), (15, 0), (12, (t.1 % 2)), (11, (k.arg 0)), (5, (k.arg 1)), (0, (t.1 % 2))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem s0n (h : Setup k d) {W : Nat} {e : Prop} [Decidable e] (hE : ¬e) (he : (if W = ln t then 1 else 0) = 0) (hW : W = Elected k t.1 (wp t)) (hw : t.2.val / 32 = 0)
    (cont : Go k d t n 1527 (0 + 6) (0 + 4) [(15, 0)] F) :
    Go k d t (n + 66) 0 0 0 [(0, (t.1 % 2)), (1, t.2.val), (2, (ln t)), (3, t.1)] (start 0 e ++ ⟨0, 52, 5, .elect 137⟩ :: F) := by
  have ht := t.2.isLt; have hn := h.nthreads
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  have e0 : ((0 : Nat) = 1) = False := eq_false (by omega)
  have e1 : ((0 : Nat) = 2) = False := eq_false (by omega)
  have em : m0 0 = 5 := by rfl
  simp only [start, only, em, e0, e1, List.cons_append, List.nil_append, List.append_nil, List.append_assoc, ↓reduceIte]
  refine Go.param (pc := 0) (i := 0) (w := 8) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl ?_
  refine Go.param (pc := 1) (i := 1) (w := 4) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl ?_
  refine Go.alu (pc := 2) (ns := [1572864]) (w := 1572864) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 3) (ns := [1835008]) (w := 1835008) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 4) (ns := [2097152]) (w := 2097152) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 5) (ns := [2359296]) (w := 2359296) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 6) (ns := [2621440]) (w := 2621440) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 7) (ns := [(k.arg 0)]) (w := (k.arg 0)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.clu (pc := 8) (r := 0) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.cluW (pc := 9) (r := 0) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.alu (pc := 10) (ns := [(t.1 % 2)]) (w := (t.1 % 2)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 11) (ns := [t.2.val]) (w := t.2.val) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 12) (ns := [t.2.val, 5]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_shr_div (P := 32) (by decide)).trans (by omega)) ?_
  refine Go.shfl (pc := 13) (v := 0) (bv := 0) (arg := 0) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by omega) rfl ?_
  refine Go.alu (pc := 14) (ns := [(ln t)]) (w := (ln t)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 15) (ns := [0, 4294967292]) (w := 4294967292) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 16) (ns := [0, 2]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 17) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 18) (ns := [0, 1]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 19) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 20) (ns := [0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 21) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 22) (ns := [1572864, 0]) (w := 1572864) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 23) (ns := [1572864, 16777216]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(23, 1), (22, 1572864), (18, 4294967292), (17, (ln t)), (15, 0), (12, (t.1 % 2)), (11, (k.arg 0)), (10, 2621440), (9, 2359296), (8, 2097152), (7, 1835008), (6, 1572864), (5, (k.arg 1)), (0, (t.1 % 2)), (3, t.1)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 24) (ns := [1572864, 4398046511104]) (w := 4398048083968) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 25) (ns := [4398048083968, 18446744073709551615, 1]) (w := 4398048083968) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.prefetch (pc := 26) (mp := .tokens) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 27) (ns := [1835008, 0]) (w := 1835008) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 28) (ns := [1835008, 16777216]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 29) (ns := [1835008, 4398046511104]) (w := 4398048346112) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 30) (ns := [4398048346112, 18446744073709551615, 1]) (w := 4398048346112) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.prefetch (pc := 31) (mp := .weights) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 32) (ns := [2097152, 0]) (w := 2097152) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 33) (ns := [2097152, 16777216]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 34) (ns := [2097152, 4398046511104]) (w := 4398048608256) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 35) (ns := [4398048608256, 18446744073709551615, 1]) (w := 4398048608256) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.prefetch (pc := 36) (mp := .tokenScales) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 37) (ns := [2359296, 0]) (w := 2359296) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 38) (ns := [2359296, 16777216]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 39) (ns := [2359296, 4398046511104]) (w := 4398048870400) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 40) (ns := [4398048870400, 18446744073709551615, 1]) (w := 4398048870400) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.prefetch (pc := 41) (mp := .weightScales) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 42) (ns := [2621440, 0]) (w := 2621440) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 43) (ns := [2621440, 16777216]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 44) (ns := [2621440, 4398046511104]) (w := 4398049132544) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 45) (ns := [4398049132544, 18446744073709551615, 1]) (w := 4398049132544) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.prefetch (pc := 46) (mp := .out) h rfl rfl rfl rfl ?_
  refine Go.jump (pc := 47) (h.text t) rfl rfl ?_
  refine Go.sel (b' := [(18, 4294967292), (17, (ln t)), (15, 0), (12, (t.1 % 2)), (11, (k.arg 0)), (10, 2621440), (9, 2359296), (8, 2097152), (7, 1835008), (6, 1572864), (5, (k.arg 1)), (0, (t.1 % 2)), (3, t.1)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.clu (pc := 126) (r := 1) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.cluW (pc := 127) (r := 1) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.alu (pc := 128) (ns := [0, 2]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 129) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 130) (ns := [0, 1]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 131) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 132) (ns := [0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 133) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 134) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 135) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 136) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 137) (W := W) (v := 0) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluNo (pc := 138) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 139) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 140) (ns := [0, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 141) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1525) (ns := [4294967292, 4]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1526) (h.text t) rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(15, 0)]) ⟨rfl, trivial⟩ ?_
  exact cont

theorem s1e (h : Setup k d) {W : Nat} {e : Prop} [Decidable e] (hE : e) (he : (if W = ln t then 1 else 0) = 1) (hW : W = Elected k t.1 (wp t)) (hw : t.2.val / 32 = 1)
    (cont : Go k d t n 463 (0 + 6) (0 + 4) [(18, 4294967293), (17, (ln t)), (15, 1), (12, (t.1 % 2)), (11, (k.arg 0)), (10, 2621440), (5, (k.arg 1)), (3, t.1)] F) :
    Go k d t (n + 100) 0 0 0 [(0, (t.1 % 2)), (1, t.2.val), (2, (ln t)), (3, t.1)] (start 1 e ++ F) := by
  have ht := t.2.isLt; have hn := h.nthreads
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  have e0 : ((1 : Nat) = 1) = True := eq_true rfl
  have e1 : ((1 : Nat) = 2) = False := eq_false (by omega)
  have em : m0 1 = 6 := by rfl
  simp only [start, only, em, hE, initsL, e0, e1, List.cons_append, List.nil_append, List.append_nil, List.append_assoc, ↓reduceIte]
  refine Go.param (pc := 0) (i := 0) (w := 8) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl ?_
  refine Go.param (pc := 1) (i := 1) (w := 4) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl ?_
  refine Go.alu (pc := 2) (ns := [1572864]) (w := 1572864) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 3) (ns := [1835008]) (w := 1835008) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 4) (ns := [2097152]) (w := 2097152) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 5) (ns := [2359296]) (w := 2359296) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 6) (ns := [2621440]) (w := 2621440) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 7) (ns := [(k.arg 0)]) (w := (k.arg 0)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.clu (pc := 8) (r := 0) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.cluW (pc := 9) (r := 0) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.alu (pc := 10) (ns := [(t.1 % 2)]) (w := (t.1 % 2)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 11) (ns := [t.2.val]) (w := t.2.val) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 12) (ns := [t.2.val, 5]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_shr_div (P := 32) (by decide)).trans (by omega)) ?_
  refine Go.shfl (pc := 13) (v := 1) (bv := 0) (arg := 1) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by omega) rfl ?_
  refine Go.alu (pc := 14) (ns := [(ln t)]) (w := (ln t)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 15) (ns := [1, 4294967292]) (w := 4294967293) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 16) (ns := [1, 2]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 17) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 18) (ns := [1, 1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 19) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 48) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 49) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 50) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 51) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.sel (b' := [(46, 1), (45, W), (43, 0), (18, 4294967293), (17, (ln t)), (15, 1), (12, (t.1 % 2)), (11, (k.arg 0)), (10, 2621440), (9, 2359296), (8, 2097152), (7, 1835008), (6, 1572864), (5, (k.arg 1)), (0, (t.1 % 2)), (3, t.1)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.aluYes (pc := 52) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 53) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 54) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 55) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 56) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 57) (ns := [(adr t.1 0), 213056]) (w := (adr t.1 213056)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 58) (ns := [1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.init (pc := 59) (o := 213056) (cnt := 1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) ⟨⟨1, by decide⟩, rfl, rfl⟩ rfl rfl ?_
  refine Go.alu (pc := 60) (ns := [(adr t.1 0), 213120]) (w := (adr t.1 213120)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.init (pc := 61) (o := 213120) (cnt := 1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) ⟨⟨1, by decide⟩, rfl, rfl⟩ rfl rfl ?_
  refine Go.alu (pc := 62) (ns := [(adr t.1 0), 212992]) (w := (adr t.1 212992)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 63) (ns := [66]) (w := 66) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.init (pc := 64) (o := 212992) (cnt := 66) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) ⟨⟨66, by decide⟩, rfl, rfl⟩ rfl rfl ?_
  refine Go.alu (pc := 65) (ns := [(adr t.1 0), 213064]) (w := (adr t.1 213064)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.init (pc := 66) (o := 213064) (cnt := 1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) ⟨⟨1, by decide⟩, rfl, rfl⟩ rfl rfl ?_
  refine Go.alu (pc := 67) (ns := [(adr t.1 0), 213128]) (w := (adr t.1 213128)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.init (pc := 68) (o := 213128) (cnt := 1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) ⟨⟨1, by decide⟩, rfl, rfl⟩ rfl rfl ?_
  refine Go.alu (pc := 69) (ns := [(adr t.1 0), 213000]) (w := (adr t.1 213000)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.init (pc := 70) (o := 213000) (cnt := 66) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) ⟨⟨66, by decide⟩, rfl, rfl⟩ rfl rfl ?_
  refine Go.alu (pc := 71) (ns := [(adr t.1 0), 213072]) (w := (adr t.1 213072)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.init (pc := 72) (o := 213072) (cnt := 1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) ⟨⟨1, by decide⟩, rfl, rfl⟩ rfl rfl ?_
  refine Go.alu (pc := 73) (ns := [(adr t.1 0), 213136]) (w := (adr t.1 213136)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.init (pc := 74) (o := 213136) (cnt := 1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) ⟨⟨1, by decide⟩, rfl, rfl⟩ rfl rfl ?_
  refine Go.alu (pc := 75) (ns := [(adr t.1 0), 213008]) (w := (adr t.1 213008)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.sel (b' := [(59, (adr t.1 213008)), (53, 66), (50, 1), (48, (adr t.1 0)), (18, 4294967293), (17, (ln t)), (15, 1), (12, (t.1 % 2)), (11, (k.arg 0)), (10, 2621440), (9, 2359296), (8, 2097152), (7, 1835008), (6, 1572864), (5, (k.arg 1)), (0, (t.1 % 2)), (3, t.1)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.init (pc := 76) (o := 213008) (cnt := 66) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) ⟨⟨66, by decide⟩, rfl, rfl⟩ rfl rfl ?_
  refine Go.alu (pc := 77) (ns := [(adr t.1 0), 213080]) (w := (adr t.1 213080)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.init (pc := 78) (o := 213080) (cnt := 1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) ⟨⟨1, by decide⟩, rfl, rfl⟩ rfl rfl ?_
  refine Go.alu (pc := 79) (ns := [(adr t.1 0), 213144]) (w := (adr t.1 213144)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.init (pc := 80) (o := 213144) (cnt := 1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) ⟨⟨1, by decide⟩, rfl, rfl⟩ rfl rfl ?_
  refine Go.alu (pc := 81) (ns := [(adr t.1 0), 213016]) (w := (adr t.1 213016)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.init (pc := 82) (o := 213016) (cnt := 66) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) ⟨⟨66, by decide⟩, rfl, rfl⟩ rfl rfl ?_
  refine Go.alu (pc := 83) (ns := [(adr t.1 0), 213088]) (w := (adr t.1 213088)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.init (pc := 84) (o := 213088) (cnt := 1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) ⟨⟨1, by decide⟩, rfl, rfl⟩ rfl rfl ?_
  refine Go.alu (pc := 85) (ns := [(adr t.1 0), 213152]) (w := (adr t.1 213152)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.init (pc := 86) (o := 213152) (cnt := 1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) ⟨⟨1, by decide⟩, rfl, rfl⟩ rfl rfl ?_
  refine Go.alu (pc := 87) (ns := [(adr t.1 0), 213024]) (w := (adr t.1 213024)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.init (pc := 88) (o := 213024) (cnt := 66) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) ⟨⟨66, by decide⟩, rfl, rfl⟩ rfl rfl ?_
  refine Go.alu (pc := 89) (ns := [(adr t.1 0), 213096]) (w := (adr t.1 213096)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.init (pc := 90) (o := 213096) (cnt := 1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) ⟨⟨1, by decide⟩, rfl, rfl⟩ rfl rfl ?_
  refine Go.alu (pc := 91) (ns := [(adr t.1 0), 213160]) (w := (adr t.1 213160)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.init (pc := 92) (o := 213160) (cnt := 1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) ⟨⟨1, by decide⟩, rfl, rfl⟩ rfl rfl ?_
  refine Go.alu (pc := 93) (ns := [(adr t.1 0), 213032]) (w := (adr t.1 213032)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.init (pc := 94) (o := 213032) (cnt := 66) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) ⟨⟨66, by decide⟩, rfl, rfl⟩ rfl rfl ?_
  refine Go.alu (pc := 95) (ns := [(adr t.1 0), 213104]) (w := (adr t.1 213104)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.init (pc := 96) (o := 213104) (cnt := 1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) ⟨⟨1, by decide⟩, rfl, rfl⟩ rfl rfl ?_
  refine Go.alu (pc := 97) (ns := [(adr t.1 0), 213168]) (w := (adr t.1 213168)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.init (pc := 98) (o := 213168) (cnt := 1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) ⟨⟨1, by decide⟩, rfl, rfl⟩ rfl rfl ?_
  refine Go.alu (pc := 99) (ns := [(adr t.1 0), 213040]) (w := (adr t.1 213040)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.sel (b' := [(71, (adr t.1 213040)), (53, 66), (50, 1), (48, (adr t.1 0)), (18, 4294967293), (17, (ln t)), (15, 1), (12, (t.1 % 2)), (11, (k.arg 0)), (10, 2621440), (9, 2359296), (8, 2097152), (7, 1835008), (6, 1572864), (5, (k.arg 1)), (0, (t.1 % 2)), (3, t.1)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.init (pc := 100) (o := 213040) (cnt := 66) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) ⟨⟨66, by decide⟩, rfl, rfl⟩ rfl rfl ?_
  refine Go.alu (pc := 101) (ns := [(adr t.1 0), 213112]) (w := (adr t.1 213112)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.init (pc := 102) (o := 213112) (cnt := 1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) ⟨⟨1, by decide⟩, rfl, rfl⟩ rfl rfl ?_
  refine Go.alu (pc := 103) (ns := [(adr t.1 0), 213176]) (w := (adr t.1 213176)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.init (pc := 104) (o := 213176) (cnt := 1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) ⟨⟨1, by decide⟩, rfl, rfl⟩ rfl rfl ?_
  refine Go.alu (pc := 105) (ns := [(adr t.1 0), 213048]) (w := (adr t.1 213048)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.init (pc := 106) (o := 213048) (cnt := 66) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) ⟨⟨66, by decide⟩, rfl, rfl⟩ rfl rfl ?_
  refine Go.alu (pc := 107) (ns := [(adr t.1 0), 213184]) (w := (adr t.1 213184)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.init (pc := 108) (o := 213184) (cnt := 1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) ⟨⟨1, by decide⟩, rfl, rfl⟩ rfl rfl ?_
  refine Go.alu (pc := 109) (ns := [(adr t.1 0), 213200]) (w := (adr t.1 213200)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 110) (ns := [256]) (w := 256) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.init (pc := 111) (o := 213200) (cnt := 256) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) ⟨⟨256, by decide⟩, rfl, rfl⟩ rfl rfl ?_
  refine Go.alu (pc := 112) (ns := [(adr t.1 0), 213216]) (w := (adr t.1 213216)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.init (pc := 113) (o := 213216) (cnt := 256) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) ⟨⟨256, by decide⟩, rfl, rfl⟩ rfl rfl ?_
  refine Go.alu (pc := 114) (ns := [(adr t.1 0), 213192]) (w := (adr t.1 213192)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.init (pc := 115) (o := 213192) (cnt := 1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) ⟨⟨1, by decide⟩, rfl, rfl⟩ rfl rfl ?_
  refine Go.alu (pc := 116) (ns := [(adr t.1 0), 213208]) (w := (adr t.1 213208)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.init (pc := 117) (o := 213208) (cnt := 256) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) ⟨⟨256, by decide⟩, rfl, rfl⟩ rfl rfl ?_
  refine Go.alu (pc := 118) (ns := [(adr t.1 0), 213224]) (w := (adr t.1 213224)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.init (pc := 119) (o := 213224) (cnt := 256) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) ⟨⟨256, by decide⟩, rfl, rfl⟩ rfl rfl ?_
  refine Go.fence (pc := 120) h rfl rfl (by first | rfl | omega) ?_
  refine Go.jump (pc := 121) (h.text t) rfl rfl ?_
  refine Go.clu (pc := 126) (r := 1) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.cluW (pc := 127) (r := 1) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.sel (b' := [(18, 4294967293), (17, (ln t)), (15, 1), (12, (t.1 % 2)), (11, (k.arg 0)), (10, 2621440), (9, 2359296), (8, 2097152), (7, 1835008), (6, 1572864), (5, (k.arg 1)), (0, (t.1 % 2)), (3, t.1)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 128) (ns := [1, 2]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 129) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 130) (ns := [1, 1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 131) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(18, 4294967293), (17, (ln t)), (15, 1), (12, (t.1 % 2)), (11, (k.arg 0)), (10, 2621440), (5, (k.arg 1)), (3, t.1)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem s1n (h : Setup k d) {W : Nat} {e : Prop} [Decidable e] (hE : ¬e) (he : (if W = ln t then 1 else 0) = 0) (hW : W = Elected k t.1 (wp t)) (hw : t.2.val / 32 = 1)
    (cont : Go k d t n 463 (0 + 6) (0 + 4) [(18, 4294967293), (17, (ln t)), (15, 1), (12, (t.1 % 2)), (11, (k.arg 0)), (10, 2621440), (5, (k.arg 1)), (3, t.1)] F) :
    Go k d t (n + 34) 0 0 0 [(0, (t.1 % 2)), (1, t.2.val), (2, (ln t)), (3, t.1)] (start 1 e ++ F) := by
  have ht := t.2.isLt; have hn := h.nthreads
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  have e0 : ((1 : Nat) = 1) = True := eq_true rfl
  have e1 : ((1 : Nat) = 2) = False := eq_false (by omega)
  have em : m0 1 = 6 := by rfl
  simp only [start, only, em, hE, initsL, e0, e1, List.cons_append, List.nil_append, List.append_nil, List.append_assoc, ↓reduceIte]
  refine Go.param (pc := 0) (i := 0) (w := 8) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl ?_
  refine Go.param (pc := 1) (i := 1) (w := 4) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl ?_
  refine Go.alu (pc := 2) (ns := [1572864]) (w := 1572864) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 3) (ns := [1835008]) (w := 1835008) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 4) (ns := [2097152]) (w := 2097152) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 5) (ns := [2359296]) (w := 2359296) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 6) (ns := [2621440]) (w := 2621440) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 7) (ns := [(k.arg 0)]) (w := (k.arg 0)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.clu (pc := 8) (r := 0) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.cluW (pc := 9) (r := 0) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.alu (pc := 10) (ns := [(t.1 % 2)]) (w := (t.1 % 2)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 11) (ns := [t.2.val]) (w := t.2.val) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 12) (ns := [t.2.val, 5]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_shr_div (P := 32) (by decide)).trans (by omega)) ?_
  refine Go.shfl (pc := 13) (v := 1) (bv := 0) (arg := 1) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by omega) rfl ?_
  refine Go.alu (pc := 14) (ns := [(ln t)]) (w := (ln t)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 15) (ns := [1, 4294967292]) (w := 4294967293) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 16) (ns := [1, 2]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 17) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 18) (ns := [1, 1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 19) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 48) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 49) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 50) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 51) (W := W) (v := 0) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.sel (b' := [(46, 0), (45, W), (43, 0), (18, 4294967293), (17, (ln t)), (15, 1), (12, (t.1 % 2)), (11, (k.arg 0)), (10, 2621440), (9, 2359296), (8, 2097152), (7, 1835008), (6, 1572864), (5, (k.arg 1)), (0, (t.1 % 2)), (3, t.1)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.aluNo (pc := 52) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 53) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 54) (ns := [0, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 55) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.clu (pc := 126) (r := 1) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.cluW (pc := 127) (r := 1) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.alu (pc := 128) (ns := [1, 2]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 129) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 130) (ns := [1, 1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 131) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(18, 4294967293), (17, (ln t)), (15, 1), (12, (t.1 % 2)), (11, (k.arg 0)), (10, 2621440), (5, (k.arg 1)), (3, t.1)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem s2 (h : Setup k d) {e : Prop} [Decidable e]  (hw : t.2.val / 32 = 2)
    (cont : Go k d t n 858 (0 + 6) (0 + 4) [(683, 0), (682, (adr t.1 (16 * (ln t) + 208896))), (681, (adr t.1 (16 * (ln t) + 204800))), (680, 4294967295), (679, 0), (676, (adr t.1 (16 * (ln t)))), (673, t.1), (17, (ln t)), (15, 2), (11, (k.arg 0))] F) :
    Go k d t (n + 37) 0 0 0 [(0, (t.1 % 2)), (1, t.2.val), (2, (ln t)), (3, t.1)] (start 2 e ++ F) := by
  have ht := t.2.isLt; have hn := h.nthreads
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  have e0 : ((2 : Nat) = 1) = False := eq_false (by omega)
  have e1 : ((2 : Nat) = 2) = True := eq_true rfl
  have em : m0 2 = 6 := by rfl
  simp only [start, only, em, e0, e1, List.cons_append, List.nil_append, List.append_nil, List.append_assoc, ↓reduceIte]
  refine Go.param (pc := 0) (i := 0) (w := 8) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl ?_
  refine Go.param (pc := 1) (i := 1) (w := 4) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl ?_
  refine Go.alu (pc := 2) (ns := [1572864]) (w := 1572864) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 3) (ns := [1835008]) (w := 1835008) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 4) (ns := [2097152]) (w := 2097152) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 5) (ns := [2359296]) (w := 2359296) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 6) (ns := [2621440]) (w := 2621440) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 7) (ns := [(k.arg 0)]) (w := (k.arg 0)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.clu (pc := 8) (r := 0) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.cluW (pc := 9) (r := 0) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.alu (pc := 10) (ns := [(t.1 % 2)]) (w := (t.1 % 2)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 11) (ns := [t.2.val]) (w := t.2.val) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 12) (ns := [t.2.val, 5]) (w := 2) (h.text t) rfl rfl rfl rfl rfl ((a_shr_div (P := 32) (by decide)).trans (by omega)) ?_
  refine Go.shfl (pc := 13) (v := 2) (bv := 0) (arg := 2) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by omega) rfl ?_
  refine Go.alu (pc := 14) (ns := [(ln t)]) (w := (ln t)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 15) (ns := [2, 4294967292]) (w := 4294967294) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 16) (ns := [2, 2]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 17) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 122) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 123) (ns := [(adr t.1 0), 213232]) (w := (adr t.1 213232)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 124) (ns := [512]) (w := 512) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alloc (pc := 125) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) rfl) rfl ?_
  refine Go.clu (pc := 126) (r := 1) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.cluW (pc := 127) (r := 1) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.sel (b' := [(18, 4294967294), (17, (ln t)), (15, 2), (12, (t.1 % 2)), (11, (k.arg 0)), (10, 2621440), (9, 2359296), (8, 2097152), (7, 1835008), (6, 1572864), (5, (k.arg 1)), (0, (t.1 % 2)), (3, t.1)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 128) (ns := [2, 2]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 129) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 847) (ns := [t.1]) (w := t.1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 848) (ns := [(ln t), 4]) (w := (16 * (ln t))) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 16) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 849) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 850) (ns := [(adr t.1 0), (16 * (ln t))]) (w := (adr t.1 (16 * (ln t)))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 851) (ns := [(adr t.1 (16 * (ln t))), 204800]) (w := (adr t.1 (16 * (ln t) + 204800))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 852) (ns := [(adr t.1 (16 * (ln t))), 208896]) (w := (adr t.1 (16 * (ln t) + 208896))) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 853) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 854) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 855) (ns := [(adr t.1 (16 * (ln t) + 204800))]) (w := (adr t.1 (16 * (ln t) + 204800))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.alu (pc := 856) (ns := [(adr t.1 (16 * (ln t) + 208896))]) (w := (adr t.1 (16 * (ln t) + 208896))) (h.text t) rfl rfl rfl rfl rfl (sCvt (by omega)) ?_
  refine Go.alu (pc := 857) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(683, 0), (682, (adr t.1 (16 * (ln t) + 208896))), (681, (adr t.1 (16 * (ln t) + 204800))), (680, 4294967295), (679, 0), (676, (adr t.1 (16 * (ln t)))), (673, t.1), (17, (ln t)), (15, 2), (11, (k.arg 0))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem s3 (h : Setup k d) {e : Prop} [Decidable e]  (hw : t.2.val / 32 = 3)
    (cont : Go k d t n 1527 (0 + 5) (0 + 4) [(15, 3)] F) :
    Go k d t (n + 32) 0 0 0 [(0, (t.1 % 2)), (1, t.2.val), (2, (ln t)), (3, t.1)] (start 3 e ++ F) := by
  have ht := t.2.isLt; have hn := h.nthreads
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  have e0 : ((3 : Nat) = 1) = False := eq_false (by omega)
  have e1 : ((3 : Nat) = 2) = False := eq_false (by omega)
  have em : m0 3 = 5 := by rfl
  simp only [start, only, em, e0, e1, List.cons_append, List.nil_append, List.append_nil, List.append_assoc, ↓reduceIte]
  refine Go.param (pc := 0) (i := 0) (w := 8) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl ?_
  refine Go.param (pc := 1) (i := 1) (w := 4) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl ?_
  refine Go.alu (pc := 2) (ns := [1572864]) (w := 1572864) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 3) (ns := [1835008]) (w := 1835008) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 4) (ns := [2097152]) (w := 2097152) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 5) (ns := [2359296]) (w := 2359296) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 6) (ns := [2621440]) (w := 2621440) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 7) (ns := [(k.arg 0)]) (w := (k.arg 0)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.clu (pc := 8) (r := 0) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.cluW (pc := 9) (r := 0) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.alu (pc := 10) (ns := [(t.1 % 2)]) (w := (t.1 % 2)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 11) (ns := [t.2.val]) (w := t.2.val) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 12) (ns := [t.2.val, 5]) (w := 3) (h.text t) rfl rfl rfl rfl rfl ((a_shr_div (P := 32) (by decide)).trans (by omega)) ?_
  refine Go.shfl (pc := 13) (v := 3) (bv := 0) (arg := 3) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by omega) rfl ?_
  refine Go.alu (pc := 14) (ns := [(ln t)]) (w := (ln t)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 15) (ns := [3, 4294967292]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 16) (ns := [3, 2]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 17) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 18) (ns := [3, 1]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 19) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 20) (ns := [3, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 21) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.clu (pc := 126) (r := 1) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.cluW (pc := 127) (r := 1) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.sel (b' := [(18, 4294967295), (17, (ln t)), (15, 3), (12, (t.1 % 2)), (11, (k.arg 0)), (10, 2621440), (9, 2359296), (8, 2097152), (7, 1835008), (6, 1572864), (5, (k.arg 1)), (0, (t.1 % 2)), (3, t.1)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 128) (ns := [3, 2]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 129) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 130) (ns := [3, 1]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 131) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 132) (ns := [3, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 133) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1525) (ns := [4294967295, 4]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1526) (h.text t) rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(15, 3)]) ⟨rfl, trivial⟩ ?_
  exact cont

theorem s4 (h : Setup k d) {e : Prop} [Decidable e]  {w : Nat} (hw5 : 4 ≤ w ∧ w < 8) (hw : t.2.val / 32 = w)
    (cont : Go k d t n 1047 (0 + 5) (0 + 4) [(18, (w - 4)), (17, (ln t)), (15, w), (11, (k.arg 0)), (10, 2621440), (5, (k.arg 1)), (3, t.1)] F) :
    Go k d t (n + 32) 0 0 0 [(0, (t.1 % 2)), (1, t.2.val), (2, (ln t)), (3, t.1)] (start w e ++ F) := by
  have ht := t.2.isLt; have hn := h.nthreads
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  have e0 : ((w : Nat) = 1) = False := eq_false (by omega)
  have e1 : ((w : Nat) = 2) = False := eq_false (by omega)
  have em : m0 w = 5 := by unfold m0; exact ite_eq_right (by omega)
  simp only [start, only, em, e0, e1, List.cons_append, List.nil_append, List.append_nil, List.append_assoc, ↓reduceIte]
  refine Go.param (pc := 0) (i := 0) (w := 8) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl ?_
  refine Go.param (pc := 1) (i := 1) (w := 4) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl ?_
  refine Go.alu (pc := 2) (ns := [1572864]) (w := 1572864) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 3) (ns := [1835008]) (w := 1835008) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 4) (ns := [2097152]) (w := 2097152) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 5) (ns := [2359296]) (w := 2359296) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 6) (ns := [2621440]) (w := 2621440) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 7) (ns := [(k.arg 0)]) (w := (k.arg 0)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.clu (pc := 8) (r := 0) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.cluW (pc := 9) (r := 0) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.alu (pc := 10) (ns := [(t.1 % 2)]) (w := (t.1 % 2)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 11) (ns := [t.2.val]) (w := t.2.val) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 12) (ns := [t.2.val, 5]) (w := w) (h.text t) rfl rfl rfl rfl rfl ((a_shr_div (P := 32) (by decide)).trans (by omega)) ?_
  refine Go.shfl (pc := 13) (v := w) (bv := 0) (arg := w) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by omega) rfl ?_
  refine Go.alu (pc := 14) (ns := [(ln t)]) (w := (ln t)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 15) (ns := [w, 4294967292]) (w := (w - 4)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 16) (ns := [w, 2]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_eq ..).trans (ind_zero (by omega))) ?_
  refine Go.past (pc := 17) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 18) (ns := [w, 1]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_eq ..).trans (ind_zero (by omega))) ?_
  refine Go.past (pc := 19) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 20) (ns := [w, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.taken (pc := 21) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.clu (pc := 126) (r := 1) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.cluW (pc := 127) (r := 1) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.sel (b' := [(18, (w - 4)), (17, (ln t)), (15, w), (12, (t.1 % 2)), (11, (k.arg 0)), (10, 2621440), (9, 2359296), (8, 2097152), (7, 1835008), (6, 1572864), (5, (k.arg 1)), (0, (t.1 % 2)), (3, t.1)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 128) (ns := [w, 2]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_eq ..).trans (ind_zero (by omega))) ?_
  refine Go.past (pc := 129) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 130) (ns := [w, 1]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_eq ..).trans (ind_zero (by omega))) ?_
  refine Go.past (pc := 131) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 132) (ns := [w, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.taken (pc := 133) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1525) (ns := [(w - 4), 4]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_ltu ..).trans (ind_one (by omega))) ?_
  refine Go.taken (pc := 1526) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(18, (w - 4)), (17, (ln t)), (15, w), (11, (k.arg 0)), (10, 2621440), (5, (k.arg 1)), (3, t.1)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem end0 (h : Setup k d) {m : Nat}
    (cont : Go k d t n 1534 (m + 3) (4 + 2) [] F) :
    Go k d t (n + 7) 1527 m 4 [(15, 0)] (fin 0 m ++ F) := by
  have e0 : ((0 : Nat) = 0) = True := eq_true rfl
  simp only [fin, e0, List.cons_append, List.nil_append, List.append_nil, List.append_assoc, ↓reduceIte]
  refine Go.clu (pc := 1527) (r := 2) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.cluW (pc := 1528) (r := 2) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.alu (pc := 1529) (ns := [0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1530) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1531) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1532) (ns := [512]) (w := 512) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.dealloc (pc := 1533) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.sel (b' := []) trivial ?_
  exact cont

theorem end1 (h : Setup k d) {m : Nat} {w : Nat} (hw : 0 < w ∧ w < 8)
    (cont : Go k d t n 1534 (m + 2) (4 + 2) [] F) :
    Go k d t (n + 4) 1527 m 4 [(15, w)] (fin w m ++ F) := by
  have e0 : ((w : Nat) = 0) = False := eq_false (by omega)
  simp only [fin, e0, List.cons_append, List.nil_append, List.append_nil, List.append_assoc, ↓reduceIte]
  refine Go.clu (pc := 1527) (r := 2) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.cluW (pc := 1528) (r := 2) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.alu (pc := 1529) (ns := [w, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.taken (pc := 1530) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := []) trivial ?_
  exact cont

end
end Lachesis.MoeGemmSecond
