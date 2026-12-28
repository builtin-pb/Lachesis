import Kernels.MoeGemmSecond.Walk

/-! # Before the loops, and after them

Written by `scripts/walks.py`. -/

namespace Lachesis.MoeGemmSecond
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {n : Nat} {F : List Entry}

theorem initsL (c : Nat) : ((inits c).zipIdx.map fun (p, i) => (⟨0, 4 + i, 4, .init p.1 p.2⟩ : Entry)) = [⟨0, 4, 4, .init 213056 1⟩, ⟨0, 5, 4, .init 213120 1⟩, ⟨0, 6, 4, .init 212992 (if c % 2 = 0 then 34 else 33)⟩, ⟨0, 7, 4, .init 213064 1⟩, ⟨0, 8, 4, .init 213128 1⟩, ⟨0, 9, 4, .init 213000 (if c % 2 = 0 then 34 else 33)⟩, ⟨0, 10, 4, .init 213072 1⟩, ⟨0, 11, 4, .init 213136 1⟩, ⟨0, 12, 4, .init 213008 (if c % 2 = 0 then 34 else 33)⟩, ⟨0, 13, 4, .init 213080 1⟩, ⟨0, 14, 4, .init 213144 1⟩, ⟨0, 15, 4, .init 213016 (if c % 2 = 0 then 34 else 33)⟩, ⟨0, 16, 4, .init 213088 1⟩, ⟨0, 17, 4, .init 213152 1⟩, ⟨0, 18, 4, .init 213024 (if c % 2 = 0 then 34 else 33)⟩, ⟨0, 19, 4, .init 213096 1⟩, ⟨0, 20, 4, .init 213160 1⟩, ⟨0, 21, 4, .init 213032 (if c % 2 = 0 then 34 else 33)⟩, ⟨0, 22, 4, .init 213104 1⟩, ⟨0, 23, 4, .init 213168 1⟩, ⟨0, 24, 4, .init 213040 (if c % 2 = 0 then 34 else 33)⟩, ⟨0, 25, 4, .init 213112 1⟩, ⟨0, 26, 4, .init 213176 1⟩, ⟨0, 27, 4, .init 213048 (if c % 2 = 0 then 34 else 33)⟩, ⟨0, 28, 4, .init 213184 1⟩, ⟨0, 29, 4, .init 213200 256⟩, ⟨0, 30, 4, .init 213216 256⟩, ⟨0, 31, 4, .init 213192 1⟩, ⟨0, 32, 4, .init 213208 256⟩, ⟨0, 33, 4, .init 213224 256⟩] := rfl

theorem s0e (h : Setup k d) {W : Nat} {e : Prop} [Decidable e] (hE : e) (he : (if W = ln t then 1 else 0) = 1) (hW : W = Elected k t.1 (wp t)) (hw : t.2.val / 32 = 0)
    (cont : Go k d t n 197 (0 + 6) (0 + 4) ((148, 0) :: (147, 0) :: (146, 0) :: (145, 0) :: (144, 4294967295) :: (143, 4398048346112) :: (139, 4398048083968) :: (135, 4398048870400) :: (131, 4398048608256) :: (127, t.1) :: (14, 0) :: (5, (k.arg 1)) :: (0, (t.1 % 2)) :: cnts k) F) :
    Go k d t (n + 118) 0 0 0 [(0, (t.1 % 2)), (1, t.2.val), (2, (ln t)), (3, t.1)] (start t.1 0 e ++ ⟨0, 52, 5, .elect 170⟩ :: F) := by
  have ht := t.2.isLt; have hn := h.nthreads; have hA := arg_lt h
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
  refine Go.clu (pc := 7) (r := 0) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.cluW (pc := 8) (r := 0) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.alu (pc := 9) (ns := [(t.1 % 2)]) (w := (t.1 % 2)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 10) (ns := [t.2.val]) (w := t.2.val) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 11) (ns := [t.2.val, 5]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_shr_div (P := 32) (by decide)).trans (by omega)) ?_
  refine Go.shfl (pc := 12) (v := 0) (bv := 0) (arg := 0) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by omega) rfl ?_
  refine Go.alu (pc := 13) (ns := [(ln t)]) (w := (ln t)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 14) (ns := [0, 4294967292]) (w := 4294967292) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 15) (ns := [0, 2]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 16) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 17) (ns := [0, 1]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 18) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 19) (ns := [0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 20) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 21) (ns := [1572864, 0]) (w := 1572864) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 22) (ns := [1572864, 16777216]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 23) (ns := [1572864, 4398046511104]) (w := 4398048083968) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(23, 4398048083968), (22, 1), (17, 4294967292), (16, (ln t)), (14, 0), (11, (t.1 % 2)), (10, 2621440), (9, 2359296), (8, 2097152), (7, 1835008), (6, 1572864), (5, (k.arg 1)), (4, (k.arg 0)), (0, (t.1 % 2)), (3, t.1)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 24) (ns := [4398048083968, 18446744073709551615, 1]) (w := 4398048083968) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.prefetch (pc := 25) (mp := .tokens) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 26) (ns := [1835008, 0]) (w := 1835008) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 27) (ns := [1835008, 16777216]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 28) (ns := [1835008, 4398046511104]) (w := 4398048346112) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 29) (ns := [4398048346112, 18446744073709551615, 1]) (w := 4398048346112) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.prefetch (pc := 30) (mp := .weights) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 31) (ns := [2097152, 0]) (w := 2097152) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 32) (ns := [2097152, 16777216]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 33) (ns := [2097152, 4398046511104]) (w := 4398048608256) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 34) (ns := [4398048608256, 18446744073709551615, 1]) (w := 4398048608256) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.prefetch (pc := 35) (mp := .tokenScales) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 36) (ns := [2359296, 0]) (w := 2359296) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 37) (ns := [2359296, 16777216]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 38) (ns := [2359296, 4398046511104]) (w := 4398048870400) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 39) (ns := [4398048870400, 18446744073709551615, 1]) (w := 4398048870400) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.prefetch (pc := 40) (mp := .weightScales) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 41) (ns := [2621440, 0]) (w := 2621440) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 42) (ns := [2621440, 16777216]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 43) (ns := [2621440, 4398046511104]) (w := 4398049132544) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 44) (ns := [4398049132544, 18446744073709551615, 1]) (w := 4398049132544) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.prefetch (pc := 45) (mp := .out) h rfl rfl rfl rfl ?_
  refine Go.jump (pc := 46) (h.text t) rfl rfl ?_
  refine Go.alu (pc := 126) (ns := [(k.arg 0)]) (w := (k.arg 0)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(85, (k.arg 0)), (17, 4294967292), (16, (ln t)), (14, 0), (11, (t.1 % 2)), (10, 2621440), (9, 2359296), (8, 2097152), (7, 1835008), (6, 1572864), (5, (k.arg 1)), (0, (t.1 % 2)), (3, t.1)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.clu (pc := 127) (r := 1) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.cluW (pc := 128) (r := 1) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.count (pc := 129) (g := 0) h rfl rfl (dV 0 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 130) (g := 1) h rfl rfl (dV 4 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 131) (g := 2) h rfl rfl (dV 8 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 132) (g := 3) h rfl rfl (dV 12 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 133) (g := 4) h rfl rfl (dV 16 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 134) (g := 5) h rfl rfl (dV 20 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 135) (g := 6) h rfl rfl (dV 24 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 136) (g := 7) h rfl rfl (dV 28 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 137) (g := 8) h rfl rfl (dV 32 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 138) (g := 9) h rfl rfl (dV 36 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 139) (g := 10) h rfl rfl (dV 40 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 140) (g := 11) h rfl rfl (dV 44 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 141) (g := 12) h rfl rfl (dV 48 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 142) (g := 13) h rfl rfl (dV 52 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 143) (g := 14) h rfl rfl (dV 56 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 144) (g := 15) h rfl rfl (dV 60 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 145) (g := 16) h rfl rfl (dV 64 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 146) (g := 17) h rfl rfl (dV 68 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 147) (g := 18) h rfl rfl (dV 72 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 148) (g := 19) h rfl rfl (dV 76 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 149) (g := 20) h rfl rfl (dV 80 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 150) (g := 21) h rfl rfl (dV 84 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.sel (b' := [(107, (MoeGemmSecond.count k 21)), (106, (MoeGemmSecond.count k 20)), (105, (MoeGemmSecond.count k 19)), (104, (MoeGemmSecond.count k 18)), (103, (MoeGemmSecond.count k 17)), (102, (MoeGemmSecond.count k 16)), (101, (MoeGemmSecond.count k 15)), (100, (MoeGemmSecond.count k 14)), (99, (MoeGemmSecond.count k 13)), (98, (MoeGemmSecond.count k 12)), (97, (MoeGemmSecond.count k 11)), (96, (MoeGemmSecond.count k 10)), (95, (MoeGemmSecond.count k 9)), (94, (MoeGemmSecond.count k 8)), (93, (MoeGemmSecond.count k 7)), (92, (MoeGemmSecond.count k 6)), (91, (MoeGemmSecond.count k 5)), (90, (MoeGemmSecond.count k 4)), (89, (MoeGemmSecond.count k 3)), (88, (MoeGemmSecond.count k 2)), (87, (MoeGemmSecond.count k 1)), (86, (MoeGemmSecond.count k 0)), (85, (k.arg 0)), (17, 4294967292), (16, (ln t)), (14, 0), (11, (t.1 % 2)), (10, 2621440), (9, 2359296), (8, 2097152), (7, 1835008), (6, 1572864), (5, (k.arg 1)), (0, (t.1 % 2)), (3, t.1)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.count (pc := 151) (g := 22) h rfl rfl (dV 88 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 152) (g := 23) h rfl rfl (dV 92 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 153) (g := 24) h rfl rfl (dV 96 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 154) (g := 25) h rfl rfl (dV 100 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 155) (g := 26) h rfl rfl (dV 104 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 156) (g := 27) h rfl rfl (dV 108 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 157) (g := 28) h rfl rfl (dV 112 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 158) (g := 29) h rfl rfl (dV 116 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 159) (g := 30) h rfl rfl (dV 120 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 160) (g := 31) h rfl rfl (dV 124 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.alu (pc := 161) (ns := [0, 2]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 162) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 163) (ns := [0, 1]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 164) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 165) (ns := [0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 166) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 167) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 168) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 169) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 170) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 171) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 172) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 173) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 174) (h.text t) rfl rfl rfl rfl ?_
  refine Go.sel (b' := ((14, 0) :: (9, 2359296) :: (8, 2097152) :: (7, 1835008) :: (6, 1572864) :: (5, (k.arg 1)) :: (0, (t.1 % 2)) :: (3, t.1) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 175) (ns := [t.1]) (w := t.1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 176) (ns := [2097152, 0]) (w := 2097152) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 177) (ns := [2097152, 16777216]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 178) (ns := [2097152, 4398046511104]) (w := 4398048608256) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 179) (ns := [4398048608256, 18446744073709551615, 1]) (w := 4398048608256) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 180) (ns := [2359296, 0]) (w := 2359296) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 181) (ns := [2359296, 16777216]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 182) (ns := [2359296, 4398046511104]) (w := 4398048870400) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 183) (ns := [4398048870400, 18446744073709551615, 1]) (w := 4398048870400) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 184) (ns := [1572864, 0]) (w := 1572864) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 185) (ns := [1572864, 16777216]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 186) (ns := [1572864, 4398046511104]) (w := 4398048083968) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 187) (ns := [4398048083968, 18446744073709551615, 1]) (w := 4398048083968) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 188) (ns := [1835008, 0]) (w := 1835008) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 189) (ns := [1835008, 16777216]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 190) (ns := [1835008, 4398046511104]) (w := 4398048346112) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 191) (ns := [4398048346112, 18446744073709551615, 1]) (w := 4398048346112) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 192) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 193) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 194) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 195) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 196) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := ((148, 0) :: (147, 0) :: (146, 0) :: (145, 0) :: (144, 4294967295) :: (143, 4398048346112) :: (139, 4398048083968) :: (135, 4398048870400) :: (131, 4398048608256) :: (127, t.1) :: (14, 0) :: (5, (k.arg 1)) :: (0, (t.1 % 2)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

theorem s0n (h : Setup k d) {W : Nat} {e : Prop} [Decidable e] (hE : ¬e) (he : (if W = ln t then 1 else 0) = 0) (hW : W = Elected k t.1 (wp t)) (hw : t.2.val / 32 = 0)
    (cont : Go k d t n 1730 (0 + 6) (0 + 4) [(14, 0)] F) :
    Go k d t (n + 98) 0 0 0 [(0, (t.1 % 2)), (1, t.2.val), (2, (ln t)), (3, t.1)] (start t.1 0 e ++ ⟨0, 52, 5, .elect 170⟩ :: F) := by
  have ht := t.2.isLt; have hn := h.nthreads; have hA := arg_lt h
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
  refine Go.clu (pc := 7) (r := 0) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.cluW (pc := 8) (r := 0) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.alu (pc := 9) (ns := [(t.1 % 2)]) (w := (t.1 % 2)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 10) (ns := [t.2.val]) (w := t.2.val) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 11) (ns := [t.2.val, 5]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_shr_div (P := 32) (by decide)).trans (by omega)) ?_
  refine Go.shfl (pc := 12) (v := 0) (bv := 0) (arg := 0) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by omega) rfl ?_
  refine Go.alu (pc := 13) (ns := [(ln t)]) (w := (ln t)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 14) (ns := [0, 4294967292]) (w := 4294967292) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 15) (ns := [0, 2]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 16) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 17) (ns := [0, 1]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 18) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 19) (ns := [0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 20) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 21) (ns := [1572864, 0]) (w := 1572864) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 22) (ns := [1572864, 16777216]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 23) (ns := [1572864, 4398046511104]) (w := 4398048083968) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(23, 4398048083968), (22, 1), (17, 4294967292), (16, (ln t)), (14, 0), (11, (t.1 % 2)), (10, 2621440), (9, 2359296), (8, 2097152), (7, 1835008), (6, 1572864), (5, (k.arg 1)), (4, (k.arg 0)), (0, (t.1 % 2)), (3, t.1)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 24) (ns := [4398048083968, 18446744073709551615, 1]) (w := 4398048083968) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.prefetch (pc := 25) (mp := .tokens) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 26) (ns := [1835008, 0]) (w := 1835008) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 27) (ns := [1835008, 16777216]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 28) (ns := [1835008, 4398046511104]) (w := 4398048346112) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 29) (ns := [4398048346112, 18446744073709551615, 1]) (w := 4398048346112) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.prefetch (pc := 30) (mp := .weights) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 31) (ns := [2097152, 0]) (w := 2097152) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 32) (ns := [2097152, 16777216]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 33) (ns := [2097152, 4398046511104]) (w := 4398048608256) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 34) (ns := [4398048608256, 18446744073709551615, 1]) (w := 4398048608256) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.prefetch (pc := 35) (mp := .tokenScales) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 36) (ns := [2359296, 0]) (w := 2359296) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 37) (ns := [2359296, 16777216]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 38) (ns := [2359296, 4398046511104]) (w := 4398048870400) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 39) (ns := [4398048870400, 18446744073709551615, 1]) (w := 4398048870400) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.prefetch (pc := 40) (mp := .weightScales) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 41) (ns := [2621440, 0]) (w := 2621440) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 42) (ns := [2621440, 16777216]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 43) (ns := [2621440, 4398046511104]) (w := 4398049132544) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 44) (ns := [4398049132544, 18446744073709551615, 1]) (w := 4398049132544) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.prefetch (pc := 45) (mp := .out) h rfl rfl rfl rfl ?_
  refine Go.jump (pc := 46) (h.text t) rfl rfl ?_
  refine Go.alu (pc := 126) (ns := [(k.arg 0)]) (w := (k.arg 0)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(85, (k.arg 0)), (17, 4294967292), (16, (ln t)), (14, 0), (11, (t.1 % 2)), (10, 2621440), (9, 2359296), (8, 2097152), (7, 1835008), (6, 1572864), (5, (k.arg 1)), (0, (t.1 % 2)), (3, t.1)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.clu (pc := 127) (r := 1) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.cluW (pc := 128) (r := 1) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.count (pc := 129) (g := 0) h rfl rfl (dV 0 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 130) (g := 1) h rfl rfl (dV 4 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 131) (g := 2) h rfl rfl (dV 8 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 132) (g := 3) h rfl rfl (dV 12 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 133) (g := 4) h rfl rfl (dV 16 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 134) (g := 5) h rfl rfl (dV 20 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 135) (g := 6) h rfl rfl (dV 24 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 136) (g := 7) h rfl rfl (dV 28 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 137) (g := 8) h rfl rfl (dV 32 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 138) (g := 9) h rfl rfl (dV 36 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 139) (g := 10) h rfl rfl (dV 40 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 140) (g := 11) h rfl rfl (dV 44 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 141) (g := 12) h rfl rfl (dV 48 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 142) (g := 13) h rfl rfl (dV 52 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 143) (g := 14) h rfl rfl (dV 56 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 144) (g := 15) h rfl rfl (dV 60 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 145) (g := 16) h rfl rfl (dV 64 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 146) (g := 17) h rfl rfl (dV 68 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 147) (g := 18) h rfl rfl (dV 72 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 148) (g := 19) h rfl rfl (dV 76 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 149) (g := 20) h rfl rfl (dV 80 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 150) (g := 21) h rfl rfl (dV 84 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.sel (b' := [(107, (MoeGemmSecond.count k 21)), (106, (MoeGemmSecond.count k 20)), (105, (MoeGemmSecond.count k 19)), (104, (MoeGemmSecond.count k 18)), (103, (MoeGemmSecond.count k 17)), (102, (MoeGemmSecond.count k 16)), (101, (MoeGemmSecond.count k 15)), (100, (MoeGemmSecond.count k 14)), (99, (MoeGemmSecond.count k 13)), (98, (MoeGemmSecond.count k 12)), (97, (MoeGemmSecond.count k 11)), (96, (MoeGemmSecond.count k 10)), (95, (MoeGemmSecond.count k 9)), (94, (MoeGemmSecond.count k 8)), (93, (MoeGemmSecond.count k 7)), (92, (MoeGemmSecond.count k 6)), (91, (MoeGemmSecond.count k 5)), (90, (MoeGemmSecond.count k 4)), (89, (MoeGemmSecond.count k 3)), (88, (MoeGemmSecond.count k 2)), (87, (MoeGemmSecond.count k 1)), (86, (MoeGemmSecond.count k 0)), (85, (k.arg 0)), (17, 4294967292), (16, (ln t)), (14, 0), (11, (t.1 % 2)), (10, 2621440), (9, 2359296), (8, 2097152), (7, 1835008), (6, 1572864), (5, (k.arg 1)), (0, (t.1 % 2)), (3, t.1)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.count (pc := 151) (g := 22) h rfl rfl (dV 88 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 152) (g := 23) h rfl rfl (dV 92 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 153) (g := 24) h rfl rfl (dV 96 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 154) (g := 25) h rfl rfl (dV 100 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 155) (g := 26) h rfl rfl (dV 104 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 156) (g := 27) h rfl rfl (dV 108 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 157) (g := 28) h rfl rfl (dV 112 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 158) (g := 29) h rfl rfl (dV 116 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 159) (g := 30) h rfl rfl (dV 120 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 160) (g := 31) h rfl rfl (dV 124 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.alu (pc := 161) (ns := [0, 2]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 162) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 163) (ns := [0, 1]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 164) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 165) (ns := [0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 166) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 167) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 168) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 169) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 170) (W := W) (v := 0) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluNo (pc := 171) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 172) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 173) (ns := [0, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 174) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := ((17, 4294967292) :: (16, (ln t)) :: (14, 0) :: (10, 2621440) :: (5, (k.arg 1)) :: (3, t.1) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 1209) (ns := [4294967292, 3]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1210) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(14, 0)]) ⟨rfl, trivial⟩ ?_
  exact cont

theorem s1e (h : Setup k d) {W : Nat} {e : Prop} [Decidable e] (hE : e) (he : (if W = ln t then 1 else 0) = 1) (hW : W = Elected k t.1 (wp t)) (hw : t.2.val / 32 = 1)
    (cont : Go k d t n 499 (0 + 6) (0 + 4) ((17, 4294967293) :: (16, (ln t)) :: (14, 1) :: (11, (t.1 % 2)) :: (10, 2621440) :: (5, (k.arg 1)) :: (3, t.1) :: cnts k) F) :
    Go k d t (n + 133) 0 0 0 [(0, (t.1 % 2)), (1, t.2.val), (2, (ln t)), (3, t.1)] (start t.1 1 e ++ F) := by
  have ht := t.2.isLt; have hn := h.nthreads; have hA := arg_lt h
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  have e0 : ((1 : Nat) = 1) = True := eq_true rfl
  have e1 : ((1 : Nat) = 2) = False := eq_false (by omega)
  have em : m0 1 = 6 := by rfl
  have hfull : ∃ n : MbCount, mbCount ((if t.1.val % 2 = 0 then 34 else 33) % 2 ^ 32) = some n ∧ n.1 = (if t.1.val % 2 = 0 then 34 else 33) := by by_cases hc : t.1.val % 2 = 0 <;> simp only [hc, ↓reduceIte]; exact ⟨⟨34, by decide⟩, rfl, rfl⟩; exact ⟨⟨33, by decide⟩, rfl, rfl⟩
  simp only [start, only, em, hE, initsL, e0, e1, List.cons_append, List.nil_append, List.append_nil, List.append_assoc, ↓reduceIte]
  refine Go.param (pc := 0) (i := 0) (w := 8) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl ?_
  refine Go.param (pc := 1) (i := 1) (w := 4) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl ?_
  refine Go.alu (pc := 2) (ns := [1572864]) (w := 1572864) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 3) (ns := [1835008]) (w := 1835008) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 4) (ns := [2097152]) (w := 2097152) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 5) (ns := [2359296]) (w := 2359296) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 6) (ns := [2621440]) (w := 2621440) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.clu (pc := 7) (r := 0) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.cluW (pc := 8) (r := 0) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.alu (pc := 9) (ns := [(t.1 % 2)]) (w := (t.1 % 2)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 10) (ns := [t.2.val]) (w := t.2.val) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 11) (ns := [t.2.val, 5]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_shr_div (P := 32) (by decide)).trans (by omega)) ?_
  refine Go.shfl (pc := 12) (v := 1) (bv := 0) (arg := 1) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by omega) rfl ?_
  refine Go.alu (pc := 13) (ns := [(ln t)]) (w := (ln t)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 14) (ns := [1, 4294967292]) (w := 4294967293) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 15) (ns := [1, 2]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 16) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 17) (ns := [1, 1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 18) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 47) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 48) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 49) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 50) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 51) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(42, 1), (44, W), (17, 4294967293), (16, (ln t)), (14, 1), (11, (t.1 % 2)), (10, 2621440), (9, 2359296), (8, 2097152), (7, 1835008), (6, 1572864), (5, (k.arg 1)), (4, (k.arg 0)), (0, (t.1 % 2)), (3, t.1)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 52) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 53) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 54) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 55) (ns := [(t.1 % 2), 0]) (w := (if t.1.val % 2 = 0 then 1 else 0)) (h.text t) rfl rfl rfl rfl rfl (by rw [a_eq, Nat.mod_eq_of_lt (show t.1.val % 2 < 2 ^ 32 by omega)]; rfl) ?_
  refine Go.alu (pc := 56) (ns := [34, 33, (if t.1.val % 2 = 0 then 1 else 0)]) (w := (if t.1.val % 2 = 0 then 34 else 33)) (h.text t) rfl rfl rfl rfl rfl (selIf rfl) ?_
  refine Go.alu (pc := 57) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 58) (ns := [(adr t.1 0), 213056]) (w := (adr t.1 213056)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 59) (ns := [1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.init (pc := 60) (o := 213056) (cnt := 1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) ⟨⟨1, by decide⟩, rfl, rfl⟩ rfl rfl ?_
  refine Go.alu (pc := 61) (ns := [(adr t.1 0), 213120]) (w := (adr t.1 213120)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.init (pc := 62) (o := 213120) (cnt := 1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) ⟨⟨1, by decide⟩, rfl, rfl⟩ rfl rfl ?_
  refine Go.alu (pc := 63) (ns := [(adr t.1 0), 212992]) (w := (adr t.1 212992)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.init (pc := 64) (o := 212992) (cnt := (if t.1.val % 2 = 0 then 34 else 33)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) hfull rfl rfl ?_
  refine Go.alu (pc := 65) (ns := [(adr t.1 0), 213064]) (w := (adr t.1 213064)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.init (pc := 66) (o := 213064) (cnt := 1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) ⟨⟨1, by decide⟩, rfl, rfl⟩ rfl rfl ?_
  refine Go.alu (pc := 67) (ns := [(adr t.1 0), 213128]) (w := (adr t.1 213128)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.init (pc := 68) (o := 213128) (cnt := 1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) ⟨⟨1, by decide⟩, rfl, rfl⟩ rfl rfl ?_
  refine Go.alu (pc := 69) (ns := [(adr t.1 0), 213000]) (w := (adr t.1 213000)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.init (pc := 70) (o := 213000) (cnt := (if t.1.val % 2 = 0 then 34 else 33)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) hfull rfl rfl ?_
  refine Go.alu (pc := 71) (ns := [(adr t.1 0), 213072]) (w := (adr t.1 213072)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.init (pc := 72) (o := 213072) (cnt := 1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) ⟨⟨1, by decide⟩, rfl, rfl⟩ rfl rfl ?_
  refine Go.alu (pc := 73) (ns := [(adr t.1 0), 213136]) (w := (adr t.1 213136)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.init (pc := 74) (o := 213136) (cnt := 1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) ⟨⟨1, by decide⟩, rfl, rfl⟩ rfl rfl ?_
  refine Go.alu (pc := 75) (ns := [(adr t.1 0), 213008]) (w := (adr t.1 213008)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.sel (b' := [(59, (adr t.1 213008)), (51, 1), (49, (adr t.1 0)), (48, (if t.1.val % 2 = 0 then 34 else 33)), (17, 4294967293), (16, (ln t)), (14, 1), (11, (t.1 % 2)), (10, 2621440), (9, 2359296), (8, 2097152), (7, 1835008), (6, 1572864), (5, (k.arg 1)), (4, (k.arg 0)), (0, (t.1 % 2)), (3, t.1)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.init (pc := 76) (o := 213008) (cnt := (if t.1.val % 2 = 0 then 34 else 33)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) hfull rfl rfl ?_
  refine Go.alu (pc := 77) (ns := [(adr t.1 0), 213080]) (w := (adr t.1 213080)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.init (pc := 78) (o := 213080) (cnt := 1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) ⟨⟨1, by decide⟩, rfl, rfl⟩ rfl rfl ?_
  refine Go.alu (pc := 79) (ns := [(adr t.1 0), 213144]) (w := (adr t.1 213144)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.init (pc := 80) (o := 213144) (cnt := 1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) ⟨⟨1, by decide⟩, rfl, rfl⟩ rfl rfl ?_
  refine Go.alu (pc := 81) (ns := [(adr t.1 0), 213016]) (w := (adr t.1 213016)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.init (pc := 82) (o := 213016) (cnt := (if t.1.val % 2 = 0 then 34 else 33)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) hfull rfl rfl ?_
  refine Go.alu (pc := 83) (ns := [(adr t.1 0), 213088]) (w := (adr t.1 213088)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.init (pc := 84) (o := 213088) (cnt := 1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) ⟨⟨1, by decide⟩, rfl, rfl⟩ rfl rfl ?_
  refine Go.alu (pc := 85) (ns := [(adr t.1 0), 213152]) (w := (adr t.1 213152)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.init (pc := 86) (o := 213152) (cnt := 1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) ⟨⟨1, by decide⟩, rfl, rfl⟩ rfl rfl ?_
  refine Go.alu (pc := 87) (ns := [(adr t.1 0), 213024]) (w := (adr t.1 213024)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.init (pc := 88) (o := 213024) (cnt := (if t.1.val % 2 = 0 then 34 else 33)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) hfull rfl rfl ?_
  refine Go.alu (pc := 89) (ns := [(adr t.1 0), 213096]) (w := (adr t.1 213096)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.init (pc := 90) (o := 213096) (cnt := 1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) ⟨⟨1, by decide⟩, rfl, rfl⟩ rfl rfl ?_
  refine Go.alu (pc := 91) (ns := [(adr t.1 0), 213160]) (w := (adr t.1 213160)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.init (pc := 92) (o := 213160) (cnt := 1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) ⟨⟨1, by decide⟩, rfl, rfl⟩ rfl rfl ?_
  refine Go.alu (pc := 93) (ns := [(adr t.1 0), 213032]) (w := (adr t.1 213032)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.init (pc := 94) (o := 213032) (cnt := (if t.1.val % 2 = 0 then 34 else 33)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) hfull rfl rfl ?_
  refine Go.alu (pc := 95) (ns := [(adr t.1 0), 213104]) (w := (adr t.1 213104)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.init (pc := 96) (o := 213104) (cnt := 1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) ⟨⟨1, by decide⟩, rfl, rfl⟩ rfl rfl ?_
  refine Go.alu (pc := 97) (ns := [(adr t.1 0), 213168]) (w := (adr t.1 213168)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.init (pc := 98) (o := 213168) (cnt := 1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) ⟨⟨1, by decide⟩, rfl, rfl⟩ rfl rfl ?_
  refine Go.alu (pc := 99) (ns := [(adr t.1 0), 213040]) (w := (adr t.1 213040)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.sel (b' := [(71, (adr t.1 213040)), (51, 1), (49, (adr t.1 0)), (48, (if t.1.val % 2 = 0 then 34 else 33)), (17, 4294967293), (16, (ln t)), (14, 1), (11, (t.1 % 2)), (10, 2621440), (9, 2359296), (8, 2097152), (7, 1835008), (6, 1572864), (5, (k.arg 1)), (4, (k.arg 0)), (0, (t.1 % 2)), (3, t.1)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.init (pc := 100) (o := 213040) (cnt := (if t.1.val % 2 = 0 then 34 else 33)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) hfull rfl rfl ?_
  refine Go.alu (pc := 101) (ns := [(adr t.1 0), 213112]) (w := (adr t.1 213112)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.init (pc := 102) (o := 213112) (cnt := 1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) ⟨⟨1, by decide⟩, rfl, rfl⟩ rfl rfl ?_
  refine Go.alu (pc := 103) (ns := [(adr t.1 0), 213176]) (w := (adr t.1 213176)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.init (pc := 104) (o := 213176) (cnt := 1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) ⟨⟨1, by decide⟩, rfl, rfl⟩ rfl rfl ?_
  refine Go.alu (pc := 105) (ns := [(adr t.1 0), 213048]) (w := (adr t.1 213048)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.init (pc := 106) (o := 213048) (cnt := (if t.1.val % 2 = 0 then 34 else 33)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) hfull rfl rfl ?_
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
  refine Go.alu (pc := 126) (ns := [(k.arg 0)]) (w := (k.arg 0)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.clu (pc := 127) (r := 1) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.sel (b' := [(85, (k.arg 0)), (17, 4294967293), (16, (ln t)), (14, 1), (11, (t.1 % 2)), (10, 2621440), (9, 2359296), (8, 2097152), (7, 1835008), (6, 1572864), (5, (k.arg 1)), (0, (t.1 % 2)), (3, t.1)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.cluW (pc := 128) (r := 1) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.count (pc := 129) (g := 0) h rfl rfl (dV 0 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 130) (g := 1) h rfl rfl (dV 4 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 131) (g := 2) h rfl rfl (dV 8 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 132) (g := 3) h rfl rfl (dV 12 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 133) (g := 4) h rfl rfl (dV 16 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 134) (g := 5) h rfl rfl (dV 20 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 135) (g := 6) h rfl rfl (dV 24 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 136) (g := 7) h rfl rfl (dV 28 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 137) (g := 8) h rfl rfl (dV 32 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 138) (g := 9) h rfl rfl (dV 36 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 139) (g := 10) h rfl rfl (dV 40 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 140) (g := 11) h rfl rfl (dV 44 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 141) (g := 12) h rfl rfl (dV 48 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 142) (g := 13) h rfl rfl (dV 52 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 143) (g := 14) h rfl rfl (dV 56 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 144) (g := 15) h rfl rfl (dV 60 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 145) (g := 16) h rfl rfl (dV 64 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 146) (g := 17) h rfl rfl (dV 68 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 147) (g := 18) h rfl rfl (dV 72 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 148) (g := 19) h rfl rfl (dV 76 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 149) (g := 20) h rfl rfl (dV 80 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 150) (g := 21) h rfl rfl (dV 84 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 151) (g := 22) h rfl rfl (dV 88 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.sel (b' := [(108, (MoeGemmSecond.count k 22)), (107, (MoeGemmSecond.count k 21)), (106, (MoeGemmSecond.count k 20)), (105, (MoeGemmSecond.count k 19)), (104, (MoeGemmSecond.count k 18)), (103, (MoeGemmSecond.count k 17)), (102, (MoeGemmSecond.count k 16)), (101, (MoeGemmSecond.count k 15)), (100, (MoeGemmSecond.count k 14)), (99, (MoeGemmSecond.count k 13)), (98, (MoeGemmSecond.count k 12)), (97, (MoeGemmSecond.count k 11)), (96, (MoeGemmSecond.count k 10)), (95, (MoeGemmSecond.count k 9)), (94, (MoeGemmSecond.count k 8)), (93, (MoeGemmSecond.count k 7)), (92, (MoeGemmSecond.count k 6)), (91, (MoeGemmSecond.count k 5)), (90, (MoeGemmSecond.count k 4)), (89, (MoeGemmSecond.count k 3)), (88, (MoeGemmSecond.count k 2)), (87, (MoeGemmSecond.count k 1)), (86, (MoeGemmSecond.count k 0)), (85, (k.arg 0)), (17, 4294967293), (16, (ln t)), (14, 1), (11, (t.1 % 2)), (10, 2621440), (9, 2359296), (8, 2097152), (7, 1835008), (6, 1572864), (5, (k.arg 1)), (0, (t.1 % 2)), (3, t.1)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.count (pc := 152) (g := 23) h rfl rfl (dV 92 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 153) (g := 24) h rfl rfl (dV 96 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 154) (g := 25) h rfl rfl (dV 100 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 155) (g := 26) h rfl rfl (dV 104 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 156) (g := 27) h rfl rfl (dV 108 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 157) (g := 28) h rfl rfl (dV 112 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 158) (g := 29) h rfl rfl (dV 116 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 159) (g := 30) h rfl rfl (dV 120 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 160) (g := 31) h rfl rfl (dV 124 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.alu (pc := 161) (ns := [1, 2]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 162) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 163) (ns := [1, 1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 164) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := ((17, 4294967293) :: (16, (ln t)) :: (14, 1) :: (11, (t.1 % 2)) :: (10, 2621440) :: (5, (k.arg 1)) :: (3, t.1) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem s1n (h : Setup k d) {W : Nat} {e : Prop} [Decidable e] (hE : ¬e) (he : (if W = ln t then 1 else 0) = 0) (hW : W = Elected k t.1 (wp t)) (hw : t.2.val / 32 = 1)
    (cont : Go k d t n 499 (0 + 6) (0 + 4) ((17, 4294967293) :: (16, (ln t)) :: (14, 1) :: (11, (t.1 % 2)) :: (10, 2621440) :: (5, (k.arg 1)) :: (3, t.1) :: cnts k) F) :
    Go k d t (n + 66) 0 0 0 [(0, (t.1 % 2)), (1, t.2.val), (2, (ln t)), (3, t.1)] (start t.1 1 e ++ F) := by
  have ht := t.2.isLt; have hn := h.nthreads; have hA := arg_lt h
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
  refine Go.clu (pc := 7) (r := 0) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.cluW (pc := 8) (r := 0) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.alu (pc := 9) (ns := [(t.1 % 2)]) (w := (t.1 % 2)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 10) (ns := [t.2.val]) (w := t.2.val) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 11) (ns := [t.2.val, 5]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_shr_div (P := 32) (by decide)).trans (by omega)) ?_
  refine Go.shfl (pc := 12) (v := 1) (bv := 0) (arg := 1) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by omega) rfl ?_
  refine Go.alu (pc := 13) (ns := [(ln t)]) (w := (ln t)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 14) (ns := [1, 4294967292]) (w := 4294967293) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 15) (ns := [1, 2]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 16) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 17) (ns := [1, 1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 18) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 47) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 48) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 49) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 50) (W := W) (v := 0) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluNo (pc := 51) (h.text t) rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(44, W), (42, 0), (17, 4294967293), (16, (ln t)), (14, 1), (11, (t.1 % 2)), (10, 2621440), (9, 2359296), (8, 2097152), (7, 1835008), (6, 1572864), (5, (k.arg 1)), (4, (k.arg 0)), (0, (t.1 % 2)), (3, t.1)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 52) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 53) (ns := [0, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 54) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 126) (ns := [(k.arg 0)]) (w := (k.arg 0)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.clu (pc := 127) (r := 1) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.cluW (pc := 128) (r := 1) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.count (pc := 129) (g := 0) h rfl rfl (dV 0 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 130) (g := 1) h rfl rfl (dV 4 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 131) (g := 2) h rfl rfl (dV 8 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 132) (g := 3) h rfl rfl (dV 12 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 133) (g := 4) h rfl rfl (dV 16 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 134) (g := 5) h rfl rfl (dV 20 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 135) (g := 6) h rfl rfl (dV 24 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 136) (g := 7) h rfl rfl (dV 28 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 137) (g := 8) h rfl rfl (dV 32 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 138) (g := 9) h rfl rfl (dV 36 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 139) (g := 10) h rfl rfl (dV 40 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 140) (g := 11) h rfl rfl (dV 44 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 141) (g := 12) h rfl rfl (dV 48 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 142) (g := 13) h rfl rfl (dV 52 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 143) (g := 14) h rfl rfl (dV 56 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 144) (g := 15) h rfl rfl (dV 60 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 145) (g := 16) h rfl rfl (dV 64 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 146) (g := 17) h rfl rfl (dV 68 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.sel (b' := [(103, (MoeGemmSecond.count k 17)), (102, (MoeGemmSecond.count k 16)), (101, (MoeGemmSecond.count k 15)), (100, (MoeGemmSecond.count k 14)), (99, (MoeGemmSecond.count k 13)), (98, (MoeGemmSecond.count k 12)), (97, (MoeGemmSecond.count k 11)), (96, (MoeGemmSecond.count k 10)), (95, (MoeGemmSecond.count k 9)), (94, (MoeGemmSecond.count k 8)), (93, (MoeGemmSecond.count k 7)), (92, (MoeGemmSecond.count k 6)), (91, (MoeGemmSecond.count k 5)), (90, (MoeGemmSecond.count k 4)), (89, (MoeGemmSecond.count k 3)), (88, (MoeGemmSecond.count k 2)), (87, (MoeGemmSecond.count k 1)), (86, (MoeGemmSecond.count k 0)), (85, (k.arg 0)), (17, 4294967293), (16, (ln t)), (14, 1), (11, (t.1 % 2)), (10, 2621440), (9, 2359296), (8, 2097152), (7, 1835008), (6, 1572864), (5, (k.arg 1)), (0, (t.1 % 2)), (3, t.1)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.count (pc := 147) (g := 18) h rfl rfl (dV 72 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 148) (g := 19) h rfl rfl (dV 76 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 149) (g := 20) h rfl rfl (dV 80 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 150) (g := 21) h rfl rfl (dV 84 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 151) (g := 22) h rfl rfl (dV 88 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 152) (g := 23) h rfl rfl (dV 92 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 153) (g := 24) h rfl rfl (dV 96 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 154) (g := 25) h rfl rfl (dV 100 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 155) (g := 26) h rfl rfl (dV 104 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 156) (g := 27) h rfl rfl (dV 108 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 157) (g := 28) h rfl rfl (dV 112 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 158) (g := 29) h rfl rfl (dV 116 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 159) (g := 30) h rfl rfl (dV 120 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 160) (g := 31) h rfl rfl (dV 124 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.alu (pc := 161) (ns := [1, 2]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 162) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 163) (ns := [1, 1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 164) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := ((17, 4294967293) :: (16, (ln t)) :: (14, 1) :: (11, (t.1 % 2)) :: (10, 2621440) :: (5, (k.arg 1)) :: (3, t.1) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem s2 (h : Setup k d) {e : Prop} [Decidable e]  (hw : t.2.val / 32 = 2)
    (cont : Go k d t n 938 (0 + 6) (0 + 4) ((766, 0) :: (765, 0) :: (764, 0) :: (763, 0) :: (762, 0) :: (761, (16 * (ln t))) :: (760, t.1) :: (16, (ln t)) :: (14, 2) :: cnts k) F) :
    Go k d t (n + 66) 0 0 0 [(0, (t.1 % 2)), (1, t.2.val), (2, (ln t)), (3, t.1)] (start t.1 2 e ++ F) := by
  have ht := t.2.isLt; have hn := h.nthreads; have hA := arg_lt h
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
  refine Go.clu (pc := 7) (r := 0) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.cluW (pc := 8) (r := 0) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.alu (pc := 9) (ns := [(t.1 % 2)]) (w := (t.1 % 2)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 10) (ns := [t.2.val]) (w := t.2.val) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 11) (ns := [t.2.val, 5]) (w := 2) (h.text t) rfl rfl rfl rfl rfl ((a_shr_div (P := 32) (by decide)).trans (by omega)) ?_
  refine Go.shfl (pc := 12) (v := 2) (bv := 0) (arg := 2) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by omega) rfl ?_
  refine Go.alu (pc := 13) (ns := [(ln t)]) (w := (ln t)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 14) (ns := [2, 4294967292]) (w := 4294967294) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 15) (ns := [2, 2]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 16) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 122) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 123) (ns := [(adr t.1 0), 213232]) (w := (adr t.1 213232)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 124) (ns := [512]) (w := 512) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alloc (pc := 125) h rfl rfl (by first | rfl | omega) rfl (dA rfl (by omega) (by decide) rfl) rfl ?_
  refine Go.alu (pc := 126) (ns := [(k.arg 0)]) (w := (k.arg 0)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.clu (pc := 127) (r := 1) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.cluW (pc := 128) (r := 1) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.sel (b' := [(85, (k.arg 0)), (17, 4294967294), (16, (ln t)), (14, 2), (11, (t.1 % 2)), (10, 2621440), (9, 2359296), (8, 2097152), (7, 1835008), (6, 1572864), (5, (k.arg 1)), (0, (t.1 % 2)), (3, t.1)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.count (pc := 129) (g := 0) h rfl rfl (dV 0 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 130) (g := 1) h rfl rfl (dV 4 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 131) (g := 2) h rfl rfl (dV 8 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 132) (g := 3) h rfl rfl (dV 12 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 133) (g := 4) h rfl rfl (dV 16 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 134) (g := 5) h rfl rfl (dV 20 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 135) (g := 6) h rfl rfl (dV 24 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 136) (g := 7) h rfl rfl (dV 28 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 137) (g := 8) h rfl rfl (dV 32 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 138) (g := 9) h rfl rfl (dV 36 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 139) (g := 10) h rfl rfl (dV 40 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 140) (g := 11) h rfl rfl (dV 44 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 141) (g := 12) h rfl rfl (dV 48 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 142) (g := 13) h rfl rfl (dV 52 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 143) (g := 14) h rfl rfl (dV 56 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 144) (g := 15) h rfl rfl (dV 60 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 145) (g := 16) h rfl rfl (dV 64 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 146) (g := 17) h rfl rfl (dV 68 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 147) (g := 18) h rfl rfl (dV 72 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 148) (g := 19) h rfl rfl (dV 76 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 149) (g := 20) h rfl rfl (dV 80 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 150) (g := 21) h rfl rfl (dV 84 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 151) (g := 22) h rfl rfl (dV 88 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 152) (g := 23) h rfl rfl (dV 92 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.sel (b' := [(109, (MoeGemmSecond.count k 23)), (108, (MoeGemmSecond.count k 22)), (107, (MoeGemmSecond.count k 21)), (106, (MoeGemmSecond.count k 20)), (105, (MoeGemmSecond.count k 19)), (104, (MoeGemmSecond.count k 18)), (103, (MoeGemmSecond.count k 17)), (102, (MoeGemmSecond.count k 16)), (101, (MoeGemmSecond.count k 15)), (100, (MoeGemmSecond.count k 14)), (99, (MoeGemmSecond.count k 13)), (98, (MoeGemmSecond.count k 12)), (97, (MoeGemmSecond.count k 11)), (96, (MoeGemmSecond.count k 10)), (95, (MoeGemmSecond.count k 9)), (94, (MoeGemmSecond.count k 8)), (93, (MoeGemmSecond.count k 7)), (92, (MoeGemmSecond.count k 6)), (91, (MoeGemmSecond.count k 5)), (90, (MoeGemmSecond.count k 4)), (89, (MoeGemmSecond.count k 3)), (88, (MoeGemmSecond.count k 2)), (87, (MoeGemmSecond.count k 1)), (86, (MoeGemmSecond.count k 0)), (85, (k.arg 0)), (17, 4294967294), (16, (ln t)), (14, 2), (11, (t.1 % 2)), (10, 2621440), (9, 2359296), (8, 2097152), (7, 1835008), (6, 1572864), (5, (k.arg 1)), (0, (t.1 % 2)), (3, t.1)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.count (pc := 153) (g := 24) h rfl rfl (dV 96 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 154) (g := 25) h rfl rfl (dV 100 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 155) (g := 26) h rfl rfl (dV 104 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 156) (g := 27) h rfl rfl (dV 108 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 157) (g := 28) h rfl rfl (dV 112 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 158) (g := 29) h rfl rfl (dV 116 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 159) (g := 30) h rfl rfl (dV 120 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 160) (g := 31) h rfl rfl (dV 124 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.alu (pc := 161) (ns := [2, 2]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 162) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 929) (ns := [t.1]) (w := t.1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 930) (ns := [(ln t), 4]) (w := (16 * (ln t))) (h.text t) rfl rfl rfl rfl rfl ((a_shl (P := 16) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 931) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 932) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 933) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 934) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 935) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.jump (pc := 936) (h.text t) rfl rfl ?_
  refine Go.sel (b' := ((766, 0) :: (765, 0) :: (764, 0) :: (763, 0) :: (762, 0) :: (761, (16 * (ln t))) :: (760, t.1) :: (16, (ln t)) :: (14, 2) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem s3 (h : Setup k d) {e : Prop} [Decidable e]  (hw : t.2.val / 32 = 3)
    (cont : Go k d t n 1730 (0 + 5) (0 + 4) [(14, 3)] F) :
    Go k d t (n + 64) 0 0 0 [(0, (t.1 % 2)), (1, t.2.val), (2, (ln t)), (3, t.1)] (start t.1 3 e ++ F) := by
  have ht := t.2.isLt; have hn := h.nthreads; have hA := arg_lt h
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
  refine Go.clu (pc := 7) (r := 0) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.cluW (pc := 8) (r := 0) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.alu (pc := 9) (ns := [(t.1 % 2)]) (w := (t.1 % 2)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 10) (ns := [t.2.val]) (w := t.2.val) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 11) (ns := [t.2.val, 5]) (w := 3) (h.text t) rfl rfl rfl rfl rfl ((a_shr_div (P := 32) (by decide)).trans (by omega)) ?_
  refine Go.shfl (pc := 12) (v := 3) (bv := 0) (arg := 3) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by omega) rfl ?_
  refine Go.alu (pc := 13) (ns := [(ln t)]) (w := (ln t)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 14) (ns := [3, 4294967292]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 15) (ns := [3, 2]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 16) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 17) (ns := [3, 1]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 18) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 19) (ns := [3, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 20) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 126) (ns := [(k.arg 0)]) (w := (k.arg 0)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.clu (pc := 127) (r := 1) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.cluW (pc := 128) (r := 1) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.sel (b' := [(85, (k.arg 0)), (17, 4294967295), (16, (ln t)), (14, 3), (11, (t.1 % 2)), (10, 2621440), (9, 2359296), (8, 2097152), (7, 1835008), (6, 1572864), (5, (k.arg 1)), (0, (t.1 % 2)), (3, t.1)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.count (pc := 129) (g := 0) h rfl rfl (dV 0 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 130) (g := 1) h rfl rfl (dV 4 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 131) (g := 2) h rfl rfl (dV 8 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 132) (g := 3) h rfl rfl (dV 12 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 133) (g := 4) h rfl rfl (dV 16 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 134) (g := 5) h rfl rfl (dV 20 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 135) (g := 6) h rfl rfl (dV 24 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 136) (g := 7) h rfl rfl (dV 28 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 137) (g := 8) h rfl rfl (dV 32 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 138) (g := 9) h rfl rfl (dV 36 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 139) (g := 10) h rfl rfl (dV 40 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 140) (g := 11) h rfl rfl (dV 44 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 141) (g := 12) h rfl rfl (dV 48 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 142) (g := 13) h rfl rfl (dV 52 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 143) (g := 14) h rfl rfl (dV 56 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 144) (g := 15) h rfl rfl (dV 60 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 145) (g := 16) h rfl rfl (dV 64 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 146) (g := 17) h rfl rfl (dV 68 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 147) (g := 18) h rfl rfl (dV 72 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 148) (g := 19) h rfl rfl (dV 76 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 149) (g := 20) h rfl rfl (dV 80 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 150) (g := 21) h rfl rfl (dV 84 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 151) (g := 22) h rfl rfl (dV 88 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 152) (g := 23) h rfl rfl (dV 92 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.sel (b' := [(109, (MoeGemmSecond.count k 23)), (108, (MoeGemmSecond.count k 22)), (107, (MoeGemmSecond.count k 21)), (106, (MoeGemmSecond.count k 20)), (105, (MoeGemmSecond.count k 19)), (104, (MoeGemmSecond.count k 18)), (103, (MoeGemmSecond.count k 17)), (102, (MoeGemmSecond.count k 16)), (101, (MoeGemmSecond.count k 15)), (100, (MoeGemmSecond.count k 14)), (99, (MoeGemmSecond.count k 13)), (98, (MoeGemmSecond.count k 12)), (97, (MoeGemmSecond.count k 11)), (96, (MoeGemmSecond.count k 10)), (95, (MoeGemmSecond.count k 9)), (94, (MoeGemmSecond.count k 8)), (93, (MoeGemmSecond.count k 7)), (92, (MoeGemmSecond.count k 6)), (91, (MoeGemmSecond.count k 5)), (90, (MoeGemmSecond.count k 4)), (89, (MoeGemmSecond.count k 3)), (88, (MoeGemmSecond.count k 2)), (87, (MoeGemmSecond.count k 1)), (86, (MoeGemmSecond.count k 0)), (85, (k.arg 0)), (17, 4294967295), (16, (ln t)), (14, 3), (11, (t.1 % 2)), (10, 2621440), (9, 2359296), (8, 2097152), (7, 1835008), (6, 1572864), (5, (k.arg 1)), (0, (t.1 % 2)), (3, t.1)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.count (pc := 153) (g := 24) h rfl rfl (dV 96 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 154) (g := 25) h rfl rfl (dV 100 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 155) (g := 26) h rfl rfl (dV 104 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 156) (g := 27) h rfl rfl (dV 108 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 157) (g := 28) h rfl rfl (dV 112 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 158) (g := 29) h rfl rfl (dV 116 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 159) (g := 30) h rfl rfl (dV 120 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 160) (g := 31) h rfl rfl (dV 124 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.alu (pc := 161) (ns := [3, 2]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 162) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 163) (ns := [3, 1]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 164) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 165) (ns := [3, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 166) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1209) (ns := [4294967295, 3]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1210) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(14, 3)]) ⟨rfl, trivial⟩ ?_
  exact cont

theorem s4 (h : Setup k d) {e : Prop} [Decidable e]  {w : Nat} (hw5 : 4 ≤ w ∧ w < 8) (hw : t.2.val / 32 = w)
    (cont : Go k d t n 1211 (0 + 5) (0 + 4) ((17, (w - 4)) :: (16, (ln t)) :: (14, w) :: (10, 2621440) :: (5, (k.arg 1)) :: (3, t.1) :: cnts k) F) :
    Go k d t (n + 64) 0 0 0 [(0, (t.1 % 2)), (1, t.2.val), (2, (ln t)), (3, t.1)] (start t.1 w e ++ F) := by
  have ht := t.2.isLt; have hn := h.nthreads; have hA := arg_lt h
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
  refine Go.clu (pc := 7) (r := 0) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.cluW (pc := 8) (r := 0) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.alu (pc := 9) (ns := [(t.1 % 2)]) (w := (t.1 % 2)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 10) (ns := [t.2.val]) (w := t.2.val) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 11) (ns := [t.2.val, 5]) (w := w) (h.text t) rfl rfl rfl rfl rfl ((a_shr_div (P := 32) (by decide)).trans (by omega)) ?_
  refine Go.shfl (pc := 12) (v := w) (bv := 0) (arg := w) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by omega) rfl ?_
  refine Go.alu (pc := 13) (ns := [(ln t)]) (w := (ln t)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 14) (ns := [w, 4294967292]) (w := (w - 4)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 15) (ns := [w, 2]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_eq ..).trans (ind_zero (by omega))) ?_
  refine Go.past (pc := 16) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 17) (ns := [w, 1]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_eq ..).trans (ind_zero (by omega))) ?_
  refine Go.past (pc := 18) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 19) (ns := [w, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.taken (pc := 20) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 126) (ns := [(k.arg 0)]) (w := (k.arg 0)) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.clu (pc := 127) (r := 1) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.cluW (pc := 128) (r := 1) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.sel (b' := [(85, (k.arg 0)), (17, (w - 4)), (16, (ln t)), (14, w), (11, (t.1 % 2)), (10, 2621440), (9, 2359296), (8, 2097152), (7, 1835008), (6, 1572864), (5, (k.arg 1)), (0, (t.1 % 2)), (3, t.1)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.count (pc := 129) (g := 0) h rfl rfl (dV 0 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 130) (g := 1) h rfl rfl (dV 4 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 131) (g := 2) h rfl rfl (dV 8 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 132) (g := 3) h rfl rfl (dV 12 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 133) (g := 4) h rfl rfl (dV 16 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 134) (g := 5) h rfl rfl (dV 20 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 135) (g := 6) h rfl rfl (dV 24 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 136) (g := 7) h rfl rfl (dV 28 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 137) (g := 8) h rfl rfl (dV 32 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 138) (g := 9) h rfl rfl (dV 36 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 139) (g := 10) h rfl rfl (dV 40 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 140) (g := 11) h rfl rfl (dV 44 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 141) (g := 12) h rfl rfl (dV 48 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 142) (g := 13) h rfl rfl (dV 52 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 143) (g := 14) h rfl rfl (dV 56 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 144) (g := 15) h rfl rfl (dV 60 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 145) (g := 16) h rfl rfl (dV 64 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 146) (g := 17) h rfl rfl (dV 68 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 147) (g := 18) h rfl rfl (dV 72 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 148) (g := 19) h rfl rfl (dV 76 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 149) (g := 20) h rfl rfl (dV 80 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 150) (g := 21) h rfl rfl (dV 84 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 151) (g := 22) h rfl rfl (dV 88 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 152) (g := 23) h rfl rfl (dV 92 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.sel (b' := [(109, (MoeGemmSecond.count k 23)), (108, (MoeGemmSecond.count k 22)), (107, (MoeGemmSecond.count k 21)), (106, (MoeGemmSecond.count k 20)), (105, (MoeGemmSecond.count k 19)), (104, (MoeGemmSecond.count k 18)), (103, (MoeGemmSecond.count k 17)), (102, (MoeGemmSecond.count k 16)), (101, (MoeGemmSecond.count k 15)), (100, (MoeGemmSecond.count k 14)), (99, (MoeGemmSecond.count k 13)), (98, (MoeGemmSecond.count k 12)), (97, (MoeGemmSecond.count k 11)), (96, (MoeGemmSecond.count k 10)), (95, (MoeGemmSecond.count k 9)), (94, (MoeGemmSecond.count k 8)), (93, (MoeGemmSecond.count k 7)), (92, (MoeGemmSecond.count k 6)), (91, (MoeGemmSecond.count k 5)), (90, (MoeGemmSecond.count k 4)), (89, (MoeGemmSecond.count k 3)), (88, (MoeGemmSecond.count k 2)), (87, (MoeGemmSecond.count k 1)), (86, (MoeGemmSecond.count k 0)), (85, (k.arg 0)), (17, (w - 4)), (16, (ln t)), (14, w), (11, (t.1 % 2)), (10, 2621440), (9, 2359296), (8, 2097152), (7, 1835008), (6, 1572864), (5, (k.arg 1)), (0, (t.1 % 2)), (3, t.1)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.count (pc := 153) (g := 24) h rfl rfl (dV 96 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 154) (g := 25) h rfl rfl (dV 100 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 155) (g := 26) h rfl rfl (dV 104 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 156) (g := 27) h rfl rfl (dV 108 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 157) (g := 28) h rfl rfl (dV 112 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 158) (g := 29) h rfl rfl (dV 116 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 159) (g := 30) h rfl rfl (dV 120 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.count (pc := 160) (g := 31) h rfl rfl (dV 124 rfl (by omega) rfl) (by omega) (by omega) ?_
  refine Go.alu (pc := 161) (ns := [w, 2]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_eq ..).trans (ind_zero (by omega))) ?_
  refine Go.past (pc := 162) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 163) (ns := [w, 1]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_eq ..).trans (ind_zero (by omega))) ?_
  refine Go.past (pc := 164) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 165) (ns := [w, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.taken (pc := 166) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1209) (ns := [(w - 4), 3]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_gtu ..).trans (ind_zero (by omega))) ?_
  refine Go.past (pc := 1210) (h.text t) rfl rfl rfl rfl ?_
  refine Go.sel (b' := ((17, (w - 4)) :: (16, (ln t)) :: (14, w) :: (10, 2621440) :: (5, (k.arg 1)) :: (3, t.1) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem end0 (h : Setup k d) {m : Nat}
    (cont : Go k d t n 1738 (m + 4) (4 + 2) [] F) :
    Go k d t (n + 8) 1730 m 4 [(14, 0)] (fin 0 m ++ F) := by
  have e0 : ((0 : Nat) = 0) = True := eq_true rfl
  simp only [fin, e0, List.cons_append, List.nil_append, List.append_nil, List.append_assoc, ↓reduceIte]
  refine Go.bar (pc := 1730) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.clu (pc := 1731) (r := 2) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.cluW (pc := 1732) (r := 2) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.alu (pc := 1733) (ns := [0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1734) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1735) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1736) (ns := [512]) (w := 512) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.dealloc (pc := 1737) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.sel (b' := []) trivial ?_
  exact cont

theorem end1 (h : Setup k d) {m : Nat} {w : Nat} (hw : 0 < w ∧ w < 8)
    (cont : Go k d t n 1738 (m + 3) (4 + 2) [] F) :
    Go k d t (n + 5) 1730 m 4 [(14, w)] (fin w m ++ F) := by
  have e0 : ((w : Nat) = 0) = False := eq_false (by omega)
  simp only [fin, e0, List.cons_append, List.nil_append, List.append_nil, List.append_assoc, ↓reduceIte]
  refine Go.bar (pc := 1730) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.clu (pc := 1731) (r := 2) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.cluW (pc := 1732) (r := 2) h rfl rfl (by first | rfl | omega) rfl rfl rfl ?_
  refine Go.alu (pc := 1733) (ns := [w, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.taken (pc := 1734) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := []) trivial ?_
  exact cont

end
end Lachesis.MoeGemmSecond
