import Kernels.MoeGemmSecond.Walk

/-! # A step of the warp that multiplies

Written by `scripts/walk1.py`. -/

namespace Lachesis.MoeGemmSecond
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {n : Nat} {F : List Entry}

theorem w1_0nf (h : Setup k d) {m : Nat} {G it a P W : Nat} {e : Prop} [Decidable e] (hE : ¬e) (he : (if W = ln t then 1 else 0) = 0) (hW : W = Elected k t.1 (wp t)) (ha : a = 0) (hP : P = (2 * it + a) % 2) (hm : m = 6 + 8 * (16 * it + 8 * a + 0) + it)
    (cont : Go k d t n 613 (m + 8) 4 [(11, (k.arg 0)), (15, 1), (375, ((if ln t < 8 then 576 + 512 * ln t else 0))), (378, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (381, t.1), (380, (pre k G)), (384, G), (385, it), (418, (128 * (it % 2))), (419, (adr t.1 (8 * (it % 2) + 213184))), (420, 0), (382, 0), (383, P)] F) :
    Go k d t (n + 37) 529 m 4 [(11, (k.arg 0)), (15, 1), (375, ((if ln t < 8 then 576 + 512 * ln t else 0))), (378, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (381, t.1), (380, (pre k G)), (384, G), (385, it), (418, (128 * (it % 2))), (419, (adr t.1 (8 * (it % 2) + 213184))), (420, 0), (382, 0), (383, P)] (step1b e (16 * it + 8 * a + 0) ++ F) := by
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  have e0 : (16 * it + 8 * a + 0) % 8 = 0 := by omega
  have e1 : (16 * it + 8 * a + 0) / 8 = 2 * it + a := by omega
  have e2 : (16 * it + 8 * a + 0) / 16 = it := by omega
  have e3 : (16 * it + 8 * a + 0) % 4 = 0 := by omega
  have e4 : ((8 * a + 0 = 15) = False) := eq_false (by omega)
  have e5 : (16 * it + 8 * a + 0) % 16 = 8 * a + 0 := by omega
  simp only [step1b, only, hE, e0, e1, e2, e3, e4, e5, List.cons_append, List.nil_append, List.append_nil, List.append_assoc, ↓reduceIte]
  refine Go.shfl (pc := 529) (bv := 0) (arg := 576) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by split <;> omega) rfl ?_
  refine Go.shfl (pc := 530) (bv := 0) (arg := 4672) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by split <;> omega) rfl ?_
  refine Go.alu (pc := 531) (ns := [0, 3]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 532) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 533) (ns := [(adr t.1 0), 0]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 534) (ns := [(adr t.1 0), 212992]) (w := (adr t.1 212992)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 535) (ns := [10000000]) (w := 10000000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 536) (o := 212992) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.fence (pc := 537) h rfl rfl (by first | rfl | omega) ?_
  refine Go.fence (pc := 538) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 539) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 540) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 541) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 542) (W := W) (v := 0) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluNo (pc := 543) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 544) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 545) (ns := [0, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 546) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.wbar (pc := 562) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.alu (pc := 563) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 564) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 565) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 566) (W := W) (v := 0) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluNo (pc := 567) (h.text t) rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(453, W), (451, 0), (427, (adr t.1 0)), (423, 4672), (421, 576), (11, (k.arg 0)), (15, 1), (375, ((if ln t < 8 then 576 + 512 * ln t else 0))), (378, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (381, t.1), (380, (pre k G)), (384, G), (385, it), (418, (128 * (it % 2))), (419, (adr t.1 (8 * (it % 2) + 213184))), (420, 0), (382, 0), (383, P)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 568) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 569) (ns := [0, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 570) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.wbar (pc := 600) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.alu (pc := 601) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 602) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 603) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 604) (W := W) (v := 0) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluNo (pc := 605) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 606) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 607) (ns := [0, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 608) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.wbar (pc := 612) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := [(11, (k.arg 0)), (15, 1), (375, ((if ln t < 8 then 576 + 512 * ln t else 0))), (378, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (381, t.1), (380, (pre k G)), (384, G), (385, it), (418, (128 * (it % 2))), (419, (adr t.1 (8 * (it % 2) + 213184))), (420, 0), (382, 0), (383, P)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem w1_0n (h : Setup k d) {m : Nat} {G it a P W : Nat} {e : Prop} [Decidable e] (hE : ¬e) (he : (if W = ln t then 1 else 0) = 0) (hW : W = Elected k t.1 (wp t)) (ha : 0 < a ∧ a < 2) (hP : P = (2 * it + a) % 2) (hm : m = 6 + 8 * (16 * it + 8 * a + 0) + it)
    (cont : Go k d t n 613 (m + 8) 4 [(11, (k.arg 0)), (15, 1), (375, ((if ln t < 8 then 576 + 512 * ln t else 0))), (378, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (381, t.1), (380, (pre k G)), (384, G), (385, it), (418, (128 * (it % 2))), (419, (adr t.1 (8 * (it % 2) + 213184))), (420, (8 * a)), (382, 0), (383, P)] F) :
    Go k d t (n + 37) 529 m 4 [(11, (k.arg 0)), (15, 1), (375, ((if ln t < 8 then 576 + 512 * ln t else 0))), (378, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (381, t.1), (380, (pre k G)), (384, G), (385, it), (418, (128 * (it % 2))), (419, (adr t.1 (8 * (it % 2) + 213184))), (420, (8 * a)), (382, 0), (383, P)] (step1b e (16 * it + 8 * a + 0) ++ F) := by
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  have e0 : (16 * it + 8 * a + 0) % 8 = 0 := by omega
  have e1 : (16 * it + 8 * a + 0) / 8 = 2 * it + a := by omega
  have e2 : (16 * it + 8 * a + 0) / 16 = it := by omega
  have e3 : (16 * it + 8 * a + 0) % 4 = 0 := by omega
  have e4 : ((8 * a + 0 = 15) = False) := eq_false (by omega)
  have e5 : (16 * it + 8 * a + 0) % 16 = 8 * a + 0 := by omega
  simp only [step1b, only, hE, e0, e1, e2, e3, e4, e5, List.cons_append, List.nil_append, List.append_nil, List.append_assoc, ↓reduceIte]
  refine Go.shfl (pc := 529) (bv := 0) (arg := 576) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by split <;> omega) rfl ?_
  refine Go.shfl (pc := 530) (bv := 0) (arg := 4672) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by split <;> omega) rfl ?_
  refine Go.alu (pc := 531) (ns := [0, 3]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 532) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 533) (ns := [(adr t.1 0), 0]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 534) (ns := [(adr t.1 0), 212992]) (w := (adr t.1 212992)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 535) (ns := [10000000]) (w := 10000000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 536) (o := 212992) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.fence (pc := 537) h rfl rfl (by first | rfl | omega) ?_
  refine Go.fence (pc := 538) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 539) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 540) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 541) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 542) (W := W) (v := 0) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluNo (pc := 543) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 544) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 545) (ns := [0, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 546) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.wbar (pc := 562) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.alu (pc := 563) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 564) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 565) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 566) (W := W) (v := 0) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluNo (pc := 567) (h.text t) rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(453, W), (451, 0), (427, (adr t.1 0)), (423, 4672), (421, 576), (11, (k.arg 0)), (15, 1), (375, ((if ln t < 8 then 576 + 512 * ln t else 0))), (378, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (381, t.1), (380, (pre k G)), (384, G), (385, it), (418, (128 * (it % 2))), (419, (adr t.1 (8 * (it % 2) + 213184))), (420, (8 * a)), (382, 0), (383, P)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 568) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 569) (ns := [0, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 570) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.wbar (pc := 600) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.alu (pc := 601) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 602) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 603) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 604) (W := W) (v := 0) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluNo (pc := 605) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 606) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 607) (ns := [0, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 608) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.wbar (pc := 612) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := [(11, (k.arg 0)), (15, 1), (375, ((if ln t < 8 then 576 + 512 * ln t else 0))), (378, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (381, t.1), (380, (pre k G)), (384, G), (385, it), (418, (128 * (it % 2))), (419, (adr t.1 (8 * (it % 2) + 213184))), (420, (8 * a)), (382, 0), (383, P)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem w1_1n (h : Setup k d) {m : Nat} {G it a P W : Nat} {e : Prop} [Decidable e] (hE : ¬e) (he : (if W = ln t then 1 else 0) = 0) (hW : W = Elected k t.1 (wp t)) (ha : a < 2) (hP : P = (2 * it + a) % 2) (hm : m = 6 + 8 * (16 * it + 8 * a + 1) + it)
    (cont : Go k d t n 683 (m + 8) 4 [(494, P), (491, 1), (11, (k.arg 0)), (15, 1), (375, ((if ln t < 8 then 576 + 512 * ln t else 0))), (378, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (381, t.1), (380, (pre k G)), (384, G), (385, it), (418, (128 * (it % 2))), (419, (adr t.1 (8 * (it % 2) + 213184))), (420, (8 * a))] F) :
    Go k d t (n + 40) 613 m 4 [(11, (k.arg 0)), (15, 1), (375, ((if ln t < 8 then 576 + 512 * ln t else 0))), (378, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (381, t.1), (380, (pre k G)), (384, G), (385, it), (418, (128 * (it % 2))), (419, (adr t.1 (8 * (it % 2) + 213184))), (420, (8 * a)), (382, 0), (383, P)] (step1b e (16 * it + 8 * a + 1) ++ F) := by
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  have e0 : (16 * it + 8 * a + 1) % 8 = 1 := by omega
  have e1 : (16 * it + 8 * a + 1) / 8 = 2 * it + a := by omega
  have e2 : (16 * it + 8 * a + 1) / 16 = it := by omega
  have e3 : (16 * it + 8 * a + 1) % 4 = 1 := by omega
  have e4 : ((8 * a + 1 = 15) = False) := eq_false (by omega)
  have e5 : (16 * it + 8 * a + 1) % 16 = 8 * a + 1 := by omega
  have e6 : ((1 : Nat) = 0) = False := eq_false (by decide)
  simp only [step1b, only, hE, e0, e1, e2, e3, e4, e5, e6, List.cons_append, List.nil_append, List.append_nil, List.append_assoc, ↓reduceIte]
  refine Go.alu (pc := 613) (ns := [0, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 614) (ns := [0, 1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 615) (ns := [0, 1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 616) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 617) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 618) (ns := [P, 0]) (w := P) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.shfl (pc := 619) (bv := 1) (arg := 1088) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by split <;> omega) rfl ?_
  refine Go.shfl (pc := 620) (bv := 1) (arg := 5696) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by split <;> omega) rfl ?_
  refine Go.alu (pc := 621) (ns := [1, 3]) (w := 8) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 622) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 623) (ns := [(adr t.1 0), 8]) (w := (adr t.1 8)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 624) (ns := [(adr t.1 8), 212992]) (w := (adr t.1 213000)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 625) (ns := [10000000]) (w := 10000000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 626) (o := 213000) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.fence (pc := 627) h rfl rfl (by first | rfl | omega) ?_
  refine Go.fence (pc := 628) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 629) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 630) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 631) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 632) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 633) (W := W) (v := 0) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluNo (pc := 634) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 635) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wbar (pc := 636) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := [(506, 0), (505, 4294967295), (501, (adr t.1 8)), (497, 5696), (495, 1088), (494, P), (491, 1), (11, (k.arg 0)), (15, 1), (375, ((if ln t < 8 then 576 + 512 * ln t else 0))), (378, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (381, t.1), (380, (pre k G)), (384, G), (385, it), (418, (128 * (it % 2))), (419, (adr t.1 (8 * (it % 2) + 213184))), (420, (8 * a))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 637) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 638) (W := W) (v := 0) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluNo (pc := 639) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 640) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 641) (ns := [0, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 642) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.wbar (pc := 670) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.alu (pc := 671) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 672) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 673) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 674) (W := W) (v := 0) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluNo (pc := 675) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 676) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 677) (ns := [0, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 678) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.wbar (pc := 682) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := [(494, P), (491, 1), (11, (k.arg 0)), (15, 1), (375, ((if ln t < 8 then 576 + 512 * ln t else 0))), (378, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (381, t.1), (380, (pre k G)), (384, G), (385, it), (418, (128 * (it % 2))), (419, (adr t.1 (8 * (it % 2) + 213184))), (420, (8 * a))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem w1_2n (h : Setup k d) {m : Nat} {G it a P W : Nat} {e : Prop} [Decidable e] (hE : ¬e) (he : (if W = ln t then 1 else 0) = 0) (hW : W = Elected k t.1 (wp t)) (ha : a < 2) (hP : P = (2 * it + a) % 2) (hm : m = 6 + 8 * (16 * it + 8 * a + 2) + it)
    (cont : Go k d t n 753 (m + 8) 4 [(551, P), (548, 2), (11, (k.arg 0)), (15, 1), (375, ((if ln t < 8 then 576 + 512 * ln t else 0))), (378, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (381, t.1), (380, (pre k G)), (384, G), (385, it), (418, (128 * (it % 2))), (419, (adr t.1 (8 * (it % 2) + 213184))), (420, (8 * a))] F) :
    Go k d t (n + 40) 683 m 4 [(11, (k.arg 0)), (15, 1), (375, ((if ln t < 8 then 576 + 512 * ln t else 0))), (378, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (381, t.1), (380, (pre k G)), (384, G), (385, it), (418, (128 * (it % 2))), (419, (adr t.1 (8 * (it % 2) + 213184))), (420, (8 * a)), (491, 1), (494, P)] (step1b e (16 * it + 8 * a + 2) ++ F) := by
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  have e0 : (16 * it + 8 * a + 2) % 8 = 2 := by omega
  have e1 : (16 * it + 8 * a + 2) / 8 = 2 * it + a := by omega
  have e2 : (16 * it + 8 * a + 2) / 16 = it := by omega
  have e3 : (16 * it + 8 * a + 2) % 4 = 2 := by omega
  have e4 : ((8 * a + 2 = 15) = False) := eq_false (by omega)
  have e5 : (16 * it + 8 * a + 2) % 16 = 8 * a + 2 := by omega
  have e6 : ((2 : Nat) = 0) = False := eq_false (by decide)
  simp only [step1b, only, hE, e0, e1, e2, e3, e4, e5, e6, List.cons_append, List.nil_append, List.append_nil, List.append_assoc, ↓reduceIte]
  refine Go.alu (pc := 683) (ns := [1, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 684) (ns := [1, 1]) (w := 2) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 685) (ns := [0, 2, 0]) (w := 2) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 686) (ns := [2, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 687) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 688) (ns := [P, 0]) (w := P) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.shfl (pc := 689) (bv := 2) (arg := 1600) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by split <;> omega) rfl ?_
  refine Go.shfl (pc := 690) (bv := 2) (arg := 6720) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by split <;> omega) rfl ?_
  refine Go.alu (pc := 691) (ns := [2, 3]) (w := 16) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 692) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 693) (ns := [(adr t.1 0), 16]) (w := (adr t.1 16)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 694) (ns := [(adr t.1 16), 212992]) (w := (adr t.1 213008)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 695) (ns := [10000000]) (w := 10000000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 696) (o := 213008) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.fence (pc := 697) h rfl rfl (by first | rfl | omega) ?_
  refine Go.fence (pc := 698) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 699) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 700) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 701) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 702) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 703) (W := W) (v := 0) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluNo (pc := 704) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 705) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wbar (pc := 706) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := [(563, 0), (562, 4294967295), (558, (adr t.1 16)), (554, 6720), (552, 1600), (551, P), (548, 2), (11, (k.arg 0)), (15, 1), (375, ((if ln t < 8 then 576 + 512 * ln t else 0))), (378, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (381, t.1), (380, (pre k G)), (384, G), (385, it), (418, (128 * (it % 2))), (419, (adr t.1 (8 * (it % 2) + 213184))), (420, (8 * a))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 707) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 708) (W := W) (v := 0) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluNo (pc := 709) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 710) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 711) (ns := [0, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 712) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.wbar (pc := 740) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.alu (pc := 741) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 742) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 743) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 744) (W := W) (v := 0) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluNo (pc := 745) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 746) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 747) (ns := [0, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 748) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.wbar (pc := 752) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := [(551, P), (548, 2), (11, (k.arg 0)), (15, 1), (375, ((if ln t < 8 then 576 + 512 * ln t else 0))), (378, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (381, t.1), (380, (pre k G)), (384, G), (385, it), (418, (128 * (it % 2))), (419, (adr t.1 (8 * (it % 2) + 213184))), (420, (8 * a))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem w1_3n (h : Setup k d) {m : Nat} {G it a P W : Nat} {e : Prop} [Decidable e] (hE : ¬e) (he : (if W = ln t then 1 else 0) = 0) (hW : W = Elected k t.1 (wp t)) (ha : a < 2) (hP : P = (2 * it + a) % 2) (hm : m = 6 + 8 * (16 * it + 8 * a + 3) + it)
    (cont : Go k d t n 835 (m + 8) 4 [(608, P), (605, 3), (11, (k.arg 0)), (15, 1), (375, ((if ln t < 8 then 576 + 512 * ln t else 0))), (378, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (381, t.1), (380, (pre k G)), (384, G), (385, it), (418, (128 * (it % 2))), (419, (adr t.1 (8 * (it % 2) + 213184))), (420, (8 * a))] F) :
    Go k d t (n + 42) 753 m 4 [(11, (k.arg 0)), (15, 1), (375, ((if ln t < 8 then 576 + 512 * ln t else 0))), (378, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (381, t.1), (380, (pre k G)), (384, G), (385, it), (418, (128 * (it % 2))), (419, (adr t.1 (8 * (it % 2) + 213184))), (420, (8 * a)), (548, 2), (551, P)] (step1b e (16 * it + 8 * a + 3) ++ F) := by
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  have e0 : (16 * it + 8 * a + 3) % 8 = 3 := by omega
  have e1 : (16 * it + 8 * a + 3) / 8 = 2 * it + a := by omega
  have e2 : (16 * it + 8 * a + 3) / 16 = it := by omega
  have e3 : (16 * it + 8 * a + 3) % 4 = 3 := by omega
  have e4 : ((8 * a + 3 = 15) = False) := eq_false (by omega)
  have e5 : (16 * it + 8 * a + 3) % 16 = 8 * a + 3 := by omega
  have e6 : ((3 : Nat) = 0) = False := eq_false (by decide)
  simp only [step1b, only, hE, e0, e1, e2, e3, e4, e5, e6, List.cons_append, List.nil_append, List.append_nil, List.append_assoc, ↓reduceIte]
  refine Go.alu (pc := 753) (ns := [2, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 754) (ns := [2, 1]) (w := 3) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 755) (ns := [0, 3, 0]) (w := 3) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 756) (ns := [3, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 757) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 758) (ns := [P, 0]) (w := P) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.shfl (pc := 759) (bv := 3) (arg := 2112) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by split <;> omega) rfl ?_
  refine Go.shfl (pc := 760) (bv := 3) (arg := 7744) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by split <;> omega) rfl ?_
  refine Go.alu (pc := 761) (ns := [3, 3]) (w := 24) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 762) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 763) (ns := [(adr t.1 0), 24]) (w := (adr t.1 24)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 764) (ns := [(adr t.1 24), 212992]) (w := (adr t.1 213016)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 765) (ns := [10000000]) (w := 10000000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 766) (o := 213016) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.fence (pc := 767) h rfl rfl (by first | rfl | omega) ?_
  refine Go.fence (pc := 768) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 769) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 770) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 771) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 772) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 773) (W := W) (v := 0) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluNo (pc := 774) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 775) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wbar (pc := 776) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := [(620, 0), (619, 4294967295), (615, (adr t.1 24)), (611, 7744), (609, 2112), (608, P), (605, 3), (11, (k.arg 0)), (15, 1), (375, ((if ln t < 8 then 576 + 512 * ln t else 0))), (378, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (381, t.1), (380, (pre k G)), (384, G), (385, it), (418, (128 * (it % 2))), (419, (adr t.1 (8 * (it % 2) + 213184))), (420, (8 * a))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 777) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 778) (W := W) (v := 0) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluNo (pc := 779) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 780) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 781) (ns := [0, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 782) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.wbar (pc := 810) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.alu (pc := 811) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 812) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 813) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 814) (W := W) (v := 0) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluNo (pc := 815) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 816) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 817) (ns := [0, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 818) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 822) (ns := [(8 * a), 12]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.taken (pc := 823) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.wbar (pc := 834) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := [(608, P), (605, 3), (11, (k.arg 0)), (15, 1), (375, ((if ln t < 8 then 576 + 512 * ln t else 0))), (378, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (381, t.1), (380, (pre k G)), (384, G), (385, it), (418, (128 * (it % 2))), (419, (adr t.1 (8 * (it % 2) + 213184))), (420, (8 * a))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

end
end Lachesis.MoeGemmSecond
