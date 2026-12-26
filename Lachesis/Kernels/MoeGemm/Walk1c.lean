import Kernels.MoeGemm.Walk

/-! # A step of the warp that multiplies

Written by `scripts/walk1.py`. -/

namespace Lachesis.MoeGemm
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {n : Nat} {F : List Entry}

theorem w1_0nf (h : Setup k d) {m : Nat} {G it a P W : Nat} {e : Prop} [Decidable e] (hE : ¬e) (he : (if W = ln t then 1 else 0) = 0) (hW : W = Elected k t.1 (wp t)) (ha : a = 0) (hP : P = (7 * it + a) % 2) (hm : m = 6 + 8 * (56 * it + 8 * a + 0) + it)
    (cont : Go k d t n 615 (m + 8) 4 [(11, (k.arg 0)), (15, 1), (377, ((if ln t < 8 then 576 + 512 * ln t else 0))), (380, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (383, t.1), (382, (pre k G)), (386, G), (387, it), (420, (128 * (it % 2))), (421, (adr t.1 (8 * (it % 2) + 213184))), (422, 0), (384, 0), (385, P)] F) :
    Go k d t (n + 37) 531 m 4 [(11, (k.arg 0)), (15, 1), (377, ((if ln t < 8 then 576 + 512 * ln t else 0))), (380, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (383, t.1), (382, (pre k G)), (386, G), (387, it), (420, (128 * (it % 2))), (421, (adr t.1 (8 * (it % 2) + 213184))), (422, 0), (384, 0), (385, P)] (step1b e (56 * it + 8 * a + 0) ++ F) := by
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  have e0 : (56 * it + 8 * a + 0) % 8 = 0 := by omega
  have e1 : (56 * it + 8 * a + 0) / 8 = 7 * it + a := by omega
  have e2 : (56 * it + 8 * a + 0) / 56 = it := by omega
  have e3 : (56 * it + 8 * a + 0) % 4 = 0 := by omega
  have e4 : ((8 * a + 0 = 55) = False) := eq_false (by omega)
  have e5 : (56 * it + 8 * a + 0) % 56 = 8 * a + 0 := by omega
  simp only [step1b, only, hE, e0, e1, e2, e3, e4, e5, List.cons_append, List.nil_append, List.append_nil, List.append_assoc, ↓reduceIte]
  refine Go.shfl (pc := 531) (bv := 0) (arg := 576) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by split <;> omega) rfl ?_
  refine Go.shfl (pc := 532) (bv := 0) (arg := 4672) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by split <;> omega) rfl ?_
  refine Go.alu (pc := 533) (ns := [0, 3]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 534) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 535) (ns := [(adr t.1 0), 0]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 536) (ns := [(adr t.1 0), 212992]) (w := (adr t.1 212992)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 537) (ns := [10000000]) (w := 10000000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 538) (o := 212992) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.fence (pc := 539) h rfl rfl (by first | rfl | omega) ?_
  refine Go.fence (pc := 540) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 541) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 542) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 543) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 544) (W := W) (v := 0) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluNo (pc := 545) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 546) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 547) (ns := [0, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 548) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.wbar (pc := 564) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.alu (pc := 565) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 566) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 567) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 568) (W := W) (v := 0) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluNo (pc := 569) (h.text t) rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(455, W), (453, 0), (429, (adr t.1 0)), (425, 4672), (423, 576), (11, (k.arg 0)), (15, 1), (377, ((if ln t < 8 then 576 + 512 * ln t else 0))), (380, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (383, t.1), (382, (pre k G)), (386, G), (387, it), (420, (128 * (it % 2))), (421, (adr t.1 (8 * (it % 2) + 213184))), (422, 0), (384, 0), (385, P)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 570) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 571) (ns := [0, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 572) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.wbar (pc := 602) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.alu (pc := 603) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 604) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 605) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 606) (W := W) (v := 0) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluNo (pc := 607) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 608) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 609) (ns := [0, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 610) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.wbar (pc := 614) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := [(11, (k.arg 0)), (15, 1), (377, ((if ln t < 8 then 576 + 512 * ln t else 0))), (380, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (383, t.1), (382, (pre k G)), (386, G), (387, it), (420, (128 * (it % 2))), (421, (adr t.1 (8 * (it % 2) + 213184))), (422, 0), (384, 0), (385, P)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem w1_0n (h : Setup k d) {m : Nat} {G it a P W : Nat} {e : Prop} [Decidable e] (hE : ¬e) (he : (if W = ln t then 1 else 0) = 0) (hW : W = Elected k t.1 (wp t)) (ha : 0 < a ∧ a < 7) (hP : P = (7 * it + a) % 2) (hm : m = 6 + 8 * (56 * it + 8 * a + 0) + it)
    (cont : Go k d t n 615 (m + 8) 4 [(11, (k.arg 0)), (15, 1), (377, ((if ln t < 8 then 576 + 512 * ln t else 0))), (380, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (383, t.1), (382, (pre k G)), (386, G), (387, it), (420, (128 * (it % 2))), (421, (adr t.1 (8 * (it % 2) + 213184))), (422, (8 * a)), (384, 0), (385, P)] F) :
    Go k d t (n + 37) 531 m 4 [(11, (k.arg 0)), (15, 1), (377, ((if ln t < 8 then 576 + 512 * ln t else 0))), (380, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (383, t.1), (382, (pre k G)), (386, G), (387, it), (420, (128 * (it % 2))), (421, (adr t.1 (8 * (it % 2) + 213184))), (422, (8 * a)), (384, 0), (385, P)] (step1b e (56 * it + 8 * a + 0) ++ F) := by
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  have e0 : (56 * it + 8 * a + 0) % 8 = 0 := by omega
  have e1 : (56 * it + 8 * a + 0) / 8 = 7 * it + a := by omega
  have e2 : (56 * it + 8 * a + 0) / 56 = it := by omega
  have e3 : (56 * it + 8 * a + 0) % 4 = 0 := by omega
  have e4 : ((8 * a + 0 = 55) = False) := eq_false (by omega)
  have e5 : (56 * it + 8 * a + 0) % 56 = 8 * a + 0 := by omega
  simp only [step1b, only, hE, e0, e1, e2, e3, e4, e5, List.cons_append, List.nil_append, List.append_nil, List.append_assoc, ↓reduceIte]
  refine Go.shfl (pc := 531) (bv := 0) (arg := 576) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by split <;> omega) rfl ?_
  refine Go.shfl (pc := 532) (bv := 0) (arg := 4672) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by split <;> omega) rfl ?_
  refine Go.alu (pc := 533) (ns := [0, 3]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 534) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 535) (ns := [(adr t.1 0), 0]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 536) (ns := [(adr t.1 0), 212992]) (w := (adr t.1 212992)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 537) (ns := [10000000]) (w := 10000000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 538) (o := 212992) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.fence (pc := 539) h rfl rfl (by first | rfl | omega) ?_
  refine Go.fence (pc := 540) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 541) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 542) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 543) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 544) (W := W) (v := 0) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluNo (pc := 545) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 546) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 547) (ns := [0, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 548) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.wbar (pc := 564) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.alu (pc := 565) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 566) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 567) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 568) (W := W) (v := 0) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluNo (pc := 569) (h.text t) rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(455, W), (453, 0), (429, (adr t.1 0)), (425, 4672), (423, 576), (11, (k.arg 0)), (15, 1), (377, ((if ln t < 8 then 576 + 512 * ln t else 0))), (380, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (383, t.1), (382, (pre k G)), (386, G), (387, it), (420, (128 * (it % 2))), (421, (adr t.1 (8 * (it % 2) + 213184))), (422, (8 * a)), (384, 0), (385, P)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 570) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 571) (ns := [0, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 572) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.wbar (pc := 602) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.alu (pc := 603) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 604) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 605) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 606) (W := W) (v := 0) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluNo (pc := 607) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 608) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 609) (ns := [0, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 610) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.wbar (pc := 614) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := [(11, (k.arg 0)), (15, 1), (377, ((if ln t < 8 then 576 + 512 * ln t else 0))), (380, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (383, t.1), (382, (pre k G)), (386, G), (387, it), (420, (128 * (it % 2))), (421, (adr t.1 (8 * (it % 2) + 213184))), (422, (8 * a)), (384, 0), (385, P)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem w1_1n (h : Setup k d) {m : Nat} {G it a P W : Nat} {e : Prop} [Decidable e] (hE : ¬e) (he : (if W = ln t then 1 else 0) = 0) (hW : W = Elected k t.1 (wp t)) (ha : a < 7) (hP : P = (7 * it + a) % 2) (hm : m = 6 + 8 * (56 * it + 8 * a + 1) + it)
    (cont : Go k d t n 685 (m + 8) 4 [(496, P), (493, 1), (11, (k.arg 0)), (15, 1), (377, ((if ln t < 8 then 576 + 512 * ln t else 0))), (380, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (383, t.1), (382, (pre k G)), (386, G), (387, it), (420, (128 * (it % 2))), (421, (adr t.1 (8 * (it % 2) + 213184))), (422, (8 * a))] F) :
    Go k d t (n + 40) 615 m 4 [(11, (k.arg 0)), (15, 1), (377, ((if ln t < 8 then 576 + 512 * ln t else 0))), (380, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (383, t.1), (382, (pre k G)), (386, G), (387, it), (420, (128 * (it % 2))), (421, (adr t.1 (8 * (it % 2) + 213184))), (422, (8 * a)), (384, 0), (385, P)] (step1b e (56 * it + 8 * a + 1) ++ F) := by
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  have e0 : (56 * it + 8 * a + 1) % 8 = 1 := by omega
  have e1 : (56 * it + 8 * a + 1) / 8 = 7 * it + a := by omega
  have e2 : (56 * it + 8 * a + 1) / 56 = it := by omega
  have e3 : (56 * it + 8 * a + 1) % 4 = 1 := by omega
  have e4 : ((8 * a + 1 = 55) = False) := eq_false (by omega)
  have e5 : (56 * it + 8 * a + 1) % 56 = 8 * a + 1 := by omega
  have e6 : ((1 : Nat) = 0) = False := eq_false (by decide)
  simp only [step1b, only, hE, e0, e1, e2, e3, e4, e5, e6, List.cons_append, List.nil_append, List.append_nil, List.append_assoc, ↓reduceIte]
  refine Go.alu (pc := 615) (ns := [0, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 616) (ns := [0, 1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 617) (ns := [0, 1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 618) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 619) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 620) (ns := [P, 0]) (w := P) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.shfl (pc := 621) (bv := 1) (arg := 1088) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by split <;> omega) rfl ?_
  refine Go.shfl (pc := 622) (bv := 1) (arg := 5696) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by split <;> omega) rfl ?_
  refine Go.alu (pc := 623) (ns := [1, 3]) (w := 8) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 624) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 625) (ns := [(adr t.1 0), 8]) (w := (adr t.1 8)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 626) (ns := [(adr t.1 8), 212992]) (w := (adr t.1 213000)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 627) (ns := [10000000]) (w := 10000000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 628) (o := 213000) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.fence (pc := 629) h rfl rfl (by first | rfl | omega) ?_
  refine Go.fence (pc := 630) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 631) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 632) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 633) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 634) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 635) (W := W) (v := 0) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluNo (pc := 636) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 637) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wbar (pc := 638) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := [(508, 0), (507, 4294967295), (503, (adr t.1 8)), (499, 5696), (497, 1088), (496, P), (493, 1), (11, (k.arg 0)), (15, 1), (377, ((if ln t < 8 then 576 + 512 * ln t else 0))), (380, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (383, t.1), (382, (pre k G)), (386, G), (387, it), (420, (128 * (it % 2))), (421, (adr t.1 (8 * (it % 2) + 213184))), (422, (8 * a))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 639) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 640) (W := W) (v := 0) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluNo (pc := 641) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 642) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 643) (ns := [0, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 644) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.wbar (pc := 672) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.alu (pc := 673) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 674) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 675) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 676) (W := W) (v := 0) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluNo (pc := 677) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 678) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 679) (ns := [0, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 680) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.wbar (pc := 684) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := [(496, P), (493, 1), (11, (k.arg 0)), (15, 1), (377, ((if ln t < 8 then 576 + 512 * ln t else 0))), (380, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (383, t.1), (382, (pre k G)), (386, G), (387, it), (420, (128 * (it % 2))), (421, (adr t.1 (8 * (it % 2) + 213184))), (422, (8 * a))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem w1_2n (h : Setup k d) {m : Nat} {G it a P W : Nat} {e : Prop} [Decidable e] (hE : ¬e) (he : (if W = ln t then 1 else 0) = 0) (hW : W = Elected k t.1 (wp t)) (ha : a < 7) (hP : P = (7 * it + a) % 2) (hm : m = 6 + 8 * (56 * it + 8 * a + 2) + it)
    (cont : Go k d t n 755 (m + 8) 4 [(553, P), (550, 2), (11, (k.arg 0)), (15, 1), (377, ((if ln t < 8 then 576 + 512 * ln t else 0))), (380, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (383, t.1), (382, (pre k G)), (386, G), (387, it), (420, (128 * (it % 2))), (421, (adr t.1 (8 * (it % 2) + 213184))), (422, (8 * a))] F) :
    Go k d t (n + 40) 685 m 4 [(11, (k.arg 0)), (15, 1), (377, ((if ln t < 8 then 576 + 512 * ln t else 0))), (380, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (383, t.1), (382, (pre k G)), (386, G), (387, it), (420, (128 * (it % 2))), (421, (adr t.1 (8 * (it % 2) + 213184))), (422, (8 * a)), (493, 1), (496, P)] (step1b e (56 * it + 8 * a + 2) ++ F) := by
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  have e0 : (56 * it + 8 * a + 2) % 8 = 2 := by omega
  have e1 : (56 * it + 8 * a + 2) / 8 = 7 * it + a := by omega
  have e2 : (56 * it + 8 * a + 2) / 56 = it := by omega
  have e3 : (56 * it + 8 * a + 2) % 4 = 2 := by omega
  have e4 : ((8 * a + 2 = 55) = False) := eq_false (by omega)
  have e5 : (56 * it + 8 * a + 2) % 56 = 8 * a + 2 := by omega
  have e6 : ((2 : Nat) = 0) = False := eq_false (by decide)
  simp only [step1b, only, hE, e0, e1, e2, e3, e4, e5, e6, List.cons_append, List.nil_append, List.append_nil, List.append_assoc, ↓reduceIte]
  refine Go.alu (pc := 685) (ns := [1, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 686) (ns := [1, 1]) (w := 2) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 687) (ns := [0, 2, 0]) (w := 2) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 688) (ns := [2, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 689) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 690) (ns := [P, 0]) (w := P) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.shfl (pc := 691) (bv := 2) (arg := 1600) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by split <;> omega) rfl ?_
  refine Go.shfl (pc := 692) (bv := 2) (arg := 6720) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by split <;> omega) rfl ?_
  refine Go.alu (pc := 693) (ns := [2, 3]) (w := 16) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 694) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 695) (ns := [(adr t.1 0), 16]) (w := (adr t.1 16)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 696) (ns := [(adr t.1 16), 212992]) (w := (adr t.1 213008)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 697) (ns := [10000000]) (w := 10000000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 698) (o := 213008) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.fence (pc := 699) h rfl rfl (by first | rfl | omega) ?_
  refine Go.fence (pc := 700) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 701) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 702) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 703) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 704) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 705) (W := W) (v := 0) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluNo (pc := 706) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 707) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wbar (pc := 708) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := [(565, 0), (564, 4294967295), (560, (adr t.1 16)), (556, 6720), (554, 1600), (553, P), (550, 2), (11, (k.arg 0)), (15, 1), (377, ((if ln t < 8 then 576 + 512 * ln t else 0))), (380, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (383, t.1), (382, (pre k G)), (386, G), (387, it), (420, (128 * (it % 2))), (421, (adr t.1 (8 * (it % 2) + 213184))), (422, (8 * a))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 709) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 710) (W := W) (v := 0) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluNo (pc := 711) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 712) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 713) (ns := [0, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 714) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.wbar (pc := 742) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.alu (pc := 743) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 744) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 745) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 746) (W := W) (v := 0) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluNo (pc := 747) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 748) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 749) (ns := [0, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 750) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.wbar (pc := 754) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := [(553, P), (550, 2), (11, (k.arg 0)), (15, 1), (377, ((if ln t < 8 then 576 + 512 * ln t else 0))), (380, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (383, t.1), (382, (pre k G)), (386, G), (387, it), (420, (128 * (it % 2))), (421, (adr t.1 (8 * (it % 2) + 213184))), (422, (8 * a))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem w1_3n (h : Setup k d) {m : Nat} {G it a P W : Nat} {e : Prop} [Decidable e] (hE : ¬e) (he : (if W = ln t then 1 else 0) = 0) (hW : W = Elected k t.1 (wp t)) (ha : a < 7) (hP : P = (7 * it + a) % 2) (hm : m = 6 + 8 * (56 * it + 8 * a + 3) + it)
    (cont : Go k d t n 837 (m + 8) 4 [(610, P), (607, 3), (11, (k.arg 0)), (15, 1), (377, ((if ln t < 8 then 576 + 512 * ln t else 0))), (380, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (383, t.1), (382, (pre k G)), (386, G), (387, it), (420, (128 * (it % 2))), (421, (adr t.1 (8 * (it % 2) + 213184))), (422, (8 * a))] F) :
    Go k d t (n + 42) 755 m 4 [(11, (k.arg 0)), (15, 1), (377, ((if ln t < 8 then 576 + 512 * ln t else 0))), (380, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (383, t.1), (382, (pre k G)), (386, G), (387, it), (420, (128 * (it % 2))), (421, (adr t.1 (8 * (it % 2) + 213184))), (422, (8 * a)), (550, 2), (553, P)] (step1b e (56 * it + 8 * a + 3) ++ F) := by
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  have e0 : (56 * it + 8 * a + 3) % 8 = 3 := by omega
  have e1 : (56 * it + 8 * a + 3) / 8 = 7 * it + a := by omega
  have e2 : (56 * it + 8 * a + 3) / 56 = it := by omega
  have e3 : (56 * it + 8 * a + 3) % 4 = 3 := by omega
  have e4 : ((8 * a + 3 = 55) = False) := eq_false (by omega)
  have e5 : (56 * it + 8 * a + 3) % 56 = 8 * a + 3 := by omega
  have e6 : ((3 : Nat) = 0) = False := eq_false (by decide)
  simp only [step1b, only, hE, e0, e1, e2, e3, e4, e5, e6, List.cons_append, List.nil_append, List.append_nil, List.append_assoc, ↓reduceIte]
  refine Go.alu (pc := 755) (ns := [2, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 756) (ns := [2, 1]) (w := 3) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 757) (ns := [0, 3, 0]) (w := 3) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 758) (ns := [3, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 759) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 760) (ns := [P, 0]) (w := P) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.shfl (pc := 761) (bv := 3) (arg := 2112) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by split <;> omega) rfl ?_
  refine Go.shfl (pc := 762) (bv := 3) (arg := 7744) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by split <;> omega) rfl ?_
  refine Go.alu (pc := 763) (ns := [3, 3]) (w := 24) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 764) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 765) (ns := [(adr t.1 0), 24]) (w := (adr t.1 24)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 766) (ns := [(adr t.1 24), 212992]) (w := (adr t.1 213016)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 767) (ns := [10000000]) (w := 10000000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 768) (o := 213016) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.fence (pc := 769) h rfl rfl (by first | rfl | omega) ?_
  refine Go.fence (pc := 770) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 771) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 772) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 773) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 774) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 775) (W := W) (v := 0) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluNo (pc := 776) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 777) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wbar (pc := 778) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := [(622, 0), (621, 4294967295), (617, (adr t.1 24)), (613, 7744), (611, 2112), (610, P), (607, 3), (11, (k.arg 0)), (15, 1), (377, ((if ln t < 8 then 576 + 512 * ln t else 0))), (380, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (383, t.1), (382, (pre k G)), (386, G), (387, it), (420, (128 * (it % 2))), (421, (adr t.1 (8 * (it % 2) + 213184))), (422, (8 * a))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 779) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 780) (W := W) (v := 0) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluNo (pc := 781) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 782) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 783) (ns := [0, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 784) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.wbar (pc := 812) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.alu (pc := 813) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 814) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 815) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 816) (W := W) (v := 0) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluNo (pc := 817) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 818) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 819) (ns := [0, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 820) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 824) (ns := [(8 * a), 52]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.taken (pc := 825) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.wbar (pc := 836) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := [(610, P), (607, 3), (11, (k.arg 0)), (15, 1), (377, ((if ln t < 8 then 576 + 512 * ln t else 0))), (380, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (383, t.1), (382, (pre k G)), (386, G), (387, it), (420, (128 * (it % 2))), (421, (adr t.1 (8 * (it % 2) + 213184))), (422, (8 * a))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

end
end Lachesis.MoeGemm
