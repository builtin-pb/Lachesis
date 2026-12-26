import Kernels.MoeGemmSecond.Walk

/-! # A step of the warp that multiplies

Written by `scripts/walk1.py`. -/

namespace Lachesis.MoeGemmSecond
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {n : Nat} {F : List Entry}

theorem w1_0ef (h : Setup k d) {m : Nat} {G it a P W : Nat} {e : Prop} [Decidable e] (hr : t.1.val % 2 = 0) (hE : e) (he : (if W = ln t then 1 else 0) = 1) (hW : W = Elected k t.1 (wp t)) (ha : a = 0) (hP : P = (2 * it + a) % 2) (hm : m = 6 + 8 * (16 * it + 8 * a + 0) + it)
    (cont : Go k d t n 613 (m + 8) 4 [(11, (k.arg 0)), (15, 1), (375, ((if ln t < 8 then 576 + 512 * ln t else 0))), (378, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (381, t.1), (380, (pre k G)), (384, G), (385, it), (418, (128 * (it % 2))), (419, (adr t.1 (8 * (it % 2) + 213184))), (420, 0), (382, 0), (383, P)] F) :
    Go k d t (n + 84) 529 m 4 [(11, (k.arg 0)), (15, 1), (375, ((if ln t < 8 then 576 + 512 * ln t else 0))), (378, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (381, t.1), (380, (pre k G)), (384, G), (385, it), (418, (128 * (it % 2))), (419, (adr t.1 (8 * (it % 2) + 213184))), (420, 0), (382, 0), (383, P)] (step1b e (16 * it + 8 * a + 0) ++ F) := by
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
  refine Go.elect (pc := 542) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 543) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 544) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 545) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 546) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 547) (ns := [0, 504, (adr t.1 0)]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl (sMad (by omega) (by omega)) ?_
  refine Go.alu (pc := 548) (ns := [(adr t.1 0), 204800]) (w := (adr t.1 204800)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 549) (ns := [(adr t.1 204800), 4]) (w := 12864) (h.text t) rfl rfl rfl rfl rfl (sShr hr (by omega) (by omega)) ?_
  refine Go.alu (pc := 550) (ns := [12864, 16352]) (w := 12864) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 551) (ns := [12864]) (w := 12864) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 552) (ns := [12864, 70403103916032]) (w := 70403103928896) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(442, 70403103928896), (437, (adr t.1 0)), (427, (adr t.1 0)), (423, 4672), (421, 576), (11, (k.arg 0)), (15, 1), (375, ((if ln t < 8 then 576 + 512 * ln t else 0))), (378, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (381, t.1), (380, (pre k G)), (384, G), (385, it), (418, (128 * (it % 2))), (419, (adr t.1 (8 * (it % 2) + 213184))), (420, 0), (382, 0), (383, P)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 553) (ns := [256]) (w := 256) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.cp (pc := 554) (o := 204800) (st := 205824) h rfl rfl (by first | rfl | omega) rfl rfl (by decide +kernel) rfl (by decide) (by decide) (by simp only [sfaAt, sfbAt]) rfl ?_
  refine Go.alu (pc := 555) (ns := [(adr t.1 0), 208896]) (w := (adr t.1 208896)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 556) (ns := [(adr t.1 208896), 4]) (w := 13120) (h.text t) rfl rfl rfl rfl rfl (sShr hr (by omega) (by omega)) ?_
  refine Go.alu (pc := 557) (ns := [13120, 16352]) (w := 13120) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 558) (ns := [13120]) (w := 13120) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 559) (ns := [13120, 70403103916032]) (w := 70403103929152) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 560) (ns := [260]) (w := 260) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.cp (pc := 561) (o := 208896) (st := 209920) h rfl rfl (by first | rfl | omega) rfl rfl (by decide +kernel) rfl (by decide) (by decide) (by simp only [sfaAt, sfbAt]) rfl ?_
  refine Go.wbar (pc := 562) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.alu (pc := 563) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 564) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 565) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 566) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 567) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 568) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 569) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 570) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 571) (ns := [1073758272]) (w := 1073758272) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 572) (ns := [4672, 1073758272]) (w := 4611756662049477184) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 573) (ns := [576, 1073758272]) (w := 4611756662049473088) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 574) (ns := [0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 575) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 576) (ns := [278921216]) (w := 278921216) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(461, 278921216), (460, 0), (458, 4611756662049473088), (457, 4611756662049477184), (456, 1073758272), (427, (adr t.1 0)), (423, 4672), (421, 576), (11, (k.arg 0)), (15, 1), (375, ((if ln t < 8 then 576 + 512 * ln t else 0))), (378, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (381, t.1), (380, (pre k G)), (384, G), (385, it), (418, (128 * (it % 2))), (419, (adr t.1 (8 * (it % 2) + 213184))), (420, 0), (382, 0), (383, P)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 577) (ns := [260]) (w := 260) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 578) (ns := [256]) (w := 256) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 579) (ns := [0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 580) (i := 0) (u := 0) (a := it % 2) (st := 0) (e := 0) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl (decide_eq_false (by omega)) (by omega) ?_
  refine Go.alu (pc := 581) (ns := [576, 2]) (w := 578) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 582) (ns := [4672, 2]) (w := 4674) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 583) (ns := [4674, 1073758272]) (w := 4611756662049477186) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 584) (ns := [578, 1073758272]) (w := 4611756662049473090) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 585) (ns := [1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 586) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 587) (i := 1) (u := 0) (a := it % 2) (st := 0) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 588) (ns := [576, 4]) (w := 580) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 589) (ns := [4672, 4]) (w := 4676) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 590) (ns := [4676, 1073758272]) (w := 4611756662049477188) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 591) (ns := [580, 1073758272]) (w := 4611756662049473092) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 592) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 593) (i := 2) (u := 0) (a := it % 2) (st := 0) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 594) (ns := [576, 6]) (w := 582) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 595) (ns := [4672, 6]) (w := 4678) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 596) (ns := [4678, 1073758272]) (w := 4611756662049477190) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 597) (ns := [582, 1073758272]) (w := 4611756662049473094) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 598) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 599) (i := 3) (u := 0) (a := it % 2) (st := 0) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.wbar (pc := 600) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := [(427, (adr t.1 0)), (11, (k.arg 0)), (15, 1), (375, ((if ln t < 8 then 576 + 512 * ln t else 0))), (378, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (381, t.1), (380, (pre k G)), (384, G), (385, it), (418, (128 * (it % 2))), (419, (adr t.1 (8 * (it % 2) + 213184))), (420, 0), (382, 0), (383, P)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 601) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 602) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 603) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 604) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 605) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 606) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 607) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 608) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 609) (ns := [(adr t.1 0), 213120]) (w := (adr t.1 213120)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 610) (ns := [3]) (w := 3) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.commit (pc := 611) (o := 213120) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) ?_
  refine Go.wbar (pc := 612) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := [(11, (k.arg 0)), (15, 1), (375, ((if ln t < 8 then 576 + 512 * ln t else 0))), (378, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (381, t.1), (380, (pre k G)), (384, G), (385, it), (418, (128 * (it % 2))), (419, (adr t.1 (8 * (it % 2) + 213184))), (420, 0), (382, 0), (383, P)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem w1_0e (h : Setup k d) {m : Nat} {G it a P W : Nat} {e : Prop} [Decidable e] (hr : t.1.val % 2 = 0) (hE : e) (he : (if W = ln t then 1 else 0) = 1) (hW : W = Elected k t.1 (wp t)) (ha : 0 < a ∧ a < 2) (hP : P = (2 * it + a) % 2) (hm : m = 6 + 8 * (16 * it + 8 * a + 0) + it)
    (cont : Go k d t n 613 (m + 8) 4 [(11, (k.arg 0)), (15, 1), (375, ((if ln t < 8 then 576 + 512 * ln t else 0))), (378, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (381, t.1), (380, (pre k G)), (384, G), (385, it), (418, (128 * (it % 2))), (419, (adr t.1 (8 * (it % 2) + 213184))), (420, (8 * a)), (382, 0), (383, P)] F) :
    Go k d t (n + 84) 529 m 4 [(11, (k.arg 0)), (15, 1), (375, ((if ln t < 8 then 576 + 512 * ln t else 0))), (378, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (381, t.1), (380, (pre k G)), (384, G), (385, it), (418, (128 * (it % 2))), (419, (adr t.1 (8 * (it % 2) + 213184))), (420, (8 * a)), (382, 0), (383, P)] (step1b e (16 * it + 8 * a + 0) ++ F) := by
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
  refine Go.elect (pc := 542) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 543) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 544) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 545) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 546) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 547) (ns := [0, 504, (adr t.1 0)]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl (sMad (by omega) (by omega)) ?_
  refine Go.alu (pc := 548) (ns := [(adr t.1 0), 204800]) (w := (adr t.1 204800)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 549) (ns := [(adr t.1 204800), 4]) (w := 12864) (h.text t) rfl rfl rfl rfl rfl (sShr hr (by omega) (by omega)) ?_
  refine Go.alu (pc := 550) (ns := [12864, 16352]) (w := 12864) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 551) (ns := [12864]) (w := 12864) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 552) (ns := [12864, 70403103916032]) (w := 70403103928896) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(442, 70403103928896), (437, (adr t.1 0)), (427, (adr t.1 0)), (423, 4672), (421, 576), (11, (k.arg 0)), (15, 1), (375, ((if ln t < 8 then 576 + 512 * ln t else 0))), (378, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (381, t.1), (380, (pre k G)), (384, G), (385, it), (418, (128 * (it % 2))), (419, (adr t.1 (8 * (it % 2) + 213184))), (420, (8 * a)), (382, 0), (383, P)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 553) (ns := [256]) (w := 256) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.cp (pc := 554) (o := 204800) (st := 205824) h rfl rfl (by first | rfl | omega) rfl rfl (by decide +kernel) rfl (by decide) (by decide) (by simp only [sfaAt, sfbAt]) rfl ?_
  refine Go.alu (pc := 555) (ns := [(adr t.1 0), 208896]) (w := (adr t.1 208896)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 556) (ns := [(adr t.1 208896), 4]) (w := 13120) (h.text t) rfl rfl rfl rfl rfl (sShr hr (by omega) (by omega)) ?_
  refine Go.alu (pc := 557) (ns := [13120, 16352]) (w := 13120) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 558) (ns := [13120]) (w := 13120) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 559) (ns := [13120, 70403103916032]) (w := 70403103929152) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 560) (ns := [260]) (w := 260) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.cp (pc := 561) (o := 208896) (st := 209920) h rfl rfl (by first | rfl | omega) rfl rfl (by decide +kernel) rfl (by decide) (by decide) (by simp only [sfaAt, sfbAt]) rfl ?_
  refine Go.wbar (pc := 562) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.alu (pc := 563) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 564) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 565) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 566) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 567) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 568) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 569) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 570) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 571) (ns := [1073758272]) (w := 1073758272) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 572) (ns := [4672, 1073758272]) (w := 4611756662049477184) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 573) (ns := [576, 1073758272]) (w := 4611756662049473088) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 574) (ns := [(8 * a), 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.alu (pc := 575) (ns := [1, 0, 1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 576) (ns := [278921216]) (w := 278921216) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(461, 278921216), (460, 1), (458, 4611756662049473088), (457, 4611756662049477184), (456, 1073758272), (427, (adr t.1 0)), (423, 4672), (421, 576), (11, (k.arg 0)), (15, 1), (375, ((if ln t < 8 then 576 + 512 * ln t else 0))), (378, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (381, t.1), (380, (pre k G)), (384, G), (385, it), (418, (128 * (it % 2))), (419, (adr t.1 (8 * (it % 2) + 213184))), (420, (8 * a)), (382, 0), (383, P)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 577) (ns := [260]) (w := 260) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 578) (ns := [256]) (w := 256) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 579) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.mma (pc := 580) (i := 0) (u := 0) (a := it % 2) (st := 0) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl (decide_eq_true (by omega)) (by omega) ?_
  refine Go.alu (pc := 581) (ns := [576, 2]) (w := 578) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 582) (ns := [4672, 2]) (w := 4674) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 583) (ns := [4674, 1073758272]) (w := 4611756662049477186) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 584) (ns := [578, 1073758272]) (w := 4611756662049473090) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 585) (ns := [1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 586) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 587) (i := 1) (u := 0) (a := it % 2) (st := 0) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 588) (ns := [576, 4]) (w := 580) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 589) (ns := [4672, 4]) (w := 4676) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 590) (ns := [4676, 1073758272]) (w := 4611756662049477188) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 591) (ns := [580, 1073758272]) (w := 4611756662049473092) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 592) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 593) (i := 2) (u := 0) (a := it % 2) (st := 0) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 594) (ns := [576, 6]) (w := 582) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 595) (ns := [4672, 6]) (w := 4678) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 596) (ns := [4678, 1073758272]) (w := 4611756662049477190) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 597) (ns := [582, 1073758272]) (w := 4611756662049473094) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 598) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 599) (i := 3) (u := 0) (a := it % 2) (st := 0) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.wbar (pc := 600) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := [(427, (adr t.1 0)), (11, (k.arg 0)), (15, 1), (375, ((if ln t < 8 then 576 + 512 * ln t else 0))), (378, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (381, t.1), (380, (pre k G)), (384, G), (385, it), (418, (128 * (it % 2))), (419, (adr t.1 (8 * (it % 2) + 213184))), (420, (8 * a)), (382, 0), (383, P)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 601) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 602) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 603) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 604) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 605) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 606) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 607) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 608) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 609) (ns := [(adr t.1 0), 213120]) (w := (adr t.1 213120)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 610) (ns := [3]) (w := 3) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.commit (pc := 611) (o := 213120) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) ?_
  refine Go.wbar (pc := 612) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := [(11, (k.arg 0)), (15, 1), (375, ((if ln t < 8 then 576 + 512 * ln t else 0))), (378, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (381, t.1), (380, (pre k G)), (384, G), (385, it), (418, (128 * (it % 2))), (419, (adr t.1 (8 * (it % 2) + 213184))), (420, (8 * a)), (382, 0), (383, P)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem w1_1e (h : Setup k d) {m : Nat} {G it a P W : Nat} {e : Prop} [Decidable e] (hr : t.1.val % 2 = 0) (hE : e) (he : (if W = ln t then 1 else 0) = 1) (hW : W = Elected k t.1 (wp t)) (ha : a < 2) (hP : P = (2 * it + a) % 2) (hm : m = 6 + 8 * (16 * it + 8 * a + 1) + it)
    (cont : Go k d t n 683 (m + 8) 4 [(494, P), (491, 1), (11, (k.arg 0)), (15, 1), (375, ((if ln t < 8 then 576 + 512 * ln t else 0))), (378, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (381, t.1), (380, (pre k G)), (384, G), (385, it), (418, (128 * (it % 2))), (419, (adr t.1 (8 * (it % 2) + 213184))), (420, (8 * a))] F) :
    Go k d t (n + 70) 613 m 4 [(11, (k.arg 0)), (15, 1), (375, ((if ln t < 8 then 576 + 512 * ln t else 0))), (378, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (381, t.1), (380, (pre k G)), (384, G), (385, it), (418, (128 * (it % 2))), (419, (adr t.1 (8 * (it % 2) + 213184))), (420, (8 * a)), (382, 0), (383, P)] (step1b e (16 * it + 8 * a + 1) ++ F) := by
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
  refine Go.elect (pc := 633) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 634) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 635) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wbar (pc := 636) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := [(506, 0), (505, 4294967295), (501, (adr t.1 8)), (497, 5696), (495, 1088), (494, P), (491, 1), (11, (k.arg 0)), (15, 1), (375, ((if ln t < 8 then 576 + 512 * ln t else 0))), (378, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (381, t.1), (380, (pre k G)), (384, G), (385, it), (418, (128 * (it % 2))), (419, (adr t.1 (8 * (it % 2) + 213184))), (420, (8 * a))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 637) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 638) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 639) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 640) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 641) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 642) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 643) (ns := [1073758272]) (w := 1073758272) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 644) (ns := [5696, 1073758272]) (w := 4611756662049478208) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 645) (ns := [1088, 1073758272]) (w := 4611756662049473600) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 646) (ns := [815792144]) (w := 815792144) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 647) (ns := [1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 648) (ns := [260]) (w := 260) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 649) (ns := [256]) (w := 256) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 650) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 651) (i := 0) (u := 1) (a := it % 2) (st := 1) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 652) (ns := [1088, 2]) (w := 1090) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 653) (ns := [5696, 2]) (w := 5698) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 654) (ns := [5698, 1073758272]) (w := 4611756662049478210) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 655) (ns := [1090, 1073758272]) (w := 4611756662049473602) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 656) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 657) (i := 1) (u := 1) (a := it % 2) (st := 1) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 658) (ns := [1088, 4]) (w := 1092) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 659) (ns := [5696, 4]) (w := 5700) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 660) (ns := [5700, 1073758272]) (w := 4611756662049478212) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(530, 4611756662049478212), (528, 1092), (521, 256), (520, 260), (519, 1), (518, 815792144), (515, 1073758272), (501, (adr t.1 8)), (497, 5696), (495, 1088), (494, P), (491, 1), (11, (k.arg 0)), (15, 1), (375, ((if ln t < 8 then 576 + 512 * ln t else 0))), (378, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (381, t.1), (380, (pre k G)), (384, G), (385, it), (418, (128 * (it % 2))), (419, (adr t.1 (8 * (it % 2) + 213184))), (420, (8 * a))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 661) (ns := [1092, 1073758272]) (w := 4611756662049473604) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 662) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 663) (i := 2) (u := 1) (a := it % 2) (st := 1) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 664) (ns := [1088, 6]) (w := 1094) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 665) (ns := [5696, 6]) (w := 5702) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 666) (ns := [5702, 1073758272]) (w := 4611756662049478214) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 667) (ns := [1094, 1073758272]) (w := 4611756662049473606) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 668) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 669) (i := 3) (u := 1) (a := it % 2) (st := 1) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.wbar (pc := 670) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.alu (pc := 671) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 672) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 673) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 674) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 675) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 676) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 677) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 678) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 679) (ns := [(adr t.1 8), 213120]) (w := (adr t.1 213128)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 680) (ns := [3]) (w := 3) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.commit (pc := 681) (o := 213128) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) ?_
  refine Go.wbar (pc := 682) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := [(494, P), (491, 1), (11, (k.arg 0)), (15, 1), (375, ((if ln t < 8 then 576 + 512 * ln t else 0))), (378, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (381, t.1), (380, (pre k G)), (384, G), (385, it), (418, (128 * (it % 2))), (419, (adr t.1 (8 * (it % 2) + 213184))), (420, (8 * a))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem w1_2e (h : Setup k d) {m : Nat} {G it a P W : Nat} {e : Prop} [Decidable e] (hr : t.1.val % 2 = 0) (hE : e) (he : (if W = ln t then 1 else 0) = 1) (hW : W = Elected k t.1 (wp t)) (ha : a < 2) (hP : P = (2 * it + a) % 2) (hm : m = 6 + 8 * (16 * it + 8 * a + 2) + it)
    (cont : Go k d t n 753 (m + 8) 4 [(551, P), (548, 2), (11, (k.arg 0)), (15, 1), (375, ((if ln t < 8 then 576 + 512 * ln t else 0))), (378, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (381, t.1), (380, (pre k G)), (384, G), (385, it), (418, (128 * (it % 2))), (419, (adr t.1 (8 * (it % 2) + 213184))), (420, (8 * a))] F) :
    Go k d t (n + 70) 683 m 4 [(11, (k.arg 0)), (15, 1), (375, ((if ln t < 8 then 576 + 512 * ln t else 0))), (378, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (381, t.1), (380, (pre k G)), (384, G), (385, it), (418, (128 * (it % 2))), (419, (adr t.1 (8 * (it % 2) + 213184))), (420, (8 * a)), (491, 1), (494, P)] (step1b e (16 * it + 8 * a + 2) ++ F) := by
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
  refine Go.elect (pc := 703) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 704) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 705) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wbar (pc := 706) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := [(563, 0), (562, 4294967295), (558, (adr t.1 16)), (554, 6720), (552, 1600), (551, P), (548, 2), (11, (k.arg 0)), (15, 1), (375, ((if ln t < 8 then 576 + 512 * ln t else 0))), (378, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (381, t.1), (380, (pre k G)), (384, G), (385, it), (418, (128 * (it % 2))), (419, (adr t.1 (8 * (it % 2) + 213184))), (420, (8 * a))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 707) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 708) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 709) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 710) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 711) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 712) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 713) (ns := [1073758272]) (w := 1073758272) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 714) (ns := [6720, 1073758272]) (w := 4611756662049479232) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 715) (ns := [1600, 1073758272]) (w := 4611756662049474112) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 716) (ns := [1352663072]) (w := 1352663072) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 717) (ns := [1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 718) (ns := [260]) (w := 260) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 719) (ns := [256]) (w := 256) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 720) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 721) (i := 0) (u := 2) (a := it % 2) (st := 2) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 722) (ns := [1600, 2]) (w := 1602) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 723) (ns := [6720, 2]) (w := 6722) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 724) (ns := [6722, 1073758272]) (w := 4611756662049479234) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 725) (ns := [1602, 1073758272]) (w := 4611756662049474114) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 726) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 727) (i := 1) (u := 2) (a := it % 2) (st := 2) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 728) (ns := [1600, 4]) (w := 1604) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 729) (ns := [6720, 4]) (w := 6724) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 730) (ns := [6724, 1073758272]) (w := 4611756662049479236) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(587, 4611756662049479236), (585, 1604), (578, 256), (577, 260), (576, 1), (575, 1352663072), (572, 1073758272), (558, (adr t.1 16)), (554, 6720), (552, 1600), (551, P), (548, 2), (11, (k.arg 0)), (15, 1), (375, ((if ln t < 8 then 576 + 512 * ln t else 0))), (378, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (381, t.1), (380, (pre k G)), (384, G), (385, it), (418, (128 * (it % 2))), (419, (adr t.1 (8 * (it % 2) + 213184))), (420, (8 * a))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 731) (ns := [1604, 1073758272]) (w := 4611756662049474116) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 732) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 733) (i := 2) (u := 2) (a := it % 2) (st := 2) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 734) (ns := [1600, 6]) (w := 1606) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 735) (ns := [6720, 6]) (w := 6726) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 736) (ns := [6726, 1073758272]) (w := 4611756662049479238) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 737) (ns := [1606, 1073758272]) (w := 4611756662049474118) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 738) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 739) (i := 3) (u := 2) (a := it % 2) (st := 2) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.wbar (pc := 740) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.alu (pc := 741) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 742) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 743) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 744) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 745) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 746) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 747) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 748) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 749) (ns := [(adr t.1 16), 213120]) (w := (adr t.1 213136)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 750) (ns := [3]) (w := 3) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.commit (pc := 751) (o := 213136) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) ?_
  refine Go.wbar (pc := 752) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := [(551, P), (548, 2), (11, (k.arg 0)), (15, 1), (375, ((if ln t < 8 then 576 + 512 * ln t else 0))), (378, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (381, t.1), (380, (pre k G)), (384, G), (385, it), (418, (128 * (it % 2))), (419, (adr t.1 (8 * (it % 2) + 213184))), (420, (8 * a))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem w1_3e (h : Setup k d) {m : Nat} {G it a P W : Nat} {e : Prop} [Decidable e] (hr : t.1.val % 2 = 0) (hE : e) (he : (if W = ln t then 1 else 0) = 1) (hW : W = Elected k t.1 (wp t)) (ha : a < 2) (hP : P = (2 * it + a) % 2) (hm : m = 6 + 8 * (16 * it + 8 * a + 3) + it)
    (cont : Go k d t n 835 (m + 8) 4 [(608, P), (605, 3), (11, (k.arg 0)), (15, 1), (375, ((if ln t < 8 then 576 + 512 * ln t else 0))), (378, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (381, t.1), (380, (pre k G)), (384, G), (385, it), (418, (128 * (it % 2))), (419, (adr t.1 (8 * (it % 2) + 213184))), (420, (8 * a))] F) :
    Go k d t (n + 72) 753 m 4 [(11, (k.arg 0)), (15, 1), (375, ((if ln t < 8 then 576 + 512 * ln t else 0))), (378, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (381, t.1), (380, (pre k G)), (384, G), (385, it), (418, (128 * (it % 2))), (419, (adr t.1 (8 * (it % 2) + 213184))), (420, (8 * a)), (548, 2), (551, P)] (step1b e (16 * it + 8 * a + 3) ++ F) := by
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
  refine Go.elect (pc := 773) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 774) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 775) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wbar (pc := 776) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := [(620, 0), (619, 4294967295), (615, (adr t.1 24)), (611, 7744), (609, 2112), (608, P), (605, 3), (11, (k.arg 0)), (15, 1), (375, ((if ln t < 8 then 576 + 512 * ln t else 0))), (378, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (381, t.1), (380, (pre k G)), (384, G), (385, it), (418, (128 * (it % 2))), (419, (adr t.1 (8 * (it % 2) + 213184))), (420, (8 * a))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 777) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 778) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 779) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 780) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 781) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 782) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 783) (ns := [1073758272]) (w := 1073758272) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 784) (ns := [7744, 1073758272]) (w := 4611756662049480256) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 785) (ns := [2112, 1073758272]) (w := 4611756662049474624) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 786) (ns := [1889534000]) (w := 1889534000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 787) (ns := [1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 788) (ns := [260]) (w := 260) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 789) (ns := [256]) (w := 256) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 790) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 791) (i := 0) (u := 3) (a := it % 2) (st := 3) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 792) (ns := [2112, 2]) (w := 2114) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 793) (ns := [7744, 2]) (w := 7746) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 794) (ns := [7746, 1073758272]) (w := 4611756662049480258) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 795) (ns := [2114, 1073758272]) (w := 4611756662049474626) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 796) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 797) (i := 1) (u := 3) (a := it % 2) (st := 3) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 798) (ns := [2112, 4]) (w := 2116) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 799) (ns := [7744, 4]) (w := 7748) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 800) (ns := [7748, 1073758272]) (w := 4611756662049480260) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(644, 4611756662049480260), (642, 2116), (635, 256), (634, 260), (633, 1), (632, 1889534000), (629, 1073758272), (615, (adr t.1 24)), (611, 7744), (609, 2112), (608, P), (605, 3), (11, (k.arg 0)), (15, 1), (375, ((if ln t < 8 then 576 + 512 * ln t else 0))), (378, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (381, t.1), (380, (pre k G)), (384, G), (385, it), (418, (128 * (it % 2))), (419, (adr t.1 (8 * (it % 2) + 213184))), (420, (8 * a))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 801) (ns := [2116, 1073758272]) (w := 4611756662049474628) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 802) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 803) (i := 2) (u := 3) (a := it % 2) (st := 3) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 804) (ns := [2112, 6]) (w := 2118) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 805) (ns := [7744, 6]) (w := 7750) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 806) (ns := [7750, 1073758272]) (w := 4611756662049480262) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 807) (ns := [2118, 1073758272]) (w := 4611756662049474630) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 808) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 809) (i := 3) (u := 3) (a := it % 2) (st := 3) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.wbar (pc := 810) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.alu (pc := 811) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 812) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 813) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 814) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 815) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 816) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 817) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 818) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 819) (ns := [(adr t.1 24), 213120]) (w := (adr t.1 213144)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 820) (ns := [3]) (w := 3) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.commit (pc := 821) (o := 213144) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) ?_
  refine Go.alu (pc := 822) (ns := [(8 * a), 12]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.taken (pc := 823) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.wbar (pc := 834) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := [(608, P), (605, 3), (11, (k.arg 0)), (15, 1), (375, ((if ln t < 8 then 576 + 512 * ln t else 0))), (378, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (381, t.1), (380, (pre k G)), (384, G), (385, it), (418, (128 * (it % 2))), (419, (adr t.1 (8 * (it % 2) + 213184))), (420, (8 * a))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

end
end Lachesis.MoeGemmSecond
