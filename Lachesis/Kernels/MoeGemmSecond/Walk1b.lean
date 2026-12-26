import Kernels.MoeGemmSecond.Walk

/-! # A step of the warp that multiplies

Written by `scripts/walk1.py`. -/

namespace Lachesis.MoeGemmSecond
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {n : Nat} {F : List Entry}

theorem w1_4e (h : Setup k d) {m : Nat} {G it a P W : Nat} {e : Prop} [Decidable e] (hr : t.1.val % 2 = 0) (hE : e) (he : (if W = ln t then 1 else 0) = 1) (hW : W = Elected k t.1 (wp t)) (ha : a < 2) (hP : P = (2 * it + a) % 2) (hm : m = 6 + 8 * (16 * it + 8 * a + 4) + it)
    (cont : Go k d t n 613 (m + 8) 4 [(11, (k.arg 0)), (15, 1), (375, ((if ln t < 8 then 576 + 512 * ln t else 0))), (378, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (381, t.1), (380, (pre k G)), (384, G), (385, it), (418, (128 * (it % 2))), (419, (adr t.1 (8 * (it % 2) + 213184))), (420, (8 * a + 4)), (382, 4), (383, P)] F) :
    Go k d t (n + 84) 529 m 4 [(11, (k.arg 0)), (15, 1), (375, ((if ln t < 8 then 576 + 512 * ln t else 0))), (378, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (381, t.1), (380, (pre k G)), (384, G), (385, it), (418, (128 * (it % 2))), (419, (adr t.1 (8 * (it % 2) + 213184))), (420, (8 * a + 4)), (382, 4), (383, P)] (step1b e (16 * it + 8 * a + 4) ++ F) := by
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  have e0 : (16 * it + 8 * a + 4) % 8 = 4 := by omega
  have e1 : (16 * it + 8 * a + 4) / 8 = 2 * it + a := by omega
  have e2 : (16 * it + 8 * a + 4) / 16 = it := by omega
  have e3 : (16 * it + 8 * a + 4) % 4 = 0 := by omega
  have e4 : ((8 * a + 4 = 15) = False) := eq_false (by omega)
  have e5 : (16 * it + 8 * a + 4) % 16 = 8 * a + 4 := by omega
  simp only [step1b, only, hE, e0, e1, e2, e3, e4, e5, List.cons_append, List.nil_append, List.append_nil, List.append_assoc, ↓reduceIte]
  refine Go.shfl (pc := 529) (bv := 4) (arg := 2624) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by split <;> omega) rfl ?_
  refine Go.shfl (pc := 530) (bv := 4) (arg := 8768) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by split <;> omega) rfl ?_
  refine Go.alu (pc := 531) (ns := [4, 3]) (w := 32) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 532) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 533) (ns := [(adr t.1 0), 32]) (w := (adr t.1 32)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 534) (ns := [(adr t.1 32), 212992]) (w := (adr t.1 213024)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 535) (ns := [10000000]) (w := 10000000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 536) (o := 213024) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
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
  refine Go.alu (pc := 547) (ns := [4, 504, (adr t.1 32)]) (w := (adr t.1 2048)) (h.text t) rfl rfl rfl rfl rfl (sMad (by omega) (by omega)) ?_
  refine Go.alu (pc := 548) (ns := [(adr t.1 2048), 204800]) (w := (adr t.1 206848)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 549) (ns := [(adr t.1 206848), 4]) (w := 12992) (h.text t) rfl rfl rfl rfl rfl (sShr hr (by omega) (by omega)) ?_
  refine Go.alu (pc := 550) (ns := [12992, 16352]) (w := 12992) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 551) (ns := [12992]) (w := 12992) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 552) (ns := [12992, 70403103916032]) (w := 70403103929024) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(442, 70403103929024), (437, (adr t.1 2048)), (427, (adr t.1 32)), (423, 8768), (421, 2624), (11, (k.arg 0)), (15, 1), (375, ((if ln t < 8 then 576 + 512 * ln t else 0))), (378, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (381, t.1), (380, (pre k G)), (384, G), (385, it), (418, (128 * (it % 2))), (419, (adr t.1 (8 * (it % 2) + 213184))), (420, (8 * a + 4)), (382, 4), (383, P)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 553) (ns := [256]) (w := 256) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.cp (pc := 554) (o := 206848) (st := 207872) h rfl rfl (by first | rfl | omega) rfl rfl (by decide +kernel) rfl (by decide) (by decide) (by simp only [sfaAt, sfbAt]) rfl ?_
  refine Go.alu (pc := 555) (ns := [(adr t.1 2048), 208896]) (w := (adr t.1 210944)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 556) (ns := [(adr t.1 210944), 4]) (w := 13248) (h.text t) rfl rfl rfl rfl rfl (sShr hr (by omega) (by omega)) ?_
  refine Go.alu (pc := 557) (ns := [13248, 16352]) (w := 13248) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 558) (ns := [13248]) (w := 13248) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 559) (ns := [13248, 70403103916032]) (w := 70403103929280) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 560) (ns := [260]) (w := 260) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.cp (pc := 561) (o := 210944) (st := 211968) h rfl rfl (by first | rfl | omega) rfl rfl (by decide +kernel) rfl (by decide) (by decide) (by simp only [sfaAt, sfbAt]) rfl ?_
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
  refine Go.alu (pc := 572) (ns := [8768, 1073758272]) (w := 4611756662049481280) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 573) (ns := [2624, 1073758272]) (w := 4611756662049475136) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 574) (ns := [(8 * a + 4), 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.alu (pc := 575) (ns := [1, 0, 1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 576) (ns := [278921216]) (w := 278921216) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(461, 278921216), (460, 1), (458, 4611756662049475136), (457, 4611756662049481280), (456, 1073758272), (427, (adr t.1 32)), (423, 8768), (421, 2624), (11, (k.arg 0)), (15, 1), (375, ((if ln t < 8 then 576 + 512 * ln t else 0))), (378, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (381, t.1), (380, (pre k G)), (384, G), (385, it), (418, (128 * (it % 2))), (419, (adr t.1 (8 * (it % 2) + 213184))), (420, (8 * a + 4)), (382, 4), (383, P)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 577) (ns := [260]) (w := 260) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 578) (ns := [256]) (w := 256) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 579) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.mma (pc := 580) (i := 0) (u := 0) (a := it % 2) (st := 4) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl (decide_eq_true (by omega)) (by omega) ?_
  refine Go.alu (pc := 581) (ns := [2624, 2]) (w := 2626) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 582) (ns := [8768, 2]) (w := 8770) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 583) (ns := [8770, 1073758272]) (w := 4611756662049481282) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 584) (ns := [2626, 1073758272]) (w := 4611756662049475138) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 585) (ns := [1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 586) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 587) (i := 1) (u := 0) (a := it % 2) (st := 4) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 588) (ns := [2624, 4]) (w := 2628) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 589) (ns := [8768, 4]) (w := 8772) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 590) (ns := [8772, 1073758272]) (w := 4611756662049481284) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 591) (ns := [2628, 1073758272]) (w := 4611756662049475140) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 592) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 593) (i := 2) (u := 0) (a := it % 2) (st := 4) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 594) (ns := [2624, 6]) (w := 2630) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 595) (ns := [8768, 6]) (w := 8774) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 596) (ns := [8774, 1073758272]) (w := 4611756662049481286) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 597) (ns := [2630, 1073758272]) (w := 4611756662049475142) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 598) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 599) (i := 3) (u := 0) (a := it % 2) (st := 4) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.wbar (pc := 600) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := [(427, (adr t.1 32)), (11, (k.arg 0)), (15, 1), (375, ((if ln t < 8 then 576 + 512 * ln t else 0))), (378, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (381, t.1), (380, (pre k G)), (384, G), (385, it), (418, (128 * (it % 2))), (419, (adr t.1 (8 * (it % 2) + 213184))), (420, (8 * a + 4)), (382, 4), (383, P)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 601) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 602) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 603) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 604) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 605) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 606) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 607) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 608) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 609) (ns := [(adr t.1 32), 213120]) (w := (adr t.1 213152)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 610) (ns := [3]) (w := 3) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.commit (pc := 611) (o := 213152) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) ?_
  refine Go.wbar (pc := 612) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := [(11, (k.arg 0)), (15, 1), (375, ((if ln t < 8 then 576 + 512 * ln t else 0))), (378, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (381, t.1), (380, (pre k G)), (384, G), (385, it), (418, (128 * (it % 2))), (419, (adr t.1 (8 * (it % 2) + 213184))), (420, (8 * a + 4)), (382, 4), (383, P)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem w1_5e (h : Setup k d) {m : Nat} {G it a P W : Nat} {e : Prop} [Decidable e] (hr : t.1.val % 2 = 0) (hE : e) (he : (if W = ln t then 1 else 0) = 1) (hW : W = Elected k t.1 (wp t)) (ha : a < 2) (hP : P = (2 * it + a) % 2) (hm : m = 6 + 8 * (16 * it + 8 * a + 5) + it)
    (cont : Go k d t n 683 (m + 8) 4 [(494, P), (491, 5), (11, (k.arg 0)), (15, 1), (375, ((if ln t < 8 then 576 + 512 * ln t else 0))), (378, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (381, t.1), (380, (pre k G)), (384, G), (385, it), (418, (128 * (it % 2))), (419, (adr t.1 (8 * (it % 2) + 213184))), (420, (8 * a + 4))] F) :
    Go k d t (n + 70) 613 m 4 [(11, (k.arg 0)), (15, 1), (375, ((if ln t < 8 then 576 + 512 * ln t else 0))), (378, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (381, t.1), (380, (pre k G)), (384, G), (385, it), (418, (128 * (it % 2))), (419, (adr t.1 (8 * (it % 2) + 213184))), (420, (8 * a + 4)), (382, 4), (383, P)] (step1b e (16 * it + 8 * a + 5) ++ F) := by
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  have e0 : (16 * it + 8 * a + 5) % 8 = 5 := by omega
  have e1 : (16 * it + 8 * a + 5) / 8 = 2 * it + a := by omega
  have e2 : (16 * it + 8 * a + 5) / 16 = it := by omega
  have e3 : (16 * it + 8 * a + 5) % 4 = 1 := by omega
  have e4 : ((8 * a + 5 = 15) = False) := eq_false (by omega)
  have e5 : (16 * it + 8 * a + 5) % 16 = 8 * a + 5 := by omega
  have e6 : ((1 : Nat) = 0) = False := eq_false (by decide)
  simp only [step1b, only, hE, e0, e1, e2, e3, e4, e5, e6, List.cons_append, List.nil_append, List.append_nil, List.append_assoc, ↓reduceIte]
  refine Go.alu (pc := 613) (ns := [4, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 614) (ns := [4, 1]) (w := 5) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 615) (ns := [0, 5, 0]) (w := 5) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 616) (ns := [5, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 617) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 618) (ns := [P, 0]) (w := P) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.shfl (pc := 619) (bv := 5) (arg := 3136) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by split <;> omega) rfl ?_
  refine Go.shfl (pc := 620) (bv := 5) (arg := 9792) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by split <;> omega) rfl ?_
  refine Go.alu (pc := 621) (ns := [5, 3]) (w := 40) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 622) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 623) (ns := [(adr t.1 0), 40]) (w := (adr t.1 40)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 624) (ns := [(adr t.1 40), 212992]) (w := (adr t.1 213032)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 625) (ns := [10000000]) (w := 10000000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 626) (o := 213032) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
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
  refine Go.sel (b' := [(506, 0), (505, 4294967295), (501, (adr t.1 40)), (497, 9792), (495, 3136), (494, P), (491, 5), (11, (k.arg 0)), (15, 1), (375, ((if ln t < 8 then 576 + 512 * ln t else 0))), (378, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (381, t.1), (380, (pre k G)), (384, G), (385, it), (418, (128 * (it % 2))), (419, (adr t.1 (8 * (it % 2) + 213184))), (420, (8 * a + 4))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 637) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 638) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 639) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 640) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 641) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 642) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 643) (ns := [1073758272]) (w := 1073758272) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 644) (ns := [9792, 1073758272]) (w := 4611756662049482304) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 645) (ns := [3136, 1073758272]) (w := 4611756662049475648) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 646) (ns := [815792144]) (w := 815792144) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 647) (ns := [1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 648) (ns := [260]) (w := 260) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 649) (ns := [256]) (w := 256) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 650) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 651) (i := 0) (u := 1) (a := it % 2) (st := 5) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 652) (ns := [3136, 2]) (w := 3138) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 653) (ns := [9792, 2]) (w := 9794) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 654) (ns := [9794, 1073758272]) (w := 4611756662049482306) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 655) (ns := [3138, 1073758272]) (w := 4611756662049475650) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 656) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 657) (i := 1) (u := 1) (a := it % 2) (st := 5) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 658) (ns := [3136, 4]) (w := 3140) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 659) (ns := [9792, 4]) (w := 9796) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 660) (ns := [9796, 1073758272]) (w := 4611756662049482308) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(530, 4611756662049482308), (528, 3140), (521, 256), (520, 260), (519, 1), (518, 815792144), (515, 1073758272), (501, (adr t.1 40)), (497, 9792), (495, 3136), (494, P), (491, 5), (11, (k.arg 0)), (15, 1), (375, ((if ln t < 8 then 576 + 512 * ln t else 0))), (378, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (381, t.1), (380, (pre k G)), (384, G), (385, it), (418, (128 * (it % 2))), (419, (adr t.1 (8 * (it % 2) + 213184))), (420, (8 * a + 4))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 661) (ns := [3140, 1073758272]) (w := 4611756662049475652) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 662) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 663) (i := 2) (u := 1) (a := it % 2) (st := 5) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 664) (ns := [3136, 6]) (w := 3142) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 665) (ns := [9792, 6]) (w := 9798) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 666) (ns := [9798, 1073758272]) (w := 4611756662049482310) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 667) (ns := [3142, 1073758272]) (w := 4611756662049475654) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 668) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 669) (i := 3) (u := 1) (a := it % 2) (st := 5) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.wbar (pc := 670) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.alu (pc := 671) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 672) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 673) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 674) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 675) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 676) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 677) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 678) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 679) (ns := [(adr t.1 40), 213120]) (w := (adr t.1 213160)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 680) (ns := [3]) (w := 3) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.commit (pc := 681) (o := 213160) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) ?_
  refine Go.wbar (pc := 682) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := [(494, P), (491, 5), (11, (k.arg 0)), (15, 1), (375, ((if ln t < 8 then 576 + 512 * ln t else 0))), (378, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (381, t.1), (380, (pre k G)), (384, G), (385, it), (418, (128 * (it % 2))), (419, (adr t.1 (8 * (it % 2) + 213184))), (420, (8 * a + 4))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem w1_6e (h : Setup k d) {m : Nat} {G it a P W : Nat} {e : Prop} [Decidable e] (hr : t.1.val % 2 = 0) (hE : e) (he : (if W = ln t then 1 else 0) = 1) (hW : W = Elected k t.1 (wp t)) (ha : a < 2) (hP : P = (2 * it + a) % 2) (hm : m = 6 + 8 * (16 * it + 8 * a + 6) + it)
    (cont : Go k d t n 753 (m + 8) 4 [(551, P), (548, 6), (11, (k.arg 0)), (15, 1), (375, ((if ln t < 8 then 576 + 512 * ln t else 0))), (378, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (381, t.1), (380, (pre k G)), (384, G), (385, it), (418, (128 * (it % 2))), (419, (adr t.1 (8 * (it % 2) + 213184))), (420, (8 * a + 4))] F) :
    Go k d t (n + 70) 683 m 4 [(11, (k.arg 0)), (15, 1), (375, ((if ln t < 8 then 576 + 512 * ln t else 0))), (378, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (381, t.1), (380, (pre k G)), (384, G), (385, it), (418, (128 * (it % 2))), (419, (adr t.1 (8 * (it % 2) + 213184))), (420, (8 * a + 4)), (491, 5), (494, P)] (step1b e (16 * it + 8 * a + 6) ++ F) := by
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  have e0 : (16 * it + 8 * a + 6) % 8 = 6 := by omega
  have e1 : (16 * it + 8 * a + 6) / 8 = 2 * it + a := by omega
  have e2 : (16 * it + 8 * a + 6) / 16 = it := by omega
  have e3 : (16 * it + 8 * a + 6) % 4 = 2 := by omega
  have e4 : ((8 * a + 6 = 15) = False) := eq_false (by omega)
  have e5 : (16 * it + 8 * a + 6) % 16 = 8 * a + 6 := by omega
  have e6 : ((2 : Nat) = 0) = False := eq_false (by decide)
  simp only [step1b, only, hE, e0, e1, e2, e3, e4, e5, e6, List.cons_append, List.nil_append, List.append_nil, List.append_assoc, ↓reduceIte]
  refine Go.alu (pc := 683) (ns := [5, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 684) (ns := [5, 1]) (w := 6) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 685) (ns := [0, 6, 0]) (w := 6) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 686) (ns := [6, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 687) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 688) (ns := [P, 0]) (w := P) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.shfl (pc := 689) (bv := 6) (arg := 3648) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by split <;> omega) rfl ?_
  refine Go.shfl (pc := 690) (bv := 6) (arg := 10816) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by split <;> omega) rfl ?_
  refine Go.alu (pc := 691) (ns := [6, 3]) (w := 48) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 692) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 693) (ns := [(adr t.1 0), 48]) (w := (adr t.1 48)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 694) (ns := [(adr t.1 48), 212992]) (w := (adr t.1 213040)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 695) (ns := [10000000]) (w := 10000000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 696) (o := 213040) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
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
  refine Go.sel (b' := [(563, 0), (562, 4294967295), (558, (adr t.1 48)), (554, 10816), (552, 3648), (551, P), (548, 6), (11, (k.arg 0)), (15, 1), (375, ((if ln t < 8 then 576 + 512 * ln t else 0))), (378, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (381, t.1), (380, (pre k G)), (384, G), (385, it), (418, (128 * (it % 2))), (419, (adr t.1 (8 * (it % 2) + 213184))), (420, (8 * a + 4))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 707) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 708) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 709) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 710) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 711) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 712) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 713) (ns := [1073758272]) (w := 1073758272) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 714) (ns := [10816, 1073758272]) (w := 4611756662049483328) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 715) (ns := [3648, 1073758272]) (w := 4611756662049476160) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 716) (ns := [1352663072]) (w := 1352663072) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 717) (ns := [1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 718) (ns := [260]) (w := 260) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 719) (ns := [256]) (w := 256) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 720) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 721) (i := 0) (u := 2) (a := it % 2) (st := 6) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 722) (ns := [3648, 2]) (w := 3650) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 723) (ns := [10816, 2]) (w := 10818) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 724) (ns := [10818, 1073758272]) (w := 4611756662049483330) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 725) (ns := [3650, 1073758272]) (w := 4611756662049476162) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 726) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 727) (i := 1) (u := 2) (a := it % 2) (st := 6) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 728) (ns := [3648, 4]) (w := 3652) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 729) (ns := [10816, 4]) (w := 10820) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 730) (ns := [10820, 1073758272]) (w := 4611756662049483332) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(587, 4611756662049483332), (585, 3652), (578, 256), (577, 260), (576, 1), (575, 1352663072), (572, 1073758272), (558, (adr t.1 48)), (554, 10816), (552, 3648), (551, P), (548, 6), (11, (k.arg 0)), (15, 1), (375, ((if ln t < 8 then 576 + 512 * ln t else 0))), (378, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (381, t.1), (380, (pre k G)), (384, G), (385, it), (418, (128 * (it % 2))), (419, (adr t.1 (8 * (it % 2) + 213184))), (420, (8 * a + 4))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 731) (ns := [3652, 1073758272]) (w := 4611756662049476164) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 732) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 733) (i := 2) (u := 2) (a := it % 2) (st := 6) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 734) (ns := [3648, 6]) (w := 3654) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 735) (ns := [10816, 6]) (w := 10822) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 736) (ns := [10822, 1073758272]) (w := 4611756662049483334) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 737) (ns := [3654, 1073758272]) (w := 4611756662049476166) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 738) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 739) (i := 3) (u := 2) (a := it % 2) (st := 6) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.wbar (pc := 740) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.alu (pc := 741) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 742) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 743) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 744) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 745) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 746) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 747) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 748) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 749) (ns := [(adr t.1 48), 213120]) (w := (adr t.1 213168)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 750) (ns := [3]) (w := 3) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.commit (pc := 751) (o := 213168) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) ?_
  refine Go.wbar (pc := 752) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := [(551, P), (548, 6), (11, (k.arg 0)), (15, 1), (375, ((if ln t < 8 then 576 + 512 * ln t else 0))), (378, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (381, t.1), (380, (pre k G)), (384, G), (385, it), (418, (128 * (it % 2))), (419, (adr t.1 (8 * (it % 2) + 213184))), (420, (8 * a + 4))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem w1_7el (h : Setup k d) {m : Nat} {G it a P W : Nat} {e : Prop} [Decidable e] (hr : t.1.val % 2 = 0) (hE : e) (he : (if W = ln t then 1 else 0) = 1) (hW : W = Elected k t.1 (wp t)) (ha : a = 1) (hP : P = (2 * it + a) % 2) (hm : m = 6 + 8 * (16 * it + 8 * a + 7) + it)
    (cont : Go k d t n 835 (m + 9) 4 [(608, P), (605, 7), (11, (k.arg 0)), (15, 1), (375, ((if ln t < 8 then 576 + 512 * ln t else 0))), (378, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (381, t.1), (380, (pre k G)), (384, G), (385, it), (418, (128 * (it % 2))), (419, (adr t.1 (8 * (it % 2) + 213184))), (420, (8 * a + 4))] F) :
    Go k d t (n + 82) 753 m 4 [(11, (k.arg 0)), (15, 1), (375, ((if ln t < 8 then 576 + 512 * ln t else 0))), (378, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (381, t.1), (380, (pre k G)), (384, G), (385, it), (418, (128 * (it % 2))), (419, (adr t.1 (8 * (it % 2) + 213184))), (420, (8 * a + 4)), (548, 6), (551, P)] (step1b e (16 * it + 8 * a + 7) ++ F) := by
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  have e0 : (16 * it + 8 * a + 7) % 8 = 7 := by omega
  have e1 : (16 * it + 8 * a + 7) / 8 = 2 * it + a := by omega
  have e2 : (16 * it + 8 * a + 7) / 16 = it := by omega
  have e3 : (16 * it + 8 * a + 7) % 4 = 3 := by omega
  have e4 : ((8 * a + 7 = 15) = True) := eq_true (by omega)
  have e5 : (16 * it + 8 * a + 7) % 16 = 8 * a + 7 := by omega
  have e6 : ((3 : Nat) = 0) = False := eq_false (by decide)
  simp only [step1b, only, hE, e0, e1, e2, e3, e4, e5, e6, List.cons_append, List.nil_append, List.append_nil, List.append_assoc, ↓reduceIte]
  refine Go.alu (pc := 753) (ns := [6, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 754) (ns := [6, 1]) (w := 7) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 755) (ns := [0, 7, 0]) (w := 7) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 756) (ns := [7, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 757) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 758) (ns := [P, 0]) (w := P) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.shfl (pc := 759) (bv := 7) (arg := 4160) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by split <;> omega) rfl ?_
  refine Go.shfl (pc := 760) (bv := 7) (arg := 11840) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by split <;> omega) rfl ?_
  refine Go.alu (pc := 761) (ns := [7, 3]) (w := 56) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 762) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 763) (ns := [(adr t.1 0), 56]) (w := (adr t.1 56)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 764) (ns := [(adr t.1 56), 212992]) (w := (adr t.1 213048)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 765) (ns := [10000000]) (w := 10000000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 766) (o := 213048) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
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
  refine Go.sel (b' := [(620, 0), (619, 4294967295), (615, (adr t.1 56)), (611, 11840), (609, 4160), (608, P), (605, 7), (11, (k.arg 0)), (15, 1), (375, ((if ln t < 8 then 576 + 512 * ln t else 0))), (378, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (381, t.1), (380, (pre k G)), (384, G), (385, it), (418, (128 * (it % 2))), (419, (adr t.1 (8 * (it % 2) + 213184))), (420, (8 * a + 4))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 777) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 778) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 779) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 780) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 781) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 782) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 783) (ns := [1073758272]) (w := 1073758272) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 784) (ns := [11840, 1073758272]) (w := 4611756662049484352) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 785) (ns := [4160, 1073758272]) (w := 4611756662049476672) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 786) (ns := [1889534000]) (w := 1889534000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 787) (ns := [1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 788) (ns := [260]) (w := 260) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 789) (ns := [256]) (w := 256) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 790) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 791) (i := 0) (u := 3) (a := it % 2) (st := 7) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 792) (ns := [4160, 2]) (w := 4162) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 793) (ns := [11840, 2]) (w := 11842) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 794) (ns := [11842, 1073758272]) (w := 4611756662049484354) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 795) (ns := [4162, 1073758272]) (w := 4611756662049476674) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 796) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 797) (i := 1) (u := 3) (a := it % 2) (st := 7) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 798) (ns := [4160, 4]) (w := 4164) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 799) (ns := [11840, 4]) (w := 11844) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 800) (ns := [11844, 1073758272]) (w := 4611756662049484356) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(644, 4611756662049484356), (642, 4164), (635, 256), (634, 260), (633, 1), (632, 1889534000), (629, 1073758272), (615, (adr t.1 56)), (611, 11840), (609, 4160), (608, P), (605, 7), (11, (k.arg 0)), (15, 1), (375, ((if ln t < 8 then 576 + 512 * ln t else 0))), (378, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (381, t.1), (380, (pre k G)), (384, G), (385, it), (418, (128 * (it % 2))), (419, (adr t.1 (8 * (it % 2) + 213184))), (420, (8 * a + 4))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 801) (ns := [4164, 1073758272]) (w := 4611756662049476676) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 802) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 803) (i := 2) (u := 3) (a := it % 2) (st := 7) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 804) (ns := [4160, 6]) (w := 4166) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 805) (ns := [11840, 6]) (w := 11846) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 806) (ns := [11846, 1073758272]) (w := 4611756662049484358) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 807) (ns := [4166, 1073758272]) (w := 4611756662049476678) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 808) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 809) (i := 3) (u := 3) (a := it % 2) (st := 7) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.wbar (pc := 810) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.alu (pc := 811) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 812) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 813) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 814) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 815) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 816) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 817) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 818) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 819) (ns := [(adr t.1 56), 213120]) (w := (adr t.1 213176)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 820) (ns := [3]) (w := 3) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.commit (pc := 821) (o := 213176) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) ?_
  refine Go.alu (pc := 822) (ns := [(8 * a + 4), 12]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_zero (by omega))) ?_
  refine Go.past (pc := 823) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 824) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(661, 4294967295), (608, P), (605, 7), (11, (k.arg 0)), (15, 1), (375, ((if ln t < 8 then 576 + 512 * ln t else 0))), (378, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (381, t.1), (380, (pre k G)), (384, G), (385, it), (418, (128 * (it % 2))), (419, (adr t.1 (8 * (it % 2) + 213184))), (420, (8 * a + 4))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 825) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 826) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 827) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 828) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 829) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 830) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 831) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 832) (ns := [3]) (w := 3) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.commit (pc := 833) (o := (8 * (it % 2) + 213184)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) ?_
  refine Go.wbar (pc := 834) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := [(608, P), (605, 7), (11, (k.arg 0)), (15, 1), (375, ((if ln t < 8 then 576 + 512 * ln t else 0))), (378, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (381, t.1), (380, (pre k G)), (384, G), (385, it), (418, (128 * (it % 2))), (419, (adr t.1 (8 * (it % 2) + 213184))), (420, (8 * a + 4))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem w1_7e (h : Setup k d) {m : Nat} {G it a P W : Nat} {e : Prop} [Decidable e] (hr : t.1.val % 2 = 0) (hE : e) (he : (if W = ln t then 1 else 0) = 1) (hW : W = Elected k t.1 (wp t)) (ha : a < 1) (hP : P = (2 * it + a) % 2) (hm : m = 6 + 8 * (16 * it + 8 * a + 7) + it)
    (cont : Go k d t n 835 (m + 8) 4 [(608, P), (605, 7), (11, (k.arg 0)), (15, 1), (375, ((if ln t < 8 then 576 + 512 * ln t else 0))), (378, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (381, t.1), (380, (pre k G)), (384, G), (385, it), (418, (128 * (it % 2))), (419, (adr t.1 (8 * (it % 2) + 213184))), (420, (8 * a + 4))] F) :
    Go k d t (n + 72) 753 m 4 [(11, (k.arg 0)), (15, 1), (375, ((if ln t < 8 then 576 + 512 * ln t else 0))), (378, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (381, t.1), (380, (pre k G)), (384, G), (385, it), (418, (128 * (it % 2))), (419, (adr t.1 (8 * (it % 2) + 213184))), (420, (8 * a + 4)), (548, 6), (551, P)] (step1b e (16 * it + 8 * a + 7) ++ F) := by
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  have e0 : (16 * it + 8 * a + 7) % 8 = 7 := by omega
  have e1 : (16 * it + 8 * a + 7) / 8 = 2 * it + a := by omega
  have e2 : (16 * it + 8 * a + 7) / 16 = it := by omega
  have e3 : (16 * it + 8 * a + 7) % 4 = 3 := by omega
  have e4 : ((8 * a + 7 = 15) = False) := eq_false (by omega)
  have e5 : (16 * it + 8 * a + 7) % 16 = 8 * a + 7 := by omega
  have e6 : ((3 : Nat) = 0) = False := eq_false (by decide)
  simp only [step1b, only, hE, e0, e1, e2, e3, e4, e5, e6, List.cons_append, List.nil_append, List.append_nil, List.append_assoc, ↓reduceIte]
  refine Go.alu (pc := 753) (ns := [6, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 754) (ns := [6, 1]) (w := 7) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 755) (ns := [0, 7, 0]) (w := 7) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 756) (ns := [7, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 757) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 758) (ns := [P, 0]) (w := P) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.shfl (pc := 759) (bv := 7) (arg := 4160) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by split <;> omega) rfl ?_
  refine Go.shfl (pc := 760) (bv := 7) (arg := 11840) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by split <;> omega) rfl ?_
  refine Go.alu (pc := 761) (ns := [7, 3]) (w := 56) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 762) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 763) (ns := [(adr t.1 0), 56]) (w := (adr t.1 56)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 764) (ns := [(adr t.1 56), 212992]) (w := (adr t.1 213048)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 765) (ns := [10000000]) (w := 10000000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 766) (o := 213048) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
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
  refine Go.sel (b' := [(620, 0), (619, 4294967295), (615, (adr t.1 56)), (611, 11840), (609, 4160), (608, P), (605, 7), (11, (k.arg 0)), (15, 1), (375, ((if ln t < 8 then 576 + 512 * ln t else 0))), (378, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (381, t.1), (380, (pre k G)), (384, G), (385, it), (418, (128 * (it % 2))), (419, (adr t.1 (8 * (it % 2) + 213184))), (420, (8 * a + 4))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 777) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 778) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 779) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 780) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 781) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 782) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 783) (ns := [1073758272]) (w := 1073758272) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 784) (ns := [11840, 1073758272]) (w := 4611756662049484352) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 785) (ns := [4160, 1073758272]) (w := 4611756662049476672) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 786) (ns := [1889534000]) (w := 1889534000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 787) (ns := [1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 788) (ns := [260]) (w := 260) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 789) (ns := [256]) (w := 256) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 790) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 791) (i := 0) (u := 3) (a := it % 2) (st := 7) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 792) (ns := [4160, 2]) (w := 4162) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 793) (ns := [11840, 2]) (w := 11842) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 794) (ns := [11842, 1073758272]) (w := 4611756662049484354) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 795) (ns := [4162, 1073758272]) (w := 4611756662049476674) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 796) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 797) (i := 1) (u := 3) (a := it % 2) (st := 7) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 798) (ns := [4160, 4]) (w := 4164) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 799) (ns := [11840, 4]) (w := 11844) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 800) (ns := [11844, 1073758272]) (w := 4611756662049484356) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(644, 4611756662049484356), (642, 4164), (635, 256), (634, 260), (633, 1), (632, 1889534000), (629, 1073758272), (615, (adr t.1 56)), (611, 11840), (609, 4160), (608, P), (605, 7), (11, (k.arg 0)), (15, 1), (375, ((if ln t < 8 then 576 + 512 * ln t else 0))), (378, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (381, t.1), (380, (pre k G)), (384, G), (385, it), (418, (128 * (it % 2))), (419, (adr t.1 (8 * (it % 2) + 213184))), (420, (8 * a + 4))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 801) (ns := [4164, 1073758272]) (w := 4611756662049476676) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 802) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 803) (i := 2) (u := 3) (a := it % 2) (st := 7) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 804) (ns := [4160, 6]) (w := 4166) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 805) (ns := [11840, 6]) (w := 11846) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 806) (ns := [11846, 1073758272]) (w := 4611756662049484358) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 807) (ns := [4166, 1073758272]) (w := 4611756662049476678) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 808) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 809) (i := 3) (u := 3) (a := it % 2) (st := 7) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.wbar (pc := 810) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.alu (pc := 811) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 812) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 813) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 814) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 815) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 816) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 817) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 818) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 819) (ns := [(adr t.1 56), 213120]) (w := (adr t.1 213176)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 820) (ns := [3]) (w := 3) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.commit (pc := 821) (o := 213176) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) ?_
  refine Go.alu (pc := 822) (ns := [(8 * a + 4), 12]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.taken (pc := 823) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.wbar (pc := 834) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := [(608, P), (605, 7), (11, (k.arg 0)), (15, 1), (375, ((if ln t < 8 then 576 + 512 * ln t else 0))), (378, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (381, t.1), (380, (pre k G)), (384, G), (385, it), (418, (128 * (it % 2))), (419, (adr t.1 (8 * (it % 2) + 213184))), (420, (8 * a + 4))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

end
end Lachesis.MoeGemmSecond
