import Kernels.MoeGemm.Walk

/-! # A step of the warp that multiplies

Written by `scripts/walk1.py`. -/

namespace Lachesis.MoeGemm
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {n : Nat} {F : List Entry}

theorem w1_4e (h : Setup k d) {m : Nat} {G it a P W : Nat} {e : Prop} [Decidable e] (hr : t.1.val % 2 = 0) (hE : e) (he : (if W = ln t then 1 else 0) = 1) (hW : W = Elected k t.1 (wp t)) (ha : a < 7) (hP : P = (7 * it + a) % 2) (hm : m = 6 + 8 * (56 * it + 8 * a + 4) + it)
    (cont : Go k d t n 615 (m + 8) 4 [(11, (k.arg 0)), (15, 1), (377, ((if ln t < 8 then 576 + 512 * ln t else 0))), (380, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (383, t.1), (382, (pre k G)), (386, G), (387, it), (420, (128 * (it % 2))), (421, (adr t.1 (8 * (it % 2) + 213184))), (422, (8 * a + 4)), (384, 4), (385, P)] F) :
    Go k d t (n + 84) 531 m 4 [(11, (k.arg 0)), (15, 1), (377, ((if ln t < 8 then 576 + 512 * ln t else 0))), (380, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (383, t.1), (382, (pre k G)), (386, G), (387, it), (420, (128 * (it % 2))), (421, (adr t.1 (8 * (it % 2) + 213184))), (422, (8 * a + 4)), (384, 4), (385, P)] (step1b e (56 * it + 8 * a + 4) ++ F) := by
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  have e0 : (56 * it + 8 * a + 4) % 8 = 4 := by omega
  have e1 : (56 * it + 8 * a + 4) / 8 = 7 * it + a := by omega
  have e2 : (56 * it + 8 * a + 4) / 56 = it := by omega
  have e3 : (56 * it + 8 * a + 4) % 4 = 0 := by omega
  have e4 : ((8 * a + 4 = 55) = False) := eq_false (by omega)
  have e5 : (56 * it + 8 * a + 4) % 56 = 8 * a + 4 := by omega
  simp only [step1b, only, hE, e0, e1, e2, e3, e4, e5, List.cons_append, List.nil_append, List.append_nil, List.append_assoc, ↓reduceIte]
  refine Go.shfl (pc := 531) (bv := 4) (arg := 2624) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by split <;> omega) rfl ?_
  refine Go.shfl (pc := 532) (bv := 4) (arg := 8768) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by split <;> omega) rfl ?_
  refine Go.alu (pc := 533) (ns := [4, 3]) (w := 32) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 534) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 535) (ns := [(adr t.1 0), 32]) (w := (adr t.1 32)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 536) (ns := [(adr t.1 32), 212992]) (w := (adr t.1 213024)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 537) (ns := [10000000]) (w := 10000000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 538) (o := 213024) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.fence (pc := 539) h rfl rfl (by first | rfl | omega) ?_
  refine Go.fence (pc := 540) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 541) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 542) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 543) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 544) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 545) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 546) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 547) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 548) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 549) (ns := [4, 504, (adr t.1 32)]) (w := (adr t.1 2048)) (h.text t) rfl rfl rfl rfl rfl (sMad (by omega) (by omega)) ?_
  refine Go.alu (pc := 550) (ns := [(adr t.1 2048), 204800]) (w := (adr t.1 206848)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 551) (ns := [(adr t.1 206848), 4]) (w := 12992) (h.text t) rfl rfl rfl rfl rfl (sShr hr (by omega) (by omega)) ?_
  refine Go.alu (pc := 552) (ns := [12992, 16352]) (w := 12992) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 553) (ns := [12992]) (w := 12992) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 554) (ns := [12992, 70403103916032]) (w := 70403103929024) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(444, 70403103929024), (439, (adr t.1 2048)), (429, (adr t.1 32)), (425, 8768), (423, 2624), (11, (k.arg 0)), (15, 1), (377, ((if ln t < 8 then 576 + 512 * ln t else 0))), (380, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (383, t.1), (382, (pre k G)), (386, G), (387, it), (420, (128 * (it % 2))), (421, (adr t.1 (8 * (it % 2) + 213184))), (422, (8 * a + 4)), (384, 4), (385, P)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 555) (ns := [256]) (w := 256) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.cp (pc := 556) (o := 206848) (st := 207872) h rfl rfl (by first | rfl | omega) rfl rfl (by decide +kernel) rfl (by decide) (by decide) (by simp only [sfaAt, sfbAt]) rfl ?_
  refine Go.alu (pc := 557) (ns := [(adr t.1 2048), 208896]) (w := (adr t.1 210944)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 558) (ns := [(adr t.1 210944), 4]) (w := 13248) (h.text t) rfl rfl rfl rfl rfl (sShr hr (by omega) (by omega)) ?_
  refine Go.alu (pc := 559) (ns := [13248, 16352]) (w := 13248) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 560) (ns := [13248]) (w := 13248) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 561) (ns := [13248, 70403103916032]) (w := 70403103929280) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 562) (ns := [260]) (w := 260) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.cp (pc := 563) (o := 210944) (st := 211968) h rfl rfl (by first | rfl | omega) rfl rfl (by decide +kernel) rfl (by decide) (by decide) (by simp only [sfaAt, sfbAt]) rfl ?_
  refine Go.wbar (pc := 564) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.alu (pc := 565) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 566) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 567) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 568) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 569) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 570) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 571) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 572) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 573) (ns := [1073758272]) (w := 1073758272) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 574) (ns := [8768, 1073758272]) (w := 4611756662049481280) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 575) (ns := [2624, 1073758272]) (w := 4611756662049475136) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 576) (ns := [(8 * a + 4), 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.alu (pc := 577) (ns := [1, 0, 1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 578) (ns := [278921216]) (w := 278921216) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(463, 278921216), (462, 1), (460, 4611756662049475136), (459, 4611756662049481280), (458, 1073758272), (429, (adr t.1 32)), (425, 8768), (423, 2624), (11, (k.arg 0)), (15, 1), (377, ((if ln t < 8 then 576 + 512 * ln t else 0))), (380, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (383, t.1), (382, (pre k G)), (386, G), (387, it), (420, (128 * (it % 2))), (421, (adr t.1 (8 * (it % 2) + 213184))), (422, (8 * a + 4)), (384, 4), (385, P)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 579) (ns := [260]) (w := 260) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 580) (ns := [256]) (w := 256) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 581) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.mma (pc := 582) (i := 0) (u := 0) (a := it % 2) (st := 4) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl (decide_eq_true (by omega)) (by omega) ?_
  refine Go.alu (pc := 583) (ns := [2624, 2]) (w := 2626) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 584) (ns := [8768, 2]) (w := 8770) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 585) (ns := [8770, 1073758272]) (w := 4611756662049481282) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 586) (ns := [2626, 1073758272]) (w := 4611756662049475138) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 587) (ns := [1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 588) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 589) (i := 1) (u := 0) (a := it % 2) (st := 4) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 590) (ns := [2624, 4]) (w := 2628) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 591) (ns := [8768, 4]) (w := 8772) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 592) (ns := [8772, 1073758272]) (w := 4611756662049481284) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 593) (ns := [2628, 1073758272]) (w := 4611756662049475140) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 594) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 595) (i := 2) (u := 0) (a := it % 2) (st := 4) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 596) (ns := [2624, 6]) (w := 2630) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 597) (ns := [8768, 6]) (w := 8774) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 598) (ns := [8774, 1073758272]) (w := 4611756662049481286) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 599) (ns := [2630, 1073758272]) (w := 4611756662049475142) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 600) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 601) (i := 3) (u := 0) (a := it % 2) (st := 4) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.wbar (pc := 602) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := [(429, (adr t.1 32)), (11, (k.arg 0)), (15, 1), (377, ((if ln t < 8 then 576 + 512 * ln t else 0))), (380, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (383, t.1), (382, (pre k G)), (386, G), (387, it), (420, (128 * (it % 2))), (421, (adr t.1 (8 * (it % 2) + 213184))), (422, (8 * a + 4)), (384, 4), (385, P)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 603) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 604) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 605) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 606) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 607) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 608) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 609) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 610) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 611) (ns := [(adr t.1 32), 213120]) (w := (adr t.1 213152)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 612) (ns := [3]) (w := 3) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.commit (pc := 613) (o := 213152) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) ?_
  refine Go.wbar (pc := 614) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := [(11, (k.arg 0)), (15, 1), (377, ((if ln t < 8 then 576 + 512 * ln t else 0))), (380, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (383, t.1), (382, (pre k G)), (386, G), (387, it), (420, (128 * (it % 2))), (421, (adr t.1 (8 * (it % 2) + 213184))), (422, (8 * a + 4)), (384, 4), (385, P)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem w1_5e (h : Setup k d) {m : Nat} {G it a P W : Nat} {e : Prop} [Decidable e] (hr : t.1.val % 2 = 0) (hE : e) (he : (if W = ln t then 1 else 0) = 1) (hW : W = Elected k t.1 (wp t)) (ha : a < 7) (hP : P = (7 * it + a) % 2) (hm : m = 6 + 8 * (56 * it + 8 * a + 5) + it)
    (cont : Go k d t n 685 (m + 8) 4 [(496, P), (493, 5), (11, (k.arg 0)), (15, 1), (377, ((if ln t < 8 then 576 + 512 * ln t else 0))), (380, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (383, t.1), (382, (pre k G)), (386, G), (387, it), (420, (128 * (it % 2))), (421, (adr t.1 (8 * (it % 2) + 213184))), (422, (8 * a + 4))] F) :
    Go k d t (n + 70) 615 m 4 [(11, (k.arg 0)), (15, 1), (377, ((if ln t < 8 then 576 + 512 * ln t else 0))), (380, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (383, t.1), (382, (pre k G)), (386, G), (387, it), (420, (128 * (it % 2))), (421, (adr t.1 (8 * (it % 2) + 213184))), (422, (8 * a + 4)), (384, 4), (385, P)] (step1b e (56 * it + 8 * a + 5) ++ F) := by
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  have e0 : (56 * it + 8 * a + 5) % 8 = 5 := by omega
  have e1 : (56 * it + 8 * a + 5) / 8 = 7 * it + a := by omega
  have e2 : (56 * it + 8 * a + 5) / 56 = it := by omega
  have e3 : (56 * it + 8 * a + 5) % 4 = 1 := by omega
  have e4 : ((8 * a + 5 = 55) = False) := eq_false (by omega)
  have e5 : (56 * it + 8 * a + 5) % 56 = 8 * a + 5 := by omega
  have e6 : ((1 : Nat) = 0) = False := eq_false (by decide)
  simp only [step1b, only, hE, e0, e1, e2, e3, e4, e5, e6, List.cons_append, List.nil_append, List.append_nil, List.append_assoc, ↓reduceIte]
  refine Go.alu (pc := 615) (ns := [4, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 616) (ns := [4, 1]) (w := 5) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 617) (ns := [0, 5, 0]) (w := 5) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 618) (ns := [5, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 619) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 620) (ns := [P, 0]) (w := P) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.shfl (pc := 621) (bv := 5) (arg := 3136) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by split <;> omega) rfl ?_
  refine Go.shfl (pc := 622) (bv := 5) (arg := 9792) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by split <;> omega) rfl ?_
  refine Go.alu (pc := 623) (ns := [5, 3]) (w := 40) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 624) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 625) (ns := [(adr t.1 0), 40]) (w := (adr t.1 40)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 626) (ns := [(adr t.1 40), 212992]) (w := (adr t.1 213032)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 627) (ns := [10000000]) (w := 10000000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 628) (o := 213032) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.fence (pc := 629) h rfl rfl (by first | rfl | omega) ?_
  refine Go.fence (pc := 630) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 631) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 632) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 633) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 634) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 635) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 636) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 637) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wbar (pc := 638) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := [(508, 0), (507, 4294967295), (503, (adr t.1 40)), (499, 9792), (497, 3136), (496, P), (493, 5), (11, (k.arg 0)), (15, 1), (377, ((if ln t < 8 then 576 + 512 * ln t else 0))), (380, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (383, t.1), (382, (pre k G)), (386, G), (387, it), (420, (128 * (it % 2))), (421, (adr t.1 (8 * (it % 2) + 213184))), (422, (8 * a + 4))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 639) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 640) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 641) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 642) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 643) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 644) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 645) (ns := [1073758272]) (w := 1073758272) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 646) (ns := [9792, 1073758272]) (w := 4611756662049482304) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 647) (ns := [3136, 1073758272]) (w := 4611756662049475648) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 648) (ns := [815792144]) (w := 815792144) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 649) (ns := [1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 650) (ns := [260]) (w := 260) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 651) (ns := [256]) (w := 256) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 652) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 653) (i := 0) (u := 1) (a := it % 2) (st := 5) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 654) (ns := [3136, 2]) (w := 3138) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 655) (ns := [9792, 2]) (w := 9794) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 656) (ns := [9794, 1073758272]) (w := 4611756662049482306) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 657) (ns := [3138, 1073758272]) (w := 4611756662049475650) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 658) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 659) (i := 1) (u := 1) (a := it % 2) (st := 5) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 660) (ns := [3136, 4]) (w := 3140) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 661) (ns := [9792, 4]) (w := 9796) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 662) (ns := [9796, 1073758272]) (w := 4611756662049482308) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(532, 4611756662049482308), (530, 3140), (523, 256), (522, 260), (521, 1), (520, 815792144), (517, 1073758272), (503, (adr t.1 40)), (499, 9792), (497, 3136), (496, P), (493, 5), (11, (k.arg 0)), (15, 1), (377, ((if ln t < 8 then 576 + 512 * ln t else 0))), (380, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (383, t.1), (382, (pre k G)), (386, G), (387, it), (420, (128 * (it % 2))), (421, (adr t.1 (8 * (it % 2) + 213184))), (422, (8 * a + 4))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 663) (ns := [3140, 1073758272]) (w := 4611756662049475652) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 664) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 665) (i := 2) (u := 1) (a := it % 2) (st := 5) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 666) (ns := [3136, 6]) (w := 3142) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 667) (ns := [9792, 6]) (w := 9798) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 668) (ns := [9798, 1073758272]) (w := 4611756662049482310) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 669) (ns := [3142, 1073758272]) (w := 4611756662049475654) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 670) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 671) (i := 3) (u := 1) (a := it % 2) (st := 5) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.wbar (pc := 672) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.alu (pc := 673) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 674) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 675) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 676) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 677) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 678) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 679) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 680) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 681) (ns := [(adr t.1 40), 213120]) (w := (adr t.1 213160)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 682) (ns := [3]) (w := 3) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.commit (pc := 683) (o := 213160) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) ?_
  refine Go.wbar (pc := 684) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := [(496, P), (493, 5), (11, (k.arg 0)), (15, 1), (377, ((if ln t < 8 then 576 + 512 * ln t else 0))), (380, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (383, t.1), (382, (pre k G)), (386, G), (387, it), (420, (128 * (it % 2))), (421, (adr t.1 (8 * (it % 2) + 213184))), (422, (8 * a + 4))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem w1_6e (h : Setup k d) {m : Nat} {G it a P W : Nat} {e : Prop} [Decidable e] (hr : t.1.val % 2 = 0) (hE : e) (he : (if W = ln t then 1 else 0) = 1) (hW : W = Elected k t.1 (wp t)) (ha : a < 7) (hP : P = (7 * it + a) % 2) (hm : m = 6 + 8 * (56 * it + 8 * a + 6) + it)
    (cont : Go k d t n 755 (m + 8) 4 [(553, P), (550, 6), (11, (k.arg 0)), (15, 1), (377, ((if ln t < 8 then 576 + 512 * ln t else 0))), (380, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (383, t.1), (382, (pre k G)), (386, G), (387, it), (420, (128 * (it % 2))), (421, (adr t.1 (8 * (it % 2) + 213184))), (422, (8 * a + 4))] F) :
    Go k d t (n + 70) 685 m 4 [(11, (k.arg 0)), (15, 1), (377, ((if ln t < 8 then 576 + 512 * ln t else 0))), (380, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (383, t.1), (382, (pre k G)), (386, G), (387, it), (420, (128 * (it % 2))), (421, (adr t.1 (8 * (it % 2) + 213184))), (422, (8 * a + 4)), (493, 5), (496, P)] (step1b e (56 * it + 8 * a + 6) ++ F) := by
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  have e0 : (56 * it + 8 * a + 6) % 8 = 6 := by omega
  have e1 : (56 * it + 8 * a + 6) / 8 = 7 * it + a := by omega
  have e2 : (56 * it + 8 * a + 6) / 56 = it := by omega
  have e3 : (56 * it + 8 * a + 6) % 4 = 2 := by omega
  have e4 : ((8 * a + 6 = 55) = False) := eq_false (by omega)
  have e5 : (56 * it + 8 * a + 6) % 56 = 8 * a + 6 := by omega
  have e6 : ((2 : Nat) = 0) = False := eq_false (by decide)
  simp only [step1b, only, hE, e0, e1, e2, e3, e4, e5, e6, List.cons_append, List.nil_append, List.append_nil, List.append_assoc, ↓reduceIte]
  refine Go.alu (pc := 685) (ns := [5, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 686) (ns := [5, 1]) (w := 6) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 687) (ns := [0, 6, 0]) (w := 6) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 688) (ns := [6, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 689) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 690) (ns := [P, 0]) (w := P) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.shfl (pc := 691) (bv := 6) (arg := 3648) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by split <;> omega) rfl ?_
  refine Go.shfl (pc := 692) (bv := 6) (arg := 10816) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by split <;> omega) rfl ?_
  refine Go.alu (pc := 693) (ns := [6, 3]) (w := 48) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 694) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 695) (ns := [(adr t.1 0), 48]) (w := (adr t.1 48)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 696) (ns := [(adr t.1 48), 212992]) (w := (adr t.1 213040)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 697) (ns := [10000000]) (w := 10000000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 698) (o := 213040) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.fence (pc := 699) h rfl rfl (by first | rfl | omega) ?_
  refine Go.fence (pc := 700) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 701) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 702) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 703) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 704) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 705) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 706) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 707) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wbar (pc := 708) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := [(565, 0), (564, 4294967295), (560, (adr t.1 48)), (556, 10816), (554, 3648), (553, P), (550, 6), (11, (k.arg 0)), (15, 1), (377, ((if ln t < 8 then 576 + 512 * ln t else 0))), (380, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (383, t.1), (382, (pre k G)), (386, G), (387, it), (420, (128 * (it % 2))), (421, (adr t.1 (8 * (it % 2) + 213184))), (422, (8 * a + 4))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 709) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 710) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 711) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 712) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 713) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 714) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 715) (ns := [1073758272]) (w := 1073758272) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 716) (ns := [10816, 1073758272]) (w := 4611756662049483328) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 717) (ns := [3648, 1073758272]) (w := 4611756662049476160) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 718) (ns := [1352663072]) (w := 1352663072) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 719) (ns := [1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 720) (ns := [260]) (w := 260) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 721) (ns := [256]) (w := 256) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 722) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 723) (i := 0) (u := 2) (a := it % 2) (st := 6) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 724) (ns := [3648, 2]) (w := 3650) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 725) (ns := [10816, 2]) (w := 10818) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 726) (ns := [10818, 1073758272]) (w := 4611756662049483330) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 727) (ns := [3650, 1073758272]) (w := 4611756662049476162) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 728) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 729) (i := 1) (u := 2) (a := it % 2) (st := 6) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 730) (ns := [3648, 4]) (w := 3652) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 731) (ns := [10816, 4]) (w := 10820) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 732) (ns := [10820, 1073758272]) (w := 4611756662049483332) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(589, 4611756662049483332), (587, 3652), (580, 256), (579, 260), (578, 1), (577, 1352663072), (574, 1073758272), (560, (adr t.1 48)), (556, 10816), (554, 3648), (553, P), (550, 6), (11, (k.arg 0)), (15, 1), (377, ((if ln t < 8 then 576 + 512 * ln t else 0))), (380, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (383, t.1), (382, (pre k G)), (386, G), (387, it), (420, (128 * (it % 2))), (421, (adr t.1 (8 * (it % 2) + 213184))), (422, (8 * a + 4))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 733) (ns := [3652, 1073758272]) (w := 4611756662049476164) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 734) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 735) (i := 2) (u := 2) (a := it % 2) (st := 6) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 736) (ns := [3648, 6]) (w := 3654) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 737) (ns := [10816, 6]) (w := 10822) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 738) (ns := [10822, 1073758272]) (w := 4611756662049483334) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 739) (ns := [3654, 1073758272]) (w := 4611756662049476166) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 740) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 741) (i := 3) (u := 2) (a := it % 2) (st := 6) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.wbar (pc := 742) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.alu (pc := 743) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 744) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 745) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 746) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 747) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 748) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 749) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 750) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 751) (ns := [(adr t.1 48), 213120]) (w := (adr t.1 213168)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 752) (ns := [3]) (w := 3) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.commit (pc := 753) (o := 213168) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) ?_
  refine Go.wbar (pc := 754) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := [(553, P), (550, 6), (11, (k.arg 0)), (15, 1), (377, ((if ln t < 8 then 576 + 512 * ln t else 0))), (380, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (383, t.1), (382, (pre k G)), (386, G), (387, it), (420, (128 * (it % 2))), (421, (adr t.1 (8 * (it % 2) + 213184))), (422, (8 * a + 4))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem w1_7el (h : Setup k d) {m : Nat} {G it a P W : Nat} {e : Prop} [Decidable e] (hr : t.1.val % 2 = 0) (hE : e) (he : (if W = ln t then 1 else 0) = 1) (hW : W = Elected k t.1 (wp t)) (ha : a = 6) (hP : P = (7 * it + a) % 2) (hm : m = 6 + 8 * (56 * it + 8 * a + 7) + it)
    (cont : Go k d t n 837 (m + 9) 4 [(610, P), (607, 7), (11, (k.arg 0)), (15, 1), (377, ((if ln t < 8 then 576 + 512 * ln t else 0))), (380, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (383, t.1), (382, (pre k G)), (386, G), (387, it), (420, (128 * (it % 2))), (421, (adr t.1 (8 * (it % 2) + 213184))), (422, (8 * a + 4))] F) :
    Go k d t (n + 82) 755 m 4 [(11, (k.arg 0)), (15, 1), (377, ((if ln t < 8 then 576 + 512 * ln t else 0))), (380, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (383, t.1), (382, (pre k G)), (386, G), (387, it), (420, (128 * (it % 2))), (421, (adr t.1 (8 * (it % 2) + 213184))), (422, (8 * a + 4)), (550, 6), (553, P)] (step1b e (56 * it + 8 * a + 7) ++ F) := by
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  have e0 : (56 * it + 8 * a + 7) % 8 = 7 := by omega
  have e1 : (56 * it + 8 * a + 7) / 8 = 7 * it + a := by omega
  have e2 : (56 * it + 8 * a + 7) / 56 = it := by omega
  have e3 : (56 * it + 8 * a + 7) % 4 = 3 := by omega
  have e4 : ((8 * a + 7 = 55) = True) := eq_true (by omega)
  have e5 : (56 * it + 8 * a + 7) % 56 = 8 * a + 7 := by omega
  have e6 : ((3 : Nat) = 0) = False := eq_false (by decide)
  simp only [step1b, only, hE, e0, e1, e2, e3, e4, e5, e6, List.cons_append, List.nil_append, List.append_nil, List.append_assoc, ↓reduceIte]
  refine Go.alu (pc := 755) (ns := [6, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 756) (ns := [6, 1]) (w := 7) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 757) (ns := [0, 7, 0]) (w := 7) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 758) (ns := [7, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 759) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 760) (ns := [P, 0]) (w := P) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.shfl (pc := 761) (bv := 7) (arg := 4160) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by split <;> omega) rfl ?_
  refine Go.shfl (pc := 762) (bv := 7) (arg := 11840) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by split <;> omega) rfl ?_
  refine Go.alu (pc := 763) (ns := [7, 3]) (w := 56) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 764) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 765) (ns := [(adr t.1 0), 56]) (w := (adr t.1 56)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 766) (ns := [(adr t.1 56), 212992]) (w := (adr t.1 213048)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 767) (ns := [10000000]) (w := 10000000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 768) (o := 213048) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.fence (pc := 769) h rfl rfl (by first | rfl | omega) ?_
  refine Go.fence (pc := 770) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 771) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 772) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 773) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 774) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 775) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 776) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 777) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wbar (pc := 778) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := [(622, 0), (621, 4294967295), (617, (adr t.1 56)), (613, 11840), (611, 4160), (610, P), (607, 7), (11, (k.arg 0)), (15, 1), (377, ((if ln t < 8 then 576 + 512 * ln t else 0))), (380, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (383, t.1), (382, (pre k G)), (386, G), (387, it), (420, (128 * (it % 2))), (421, (adr t.1 (8 * (it % 2) + 213184))), (422, (8 * a + 4))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 779) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 780) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 781) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 782) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 783) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 784) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 785) (ns := [1073758272]) (w := 1073758272) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 786) (ns := [11840, 1073758272]) (w := 4611756662049484352) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 787) (ns := [4160, 1073758272]) (w := 4611756662049476672) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 788) (ns := [1889534000]) (w := 1889534000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 789) (ns := [1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 790) (ns := [260]) (w := 260) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 791) (ns := [256]) (w := 256) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 792) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 793) (i := 0) (u := 3) (a := it % 2) (st := 7) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 794) (ns := [4160, 2]) (w := 4162) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 795) (ns := [11840, 2]) (w := 11842) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 796) (ns := [11842, 1073758272]) (w := 4611756662049484354) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 797) (ns := [4162, 1073758272]) (w := 4611756662049476674) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 798) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 799) (i := 1) (u := 3) (a := it % 2) (st := 7) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 800) (ns := [4160, 4]) (w := 4164) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 801) (ns := [11840, 4]) (w := 11844) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 802) (ns := [11844, 1073758272]) (w := 4611756662049484356) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(646, 4611756662049484356), (644, 4164), (637, 256), (636, 260), (635, 1), (634, 1889534000), (631, 1073758272), (617, (adr t.1 56)), (613, 11840), (611, 4160), (610, P), (607, 7), (11, (k.arg 0)), (15, 1), (377, ((if ln t < 8 then 576 + 512 * ln t else 0))), (380, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (383, t.1), (382, (pre k G)), (386, G), (387, it), (420, (128 * (it % 2))), (421, (adr t.1 (8 * (it % 2) + 213184))), (422, (8 * a + 4))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 803) (ns := [4164, 1073758272]) (w := 4611756662049476676) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 804) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 805) (i := 2) (u := 3) (a := it % 2) (st := 7) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 806) (ns := [4160, 6]) (w := 4166) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 807) (ns := [11840, 6]) (w := 11846) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 808) (ns := [11846, 1073758272]) (w := 4611756662049484358) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 809) (ns := [4166, 1073758272]) (w := 4611756662049476678) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 810) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 811) (i := 3) (u := 3) (a := it % 2) (st := 7) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.wbar (pc := 812) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.alu (pc := 813) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 814) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 815) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 816) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 817) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 818) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 819) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 820) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 821) (ns := [(adr t.1 56), 213120]) (w := (adr t.1 213176)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 822) (ns := [3]) (w := 3) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.commit (pc := 823) (o := 213176) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) ?_
  refine Go.alu (pc := 824) (ns := [(8 * a + 4), 52]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_zero (by omega))) ?_
  refine Go.past (pc := 825) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 826) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(663, 4294967295), (610, P), (607, 7), (11, (k.arg 0)), (15, 1), (377, ((if ln t < 8 then 576 + 512 * ln t else 0))), (380, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (383, t.1), (382, (pre k G)), (386, G), (387, it), (420, (128 * (it % 2))), (421, (adr t.1 (8 * (it % 2) + 213184))), (422, (8 * a + 4))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 827) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 828) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 829) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 830) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 831) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 832) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 833) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 834) (ns := [3]) (w := 3) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.commit (pc := 835) (o := (8 * (it % 2) + 213184)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) ?_
  refine Go.wbar (pc := 836) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := [(610, P), (607, 7), (11, (k.arg 0)), (15, 1), (377, ((if ln t < 8 then 576 + 512 * ln t else 0))), (380, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (383, t.1), (382, (pre k G)), (386, G), (387, it), (420, (128 * (it % 2))), (421, (adr t.1 (8 * (it % 2) + 213184))), (422, (8 * a + 4))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem w1_7e (h : Setup k d) {m : Nat} {G it a P W : Nat} {e : Prop} [Decidable e] (hr : t.1.val % 2 = 0) (hE : e) (he : (if W = ln t then 1 else 0) = 1) (hW : W = Elected k t.1 (wp t)) (ha : a < 6) (hP : P = (7 * it + a) % 2) (hm : m = 6 + 8 * (56 * it + 8 * a + 7) + it)
    (cont : Go k d t n 837 (m + 8) 4 [(610, P), (607, 7), (11, (k.arg 0)), (15, 1), (377, ((if ln t < 8 then 576 + 512 * ln t else 0))), (380, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (383, t.1), (382, (pre k G)), (386, G), (387, it), (420, (128 * (it % 2))), (421, (adr t.1 (8 * (it % 2) + 213184))), (422, (8 * a + 4))] F) :
    Go k d t (n + 72) 755 m 4 [(11, (k.arg 0)), (15, 1), (377, ((if ln t < 8 then 576 + 512 * ln t else 0))), (380, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (383, t.1), (382, (pre k G)), (386, G), (387, it), (420, (128 * (it % 2))), (421, (adr t.1 (8 * (it % 2) + 213184))), (422, (8 * a + 4)), (550, 6), (553, P)] (step1b e (56 * it + 8 * a + 7) ++ F) := by
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  have e0 : (56 * it + 8 * a + 7) % 8 = 7 := by omega
  have e1 : (56 * it + 8 * a + 7) / 8 = 7 * it + a := by omega
  have e2 : (56 * it + 8 * a + 7) / 56 = it := by omega
  have e3 : (56 * it + 8 * a + 7) % 4 = 3 := by omega
  have e4 : ((8 * a + 7 = 55) = False) := eq_false (by omega)
  have e5 : (56 * it + 8 * a + 7) % 56 = 8 * a + 7 := by omega
  have e6 : ((3 : Nat) = 0) = False := eq_false (by decide)
  simp only [step1b, only, hE, e0, e1, e2, e3, e4, e5, e6, List.cons_append, List.nil_append, List.append_nil, List.append_assoc, ↓reduceIte]
  refine Go.alu (pc := 755) (ns := [6, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 756) (ns := [6, 1]) (w := 7) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 757) (ns := [0, 7, 0]) (w := 7) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 758) (ns := [7, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 759) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 760) (ns := [P, 0]) (w := P) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.shfl (pc := 761) (bv := 7) (arg := 4160) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by split <;> omega) rfl ?_
  refine Go.shfl (pc := 762) (bv := 7) (arg := 11840) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by split <;> omega) rfl ?_
  refine Go.alu (pc := 763) (ns := [7, 3]) (w := 56) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 764) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 765) (ns := [(adr t.1 0), 56]) (w := (adr t.1 56)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 766) (ns := [(adr t.1 56), 212992]) (w := (adr t.1 213048)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 767) (ns := [10000000]) (w := 10000000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 768) (o := 213048) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.fence (pc := 769) h rfl rfl (by first | rfl | omega) ?_
  refine Go.fence (pc := 770) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 771) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 772) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 773) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 774) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 775) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 776) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 777) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wbar (pc := 778) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := [(622, 0), (621, 4294967295), (617, (adr t.1 56)), (613, 11840), (611, 4160), (610, P), (607, 7), (11, (k.arg 0)), (15, 1), (377, ((if ln t < 8 then 576 + 512 * ln t else 0))), (380, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (383, t.1), (382, (pre k G)), (386, G), (387, it), (420, (128 * (it % 2))), (421, (adr t.1 (8 * (it % 2) + 213184))), (422, (8 * a + 4))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 779) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 780) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 781) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 782) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 783) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 784) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 785) (ns := [1073758272]) (w := 1073758272) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 786) (ns := [11840, 1073758272]) (w := 4611756662049484352) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 787) (ns := [4160, 1073758272]) (w := 4611756662049476672) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 788) (ns := [1889534000]) (w := 1889534000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 789) (ns := [1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 790) (ns := [260]) (w := 260) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 791) (ns := [256]) (w := 256) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 792) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 793) (i := 0) (u := 3) (a := it % 2) (st := 7) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 794) (ns := [4160, 2]) (w := 4162) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 795) (ns := [11840, 2]) (w := 11842) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 796) (ns := [11842, 1073758272]) (w := 4611756662049484354) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 797) (ns := [4162, 1073758272]) (w := 4611756662049476674) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 798) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 799) (i := 1) (u := 3) (a := it % 2) (st := 7) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 800) (ns := [4160, 4]) (w := 4164) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 801) (ns := [11840, 4]) (w := 11844) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 802) (ns := [11844, 1073758272]) (w := 4611756662049484356) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(646, 4611756662049484356), (644, 4164), (637, 256), (636, 260), (635, 1), (634, 1889534000), (631, 1073758272), (617, (adr t.1 56)), (613, 11840), (611, 4160), (610, P), (607, 7), (11, (k.arg 0)), (15, 1), (377, ((if ln t < 8 then 576 + 512 * ln t else 0))), (380, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (383, t.1), (382, (pre k G)), (386, G), (387, it), (420, (128 * (it % 2))), (421, (adr t.1 (8 * (it % 2) + 213184))), (422, (8 * a + 4))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 803) (ns := [4164, 1073758272]) (w := 4611756662049476676) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 804) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 805) (i := 2) (u := 3) (a := it % 2) (st := 7) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 806) (ns := [4160, 6]) (w := 4166) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 807) (ns := [11840, 6]) (w := 11846) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 808) (ns := [11846, 1073758272]) (w := 4611756662049484358) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 809) (ns := [4166, 1073758272]) (w := 4611756662049476678) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 810) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 811) (i := 3) (u := 3) (a := it % 2) (st := 7) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.wbar (pc := 812) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.alu (pc := 813) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 814) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 815) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 816) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 817) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 818) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 819) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 820) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 821) (ns := [(adr t.1 56), 213120]) (w := (adr t.1 213176)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 822) (ns := [3]) (w := 3) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.commit (pc := 823) (o := 213176) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) ?_
  refine Go.alu (pc := 824) (ns := [(8 * a + 4), 52]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.taken (pc := 825) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.wbar (pc := 836) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := [(610, P), (607, 7), (11, (k.arg 0)), (15, 1), (377, ((if ln t < 8 then 576 + 512 * ln t else 0))), (380, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (383, t.1), (382, (pre k G)), (386, G), (387, it), (420, (128 * (it % 2))), (421, (adr t.1 (8 * (it % 2) + 213184))), (422, (8 * a + 4))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

end
end Lachesis.MoeGemm
