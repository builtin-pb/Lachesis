import Kernels.MoeGemm.Walk

/-! # A step of the warp that multiplies

Written by `scripts/walk1.py`. -/

namespace Lachesis.MoeGemm
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {n : Nat} {F : List Entry}

theorem w1_4e (h : Setup k d) {m : Nat} {G it a P W : Nat} {e : Prop} [Decidable e] (hr : t.1.val % 2 = 0) (hE : e) (he : (if W = ln t then 1 else 0) = 1) (hW : W = Elected k t.1 (wp t)) (ha : a < 7) (hP : P = (7 * it + a) % 2) (hm : m = 6 + 8 * (56 * it + 8 * a + 4) + it)
    (cont : Go k d t n 699 (m + 8) 4 ((14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (422, (pre k G)) :: (424, G) :: (425, it) :: (507, (128 * (it % 2))) :: (508, (adr t.1 (8 * (it % 2) + 213184))) :: (509, (8 * a + 4)) :: (427, 4) :: (426, P) :: cnts k) F) :
    Go k d t (n + 84) 615 m 4 ((14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (422, (pre k G)) :: (424, G) :: (425, it) :: (507, (128 * (it % 2))) :: (508, (adr t.1 (8 * (it % 2) + 213184))) :: (509, (8 * a + 4)) :: (427, 4) :: (426, P) :: cnts k) (step1b e (56 * it + 8 * a + 4) ++ F) := by
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  have e0 : (56 * it + 8 * a + 4) % 8 = 4 := by omega
  have e1 : (56 * it + 8 * a + 4) / 8 = 7 * it + a := by omega
  have e2 : (56 * it + 8 * a + 4) / 56 = it := by omega
  have e3 : (56 * it + 8 * a + 4) % 4 = 0 := by omega
  have e4 : ((8 * a + 4 = 55) = False) := eq_false (by omega)
  have e5 : (56 * it + 8 * a + 4) % 56 = 8 * a + 4 := by omega
  simp only [step1b, only, hE, e0, e1, e2, e3, e4, e5, List.cons_append, List.nil_append, List.append_nil, List.append_assoc, ↓reduceIte]
  refine Go.shfl (pc := 615) (bv := 4) (arg := 2624) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by split <;> omega) rfl ?_
  refine Go.shfl (pc := 616) (bv := 4) (arg := 8768) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by split <;> omega) rfl ?_
  refine Go.alu (pc := 617) (ns := [4, 3]) (w := 32) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 618) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 619) (ns := [(adr t.1 0), 32]) (w := (adr t.1 32)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 620) (ns := [(adr t.1 32), 212992]) (w := (adr t.1 213024)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 621) (ns := [10000000]) (w := 10000000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 622) (o := 213024) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.fence (pc := 623) h rfl rfl (by first | rfl | omega) ?_
  refine Go.fence (pc := 624) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 625) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 626) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 627) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 628) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 629) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 630) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 631) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 632) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 633) (ns := [4, 504, (adr t.1 32)]) (w := (adr t.1 2048)) (h.text t) rfl rfl rfl rfl rfl (sMad (by omega) (by omega)) ?_
  refine Go.alu (pc := 634) (ns := [(adr t.1 2048), 204800]) (w := (adr t.1 206848)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 635) (ns := [(adr t.1 206848), 4]) (w := 12992) (h.text t) rfl rfl rfl rfl rfl (sShr hr (by omega) (by omega)) ?_
  refine Go.alu (pc := 636) (ns := [12992, 16352]) (w := 12992) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 637) (ns := [12992]) (w := 12992) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 638) (ns := [12992, 70403103916032]) (w := 70403103929024) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := ((531, 70403103929024) :: (526, (adr t.1 2048)) :: (516, (adr t.1 32)) :: (512, 8768) :: (510, 2624) :: (14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (422, (pre k G)) :: (424, G) :: (425, it) :: (507, (128 * (it % 2))) :: (508, (adr t.1 (8 * (it % 2) + 213184))) :: (509, (8 * a + 4)) :: (427, 4) :: (426, P) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 639) (ns := [256]) (w := 256) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.cp (pc := 640) (o := 206848) (st := 207872) h rfl rfl (by first | rfl | omega) rfl rfl (by decide +kernel) rfl (by decide) (by decide) (by simp only [sfaAt, sfbAt]) rfl ?_
  refine Go.alu (pc := 641) (ns := [(adr t.1 2048), 208896]) (w := (adr t.1 210944)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 642) (ns := [(adr t.1 210944), 4]) (w := 13248) (h.text t) rfl rfl rfl rfl rfl (sShr hr (by omega) (by omega)) ?_
  refine Go.alu (pc := 643) (ns := [13248, 16352]) (w := 13248) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 644) (ns := [13248]) (w := 13248) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 645) (ns := [13248, 70403103916032]) (w := 70403103929280) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 646) (ns := [260]) (w := 260) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.cp (pc := 647) (o := 210944) (st := 211968) h rfl rfl (by first | rfl | omega) rfl rfl (by decide +kernel) rfl (by decide) (by decide) (by simp only [sfaAt, sfbAt]) rfl ?_
  refine Go.wbar (pc := 648) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.alu (pc := 649) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 650) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 651) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 652) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 653) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 654) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 655) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 656) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 657) (ns := [1073758272]) (w := 1073758272) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 658) (ns := [8768, 1073758272]) (w := 4611756662049481280) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 659) (ns := [2624, 1073758272]) (w := 4611756662049475136) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 660) (ns := [(8 * a + 4), 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.alu (pc := 661) (ns := [1, 0, 1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 662) (ns := [278921216]) (w := 278921216) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := ((550, 278921216) :: (549, 1) :: (547, 4611756662049475136) :: (546, 4611756662049481280) :: (545, 1073758272) :: (516, (adr t.1 32)) :: (512, 8768) :: (510, 2624) :: (14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (422, (pre k G)) :: (424, G) :: (425, it) :: (507, (128 * (it % 2))) :: (508, (adr t.1 (8 * (it % 2) + 213184))) :: (509, (8 * a + 4)) :: (427, 4) :: (426, P) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 663) (ns := [260]) (w := 260) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 664) (ns := [256]) (w := 256) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 665) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.mma (pc := 666) (i := 0) (u := 0) (a := it % 2) (st := 4) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl (decide_eq_true (by omega)) (by omega) ?_
  refine Go.alu (pc := 667) (ns := [2624, 2]) (w := 2626) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 668) (ns := [8768, 2]) (w := 8770) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 669) (ns := [8770, 1073758272]) (w := 4611756662049481282) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 670) (ns := [2626, 1073758272]) (w := 4611756662049475138) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 671) (ns := [1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 672) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 673) (i := 1) (u := 0) (a := it % 2) (st := 4) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 674) (ns := [2624, 4]) (w := 2628) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 675) (ns := [8768, 4]) (w := 8772) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 676) (ns := [8772, 1073758272]) (w := 4611756662049481284) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 677) (ns := [2628, 1073758272]) (w := 4611756662049475140) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 678) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 679) (i := 2) (u := 0) (a := it % 2) (st := 4) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 680) (ns := [2624, 6]) (w := 2630) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 681) (ns := [8768, 6]) (w := 8774) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 682) (ns := [8774, 1073758272]) (w := 4611756662049481286) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 683) (ns := [2630, 1073758272]) (w := 4611756662049475142) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 684) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 685) (i := 3) (u := 0) (a := it % 2) (st := 4) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.wbar (pc := 686) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := ((516, (adr t.1 32)) :: (14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (422, (pre k G)) :: (424, G) :: (425, it) :: (507, (128 * (it % 2))) :: (508, (adr t.1 (8 * (it % 2) + 213184))) :: (509, (8 * a + 4)) :: (427, 4) :: (426, P) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 687) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 688) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 689) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 690) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 691) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 692) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 693) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 694) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 695) (ns := [(adr t.1 32), 213120]) (w := (adr t.1 213152)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 696) (ns := [3]) (w := 3) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.commit (pc := 697) (o := 213152) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) ?_
  refine Go.wbar (pc := 698) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := ((14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (422, (pre k G)) :: (424, G) :: (425, it) :: (507, (128 * (it % 2))) :: (508, (adr t.1 (8 * (it % 2) + 213184))) :: (509, (8 * a + 4)) :: (427, 4) :: (426, P) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

theorem w1_5e (h : Setup k d) {m : Nat} {G it a P W : Nat} {e : Prop} [Decidable e] (hr : t.1.val % 2 = 0) (hE : e) (he : (if W = ln t then 1 else 0) = 1) (hW : W = Elected k t.1 (wp t)) (ha : a < 7) (hP : P = (7 * it + a) % 2) (hm : m = 6 + 8 * (56 * it + 8 * a + 5) + it)
    (cont : Go k d t n 769 (m + 8) 4 ((583, P) :: (580, 5) :: (14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (422, (pre k G)) :: (424, G) :: (425, it) :: (507, (128 * (it % 2))) :: (508, (adr t.1 (8 * (it % 2) + 213184))) :: (509, (8 * a + 4)) :: cnts k) F) :
    Go k d t (n + 70) 699 m 4 ((14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (422, (pre k G)) :: (424, G) :: (425, it) :: (507, (128 * (it % 2))) :: (508, (adr t.1 (8 * (it % 2) + 213184))) :: (509, (8 * a + 4)) :: (427, 4) :: (426, P) :: cnts k) (step1b e (56 * it + 8 * a + 5) ++ F) := by
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  have e0 : (56 * it + 8 * a + 5) % 8 = 5 := by omega
  have e1 : (56 * it + 8 * a + 5) / 8 = 7 * it + a := by omega
  have e2 : (56 * it + 8 * a + 5) / 56 = it := by omega
  have e3 : (56 * it + 8 * a + 5) % 4 = 1 := by omega
  have e4 : ((8 * a + 5 = 55) = False) := eq_false (by omega)
  have e5 : (56 * it + 8 * a + 5) % 56 = 8 * a + 5 := by omega
  have e6 : ((1 : Nat) = 0) = False := eq_false (by decide)
  simp only [step1b, only, hE, e0, e1, e2, e3, e4, e5, e6, List.cons_append, List.nil_append, List.append_nil, List.append_assoc, ↓reduceIte]
  refine Go.alu (pc := 699) (ns := [4, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 700) (ns := [4, 1]) (w := 5) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 701) (ns := [0, 5, 0]) (w := 5) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 702) (ns := [5, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 703) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 704) (ns := [P, 0]) (w := P) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.shfl (pc := 705) (bv := 5) (arg := 3136) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by split <;> omega) rfl ?_
  refine Go.shfl (pc := 706) (bv := 5) (arg := 9792) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by split <;> omega) rfl ?_
  refine Go.alu (pc := 707) (ns := [5, 3]) (w := 40) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 708) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 709) (ns := [(adr t.1 0), 40]) (w := (adr t.1 40)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 710) (ns := [(adr t.1 40), 212992]) (w := (adr t.1 213032)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 711) (ns := [10000000]) (w := 10000000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 712) (o := 213032) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.fence (pc := 713) h rfl rfl (by first | rfl | omega) ?_
  refine Go.fence (pc := 714) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 715) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 716) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 717) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 718) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 719) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 720) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 721) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wbar (pc := 722) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := ((595, 0) :: (594, 4294967295) :: (590, (adr t.1 40)) :: (586, 9792) :: (584, 3136) :: (583, P) :: (580, 5) :: (14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (422, (pre k G)) :: (424, G) :: (425, it) :: (507, (128 * (it % 2))) :: (508, (adr t.1 (8 * (it % 2) + 213184))) :: (509, (8 * a + 4)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 723) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 724) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 725) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 726) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 727) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 728) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 729) (ns := [1073758272]) (w := 1073758272) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 730) (ns := [9792, 1073758272]) (w := 4611756662049482304) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 731) (ns := [3136, 1073758272]) (w := 4611756662049475648) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 732) (ns := [815792144]) (w := 815792144) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 733) (ns := [1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 734) (ns := [260]) (w := 260) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 735) (ns := [256]) (w := 256) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 736) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 737) (i := 0) (u := 1) (a := it % 2) (st := 5) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 738) (ns := [3136, 2]) (w := 3138) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 739) (ns := [9792, 2]) (w := 9794) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 740) (ns := [9794, 1073758272]) (w := 4611756662049482306) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 741) (ns := [3138, 1073758272]) (w := 4611756662049475650) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 742) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 743) (i := 1) (u := 1) (a := it % 2) (st := 5) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 744) (ns := [3136, 4]) (w := 3140) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 745) (ns := [9792, 4]) (w := 9796) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 746) (ns := [9796, 1073758272]) (w := 4611756662049482308) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := ((619, 4611756662049482308) :: (617, 3140) :: (610, 256) :: (609, 260) :: (608, 1) :: (607, 815792144) :: (604, 1073758272) :: (590, (adr t.1 40)) :: (586, 9792) :: (584, 3136) :: (583, P) :: (580, 5) :: (14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (422, (pre k G)) :: (424, G) :: (425, it) :: (507, (128 * (it % 2))) :: (508, (adr t.1 (8 * (it % 2) + 213184))) :: (509, (8 * a + 4)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 747) (ns := [3140, 1073758272]) (w := 4611756662049475652) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 748) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 749) (i := 2) (u := 1) (a := it % 2) (st := 5) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 750) (ns := [3136, 6]) (w := 3142) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 751) (ns := [9792, 6]) (w := 9798) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 752) (ns := [9798, 1073758272]) (w := 4611756662049482310) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 753) (ns := [3142, 1073758272]) (w := 4611756662049475654) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 754) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 755) (i := 3) (u := 1) (a := it % 2) (st := 5) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.wbar (pc := 756) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.alu (pc := 757) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 758) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 759) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 760) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 761) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 762) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 763) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 764) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 765) (ns := [(adr t.1 40), 213120]) (w := (adr t.1 213160)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 766) (ns := [3]) (w := 3) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.commit (pc := 767) (o := 213160) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) ?_
  refine Go.wbar (pc := 768) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := ((583, P) :: (580, 5) :: (14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (422, (pre k G)) :: (424, G) :: (425, it) :: (507, (128 * (it % 2))) :: (508, (adr t.1 (8 * (it % 2) + 213184))) :: (509, (8 * a + 4)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

theorem w1_6e (h : Setup k d) {m : Nat} {G it a P W : Nat} {e : Prop} [Decidable e] (hr : t.1.val % 2 = 0) (hE : e) (he : (if W = ln t then 1 else 0) = 1) (hW : W = Elected k t.1 (wp t)) (ha : a < 7) (hP : P = (7 * it + a) % 2) (hm : m = 6 + 8 * (56 * it + 8 * a + 6) + it)
    (cont : Go k d t n 839 (m + 8) 4 ((640, P) :: (637, 6) :: (14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (422, (pre k G)) :: (424, G) :: (425, it) :: (507, (128 * (it % 2))) :: (508, (adr t.1 (8 * (it % 2) + 213184))) :: (509, (8 * a + 4)) :: cnts k) F) :
    Go k d t (n + 70) 769 m 4 ((14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (422, (pre k G)) :: (424, G) :: (425, it) :: (507, (128 * (it % 2))) :: (508, (adr t.1 (8 * (it % 2) + 213184))) :: (509, (8 * a + 4)) :: (580, 5) :: (583, P) :: cnts k) (step1b e (56 * it + 8 * a + 6) ++ F) := by
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  have e0 : (56 * it + 8 * a + 6) % 8 = 6 := by omega
  have e1 : (56 * it + 8 * a + 6) / 8 = 7 * it + a := by omega
  have e2 : (56 * it + 8 * a + 6) / 56 = it := by omega
  have e3 : (56 * it + 8 * a + 6) % 4 = 2 := by omega
  have e4 : ((8 * a + 6 = 55) = False) := eq_false (by omega)
  have e5 : (56 * it + 8 * a + 6) % 56 = 8 * a + 6 := by omega
  have e6 : ((2 : Nat) = 0) = False := eq_false (by decide)
  simp only [step1b, only, hE, e0, e1, e2, e3, e4, e5, e6, List.cons_append, List.nil_append, List.append_nil, List.append_assoc, ↓reduceIte]
  refine Go.alu (pc := 769) (ns := [5, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 770) (ns := [5, 1]) (w := 6) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 771) (ns := [0, 6, 0]) (w := 6) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 772) (ns := [6, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 773) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 774) (ns := [P, 0]) (w := P) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.shfl (pc := 775) (bv := 6) (arg := 3648) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by split <;> omega) rfl ?_
  refine Go.shfl (pc := 776) (bv := 6) (arg := 10816) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by split <;> omega) rfl ?_
  refine Go.alu (pc := 777) (ns := [6, 3]) (w := 48) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 778) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 779) (ns := [(adr t.1 0), 48]) (w := (adr t.1 48)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 780) (ns := [(adr t.1 48), 212992]) (w := (adr t.1 213040)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 781) (ns := [10000000]) (w := 10000000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 782) (o := 213040) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.fence (pc := 783) h rfl rfl (by first | rfl | omega) ?_
  refine Go.fence (pc := 784) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 785) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 786) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 787) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 788) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 789) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 790) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 791) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wbar (pc := 792) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := ((652, 0) :: (651, 4294967295) :: (647, (adr t.1 48)) :: (643, 10816) :: (641, 3648) :: (640, P) :: (637, 6) :: (14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (422, (pre k G)) :: (424, G) :: (425, it) :: (507, (128 * (it % 2))) :: (508, (adr t.1 (8 * (it % 2) + 213184))) :: (509, (8 * a + 4)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 793) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 794) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 795) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 796) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 797) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 798) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 799) (ns := [1073758272]) (w := 1073758272) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 800) (ns := [10816, 1073758272]) (w := 4611756662049483328) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 801) (ns := [3648, 1073758272]) (w := 4611756662049476160) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 802) (ns := [1352663072]) (w := 1352663072) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 803) (ns := [1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 804) (ns := [260]) (w := 260) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 805) (ns := [256]) (w := 256) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 806) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 807) (i := 0) (u := 2) (a := it % 2) (st := 6) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 808) (ns := [3648, 2]) (w := 3650) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 809) (ns := [10816, 2]) (w := 10818) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 810) (ns := [10818, 1073758272]) (w := 4611756662049483330) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 811) (ns := [3650, 1073758272]) (w := 4611756662049476162) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 812) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 813) (i := 1) (u := 2) (a := it % 2) (st := 6) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 814) (ns := [3648, 4]) (w := 3652) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 815) (ns := [10816, 4]) (w := 10820) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 816) (ns := [10820, 1073758272]) (w := 4611756662049483332) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := ((676, 4611756662049483332) :: (674, 3652) :: (667, 256) :: (666, 260) :: (665, 1) :: (664, 1352663072) :: (661, 1073758272) :: (647, (adr t.1 48)) :: (643, 10816) :: (641, 3648) :: (640, P) :: (637, 6) :: (14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (422, (pre k G)) :: (424, G) :: (425, it) :: (507, (128 * (it % 2))) :: (508, (adr t.1 (8 * (it % 2) + 213184))) :: (509, (8 * a + 4)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 817) (ns := [3652, 1073758272]) (w := 4611756662049476164) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 818) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 819) (i := 2) (u := 2) (a := it % 2) (st := 6) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 820) (ns := [3648, 6]) (w := 3654) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 821) (ns := [10816, 6]) (w := 10822) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 822) (ns := [10822, 1073758272]) (w := 4611756662049483334) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 823) (ns := [3654, 1073758272]) (w := 4611756662049476166) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 824) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 825) (i := 3) (u := 2) (a := it % 2) (st := 6) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.wbar (pc := 826) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.alu (pc := 827) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 828) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 829) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 830) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 831) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 832) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 833) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 834) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 835) (ns := [(adr t.1 48), 213120]) (w := (adr t.1 213168)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 836) (ns := [3]) (w := 3) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.commit (pc := 837) (o := 213168) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) ?_
  refine Go.wbar (pc := 838) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := ((640, P) :: (637, 6) :: (14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (422, (pre k G)) :: (424, G) :: (425, it) :: (507, (128 * (it % 2))) :: (508, (adr t.1 (8 * (it % 2) + 213184))) :: (509, (8 * a + 4)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

theorem w1_7el (h : Setup k d) {m : Nat} {G it a P W : Nat} {e : Prop} [Decidable e] (hr : t.1.val % 2 = 0) (hE : e) (he : (if W = ln t then 1 else 0) = 1) (hW : W = Elected k t.1 (wp t)) (ha : a = 6) (hP : P = (7 * it + a) % 2) (hm : m = 6 + 8 * (56 * it + 8 * a + 7) + it)
    (cont : Go k d t n 921 (m + 9) 4 ((697, P) :: (694, 7) :: (14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (422, (pre k G)) :: (424, G) :: (425, it) :: (507, (128 * (it % 2))) :: (508, (adr t.1 (8 * (it % 2) + 213184))) :: (509, (8 * a + 4)) :: cnts k) F) :
    Go k d t (n + 82) 839 m 4 ((14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (422, (pre k G)) :: (424, G) :: (425, it) :: (507, (128 * (it % 2))) :: (508, (adr t.1 (8 * (it % 2) + 213184))) :: (509, (8 * a + 4)) :: (637, 6) :: (640, P) :: cnts k) (step1b e (56 * it + 8 * a + 7) ++ F) := by
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  have e0 : (56 * it + 8 * a + 7) % 8 = 7 := by omega
  have e1 : (56 * it + 8 * a + 7) / 8 = 7 * it + a := by omega
  have e2 : (56 * it + 8 * a + 7) / 56 = it := by omega
  have e3 : (56 * it + 8 * a + 7) % 4 = 3 := by omega
  have e4 : ((8 * a + 7 = 55) = True) := eq_true (by omega)
  have e5 : (56 * it + 8 * a + 7) % 56 = 8 * a + 7 := by omega
  have e6 : ((3 : Nat) = 0) = False := eq_false (by decide)
  simp only [step1b, only, hE, e0, e1, e2, e3, e4, e5, e6, List.cons_append, List.nil_append, List.append_nil, List.append_assoc, ↓reduceIte]
  refine Go.alu (pc := 839) (ns := [6, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 840) (ns := [6, 1]) (w := 7) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 841) (ns := [0, 7, 0]) (w := 7) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 842) (ns := [7, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 843) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 844) (ns := [P, 0]) (w := P) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.shfl (pc := 845) (bv := 7) (arg := 4160) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by split <;> omega) rfl ?_
  refine Go.shfl (pc := 846) (bv := 7) (arg := 11840) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by split <;> omega) rfl ?_
  refine Go.alu (pc := 847) (ns := [7, 3]) (w := 56) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 848) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 849) (ns := [(adr t.1 0), 56]) (w := (adr t.1 56)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 850) (ns := [(adr t.1 56), 212992]) (w := (adr t.1 213048)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 851) (ns := [10000000]) (w := 10000000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 852) (o := 213048) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.fence (pc := 853) h rfl rfl (by first | rfl | omega) ?_
  refine Go.fence (pc := 854) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 855) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 856) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 857) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 858) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 859) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 860) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 861) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wbar (pc := 862) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := ((709, 0) :: (708, 4294967295) :: (704, (adr t.1 56)) :: (700, 11840) :: (698, 4160) :: (697, P) :: (694, 7) :: (14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (422, (pre k G)) :: (424, G) :: (425, it) :: (507, (128 * (it % 2))) :: (508, (adr t.1 (8 * (it % 2) + 213184))) :: (509, (8 * a + 4)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 863) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 864) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 865) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 866) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 867) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 868) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 869) (ns := [1073758272]) (w := 1073758272) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 870) (ns := [11840, 1073758272]) (w := 4611756662049484352) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 871) (ns := [4160, 1073758272]) (w := 4611756662049476672) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 872) (ns := [1889534000]) (w := 1889534000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 873) (ns := [1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 874) (ns := [260]) (w := 260) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 875) (ns := [256]) (w := 256) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 876) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 877) (i := 0) (u := 3) (a := it % 2) (st := 7) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 878) (ns := [4160, 2]) (w := 4162) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 879) (ns := [11840, 2]) (w := 11842) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 880) (ns := [11842, 1073758272]) (w := 4611756662049484354) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 881) (ns := [4162, 1073758272]) (w := 4611756662049476674) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 882) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 883) (i := 1) (u := 3) (a := it % 2) (st := 7) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 884) (ns := [4160, 4]) (w := 4164) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 885) (ns := [11840, 4]) (w := 11844) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 886) (ns := [11844, 1073758272]) (w := 4611756662049484356) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := ((733, 4611756662049484356) :: (731, 4164) :: (724, 256) :: (723, 260) :: (722, 1) :: (721, 1889534000) :: (718, 1073758272) :: (704, (adr t.1 56)) :: (700, 11840) :: (698, 4160) :: (697, P) :: (694, 7) :: (14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (422, (pre k G)) :: (424, G) :: (425, it) :: (507, (128 * (it % 2))) :: (508, (adr t.1 (8 * (it % 2) + 213184))) :: (509, (8 * a + 4)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 887) (ns := [4164, 1073758272]) (w := 4611756662049476676) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 888) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 889) (i := 2) (u := 3) (a := it % 2) (st := 7) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 890) (ns := [4160, 6]) (w := 4166) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 891) (ns := [11840, 6]) (w := 11846) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 892) (ns := [11846, 1073758272]) (w := 4611756662049484358) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 893) (ns := [4166, 1073758272]) (w := 4611756662049476678) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 894) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 895) (i := 3) (u := 3) (a := it % 2) (st := 7) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.wbar (pc := 896) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.alu (pc := 897) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 898) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 899) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 900) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 901) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 902) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 903) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 904) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 905) (ns := [(adr t.1 56), 213120]) (w := (adr t.1 213176)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 906) (ns := [3]) (w := 3) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.commit (pc := 907) (o := 213176) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) ?_
  refine Go.alu (pc := 908) (ns := [(8 * a + 4), 52]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_zero (by omega))) ?_
  refine Go.past (pc := 909) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 910) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := ((750, 4294967295) :: (697, P) :: (694, 7) :: (14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (422, (pre k G)) :: (424, G) :: (425, it) :: (507, (128 * (it % 2))) :: (508, (adr t.1 (8 * (it % 2) + 213184))) :: (509, (8 * a + 4)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 911) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 912) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 913) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 914) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 915) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 916) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 917) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 918) (ns := [3]) (w := 3) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.commit (pc := 919) (o := (8 * (it % 2) + 213184)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) ?_
  refine Go.wbar (pc := 920) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := ((697, P) :: (694, 7) :: (14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (422, (pre k G)) :: (424, G) :: (425, it) :: (507, (128 * (it % 2))) :: (508, (adr t.1 (8 * (it % 2) + 213184))) :: (509, (8 * a + 4)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

theorem w1_7e (h : Setup k d) {m : Nat} {G it a P W : Nat} {e : Prop} [Decidable e] (hr : t.1.val % 2 = 0) (hE : e) (he : (if W = ln t then 1 else 0) = 1) (hW : W = Elected k t.1 (wp t)) (ha : a < 6) (hP : P = (7 * it + a) % 2) (hm : m = 6 + 8 * (56 * it + 8 * a + 7) + it)
    (cont : Go k d t n 921 (m + 8) 4 ((697, P) :: (694, 7) :: (14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (422, (pre k G)) :: (424, G) :: (425, it) :: (507, (128 * (it % 2))) :: (508, (adr t.1 (8 * (it % 2) + 213184))) :: (509, (8 * a + 4)) :: cnts k) F) :
    Go k d t (n + 72) 839 m 4 ((14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (422, (pre k G)) :: (424, G) :: (425, it) :: (507, (128 * (it % 2))) :: (508, (adr t.1 (8 * (it % 2) + 213184))) :: (509, (8 * a + 4)) :: (637, 6) :: (640, P) :: cnts k) (step1b e (56 * it + 8 * a + 7) ++ F) := by
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  have e0 : (56 * it + 8 * a + 7) % 8 = 7 := by omega
  have e1 : (56 * it + 8 * a + 7) / 8 = 7 * it + a := by omega
  have e2 : (56 * it + 8 * a + 7) / 56 = it := by omega
  have e3 : (56 * it + 8 * a + 7) % 4 = 3 := by omega
  have e4 : ((8 * a + 7 = 55) = False) := eq_false (by omega)
  have e5 : (56 * it + 8 * a + 7) % 56 = 8 * a + 7 := by omega
  have e6 : ((3 : Nat) = 0) = False := eq_false (by decide)
  simp only [step1b, only, hE, e0, e1, e2, e3, e4, e5, e6, List.cons_append, List.nil_append, List.append_nil, List.append_assoc, ↓reduceIte]
  refine Go.alu (pc := 839) (ns := [6, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 840) (ns := [6, 1]) (w := 7) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 841) (ns := [0, 7, 0]) (w := 7) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 842) (ns := [7, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 843) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 844) (ns := [P, 0]) (w := P) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.shfl (pc := 845) (bv := 7) (arg := 4160) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by split <;> omega) rfl ?_
  refine Go.shfl (pc := 846) (bv := 7) (arg := 11840) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by split <;> omega) rfl ?_
  refine Go.alu (pc := 847) (ns := [7, 3]) (w := 56) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 848) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 849) (ns := [(adr t.1 0), 56]) (w := (adr t.1 56)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 850) (ns := [(adr t.1 56), 212992]) (w := (adr t.1 213048)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 851) (ns := [10000000]) (w := 10000000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 852) (o := 213048) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.fence (pc := 853) h rfl rfl (by first | rfl | omega) ?_
  refine Go.fence (pc := 854) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 855) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 856) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 857) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 858) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 859) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 860) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 861) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wbar (pc := 862) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := ((709, 0) :: (708, 4294967295) :: (704, (adr t.1 56)) :: (700, 11840) :: (698, 4160) :: (697, P) :: (694, 7) :: (14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (422, (pre k G)) :: (424, G) :: (425, it) :: (507, (128 * (it % 2))) :: (508, (adr t.1 (8 * (it % 2) + 213184))) :: (509, (8 * a + 4)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 863) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 864) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 865) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 866) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 867) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 868) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 869) (ns := [1073758272]) (w := 1073758272) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 870) (ns := [11840, 1073758272]) (w := 4611756662049484352) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 871) (ns := [4160, 1073758272]) (w := 4611756662049476672) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 872) (ns := [1889534000]) (w := 1889534000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 873) (ns := [1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 874) (ns := [260]) (w := 260) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 875) (ns := [256]) (w := 256) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 876) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 877) (i := 0) (u := 3) (a := it % 2) (st := 7) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 878) (ns := [4160, 2]) (w := 4162) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 879) (ns := [11840, 2]) (w := 11842) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 880) (ns := [11842, 1073758272]) (w := 4611756662049484354) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 881) (ns := [4162, 1073758272]) (w := 4611756662049476674) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 882) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 883) (i := 1) (u := 3) (a := it % 2) (st := 7) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 884) (ns := [4160, 4]) (w := 4164) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 885) (ns := [11840, 4]) (w := 11844) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 886) (ns := [11844, 1073758272]) (w := 4611756662049484356) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := ((733, 4611756662049484356) :: (731, 4164) :: (724, 256) :: (723, 260) :: (722, 1) :: (721, 1889534000) :: (718, 1073758272) :: (704, (adr t.1 56)) :: (700, 11840) :: (698, 4160) :: (697, P) :: (694, 7) :: (14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (422, (pre k G)) :: (424, G) :: (425, it) :: (507, (128 * (it % 2))) :: (508, (adr t.1 (8 * (it % 2) + 213184))) :: (509, (8 * a + 4)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 887) (ns := [4164, 1073758272]) (w := 4611756662049476676) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 888) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 889) (i := 2) (u := 3) (a := it % 2) (st := 7) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 890) (ns := [4160, 6]) (w := 4166) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 891) (ns := [11840, 6]) (w := 11846) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 892) (ns := [11846, 1073758272]) (w := 4611756662049484358) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 893) (ns := [4166, 1073758272]) (w := 4611756662049476678) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 894) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 895) (i := 3) (u := 3) (a := it % 2) (st := 7) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.wbar (pc := 896) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.alu (pc := 897) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 898) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 899) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 900) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 901) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 902) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 903) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 904) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 905) (ns := [(adr t.1 56), 213120]) (w := (adr t.1 213176)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 906) (ns := [3]) (w := 3) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.commit (pc := 907) (o := 213176) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) ?_
  refine Go.alu (pc := 908) (ns := [(8 * a + 4), 52]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.taken (pc := 909) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.wbar (pc := 920) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := ((697, P) :: (694, 7) :: (14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (422, (pre k G)) :: (424, G) :: (425, it) :: (507, (128 * (it % 2))) :: (508, (adr t.1 (8 * (it % 2) + 213184))) :: (509, (8 * a + 4)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

end
end Lachesis.MoeGemm
