import Kernels.MoeGemm.Walk

/-! # A step of the warp that multiplies

Written by `scripts/walk1.py`. -/

namespace Lachesis.MoeGemm
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {n : Nat} {F : List Entry}

theorem w1_0ef (h : Setup k d) {m : Nat} {G it a P W : Nat} {e : Prop} [Decidable e] (hr : t.1.val % 2 = 0) (hE : e) (he : (if W = ln t then 1 else 0) = 1) (hW : W = Elected k t.1 (wp t)) (ha : a = 0) (hP : P = (7 * it + a) % 2) (hm : m = 6 + 8 * (56 * it + 8 * a + 0) + it)
    (cont : Go k d t n 699 (m + 8) 4 ((14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (422, (pre k G)) :: (424, G) :: (425, it) :: (507, (128 * (it % 2))) :: (508, (adr t.1 (8 * (it % 2) + 213184))) :: (509, 0) :: (427, 0) :: (426, P) :: cnts k) F) :
    Go k d t (n + 84) 615 m 4 ((14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (422, (pre k G)) :: (424, G) :: (425, it) :: (507, (128 * (it % 2))) :: (508, (adr t.1 (8 * (it % 2) + 213184))) :: (509, 0) :: (427, 0) :: (426, P) :: cnts k) (step1b e (56 * it + 8 * a + 0) ++ F) := by
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  have e0 : (56 * it + 8 * a + 0) % 8 = 0 := by omega
  have e1 : (56 * it + 8 * a + 0) / 8 = 7 * it + a := by omega
  have e2 : (56 * it + 8 * a + 0) / 56 = it := by omega
  have e3 : (56 * it + 8 * a + 0) % 4 = 0 := by omega
  have e4 : ((8 * a + 0 = 55) = False) := eq_false (by omega)
  have e5 : (56 * it + 8 * a + 0) % 56 = 8 * a + 0 := by omega
  simp only [step1b, only, hE, e0, e1, e2, e3, e4, e5, List.cons_append, List.nil_append, List.append_nil, List.append_assoc, ↓reduceIte]
  refine Go.shfl (pc := 615) (bv := 0) (arg := 576) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by split <;> omega) rfl ?_
  refine Go.shfl (pc := 616) (bv := 0) (arg := 4672) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by split <;> omega) rfl ?_
  refine Go.alu (pc := 617) (ns := [0, 3]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 618) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 619) (ns := [(adr t.1 0), 0]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 620) (ns := [(adr t.1 0), 212992]) (w := (adr t.1 212992)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 621) (ns := [10000000]) (w := 10000000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 622) (o := 212992) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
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
  refine Go.alu (pc := 633) (ns := [0, 504, (adr t.1 0)]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl (sMad (by omega) (by omega)) ?_
  refine Go.alu (pc := 634) (ns := [(adr t.1 0), 204800]) (w := (adr t.1 204800)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 635) (ns := [(adr t.1 204800), 4]) (w := 12864) (h.text t) rfl rfl rfl rfl rfl (sShr hr (by omega) (by omega)) ?_
  refine Go.alu (pc := 636) (ns := [12864, 16352]) (w := 12864) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 637) (ns := [12864]) (w := 12864) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 638) (ns := [12864, 70403103916032]) (w := 70403103928896) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := ((531, 70403103928896) :: (526, (adr t.1 0)) :: (516, (adr t.1 0)) :: (512, 4672) :: (510, 576) :: (14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (422, (pre k G)) :: (424, G) :: (425, it) :: (507, (128 * (it % 2))) :: (508, (adr t.1 (8 * (it % 2) + 213184))) :: (509, 0) :: (427, 0) :: (426, P) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 639) (ns := [256]) (w := 256) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.cp (pc := 640) (o := 204800) (st := 205824) h rfl rfl (by first | rfl | omega) rfl rfl (by decide +kernel) rfl (by decide) (by decide) (by simp only [sfaAt, sfbAt]) rfl ?_
  refine Go.alu (pc := 641) (ns := [(adr t.1 0), 208896]) (w := (adr t.1 208896)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 642) (ns := [(adr t.1 208896), 4]) (w := 13120) (h.text t) rfl rfl rfl rfl rfl (sShr hr (by omega) (by omega)) ?_
  refine Go.alu (pc := 643) (ns := [13120, 16352]) (w := 13120) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 644) (ns := [13120]) (w := 13120) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 645) (ns := [13120, 70403103916032]) (w := 70403103929152) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 646) (ns := [260]) (w := 260) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.cp (pc := 647) (o := 208896) (st := 209920) h rfl rfl (by first | rfl | omega) rfl rfl (by decide +kernel) rfl (by decide) (by decide) (by simp only [sfaAt, sfbAt]) rfl ?_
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
  refine Go.alu (pc := 658) (ns := [4672, 1073758272]) (w := 4611756662049477184) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 659) (ns := [576, 1073758272]) (w := 4611756662049473088) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 660) (ns := [0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 661) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 662) (ns := [278921216]) (w := 278921216) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := ((550, 278921216) :: (549, 0) :: (547, 4611756662049473088) :: (546, 4611756662049477184) :: (545, 1073758272) :: (516, (adr t.1 0)) :: (512, 4672) :: (510, 576) :: (14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (422, (pre k G)) :: (424, G) :: (425, it) :: (507, (128 * (it % 2))) :: (508, (adr t.1 (8 * (it % 2) + 213184))) :: (509, 0) :: (427, 0) :: (426, P) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 663) (ns := [260]) (w := 260) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 664) (ns := [256]) (w := 256) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 665) (ns := [0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 666) (i := 0) (u := 0) (a := it % 2) (st := 0) (e := 0) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl (decide_eq_false (by omega)) (by omega) ?_
  refine Go.alu (pc := 667) (ns := [576, 2]) (w := 578) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 668) (ns := [4672, 2]) (w := 4674) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 669) (ns := [4674, 1073758272]) (w := 4611756662049477186) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 670) (ns := [578, 1073758272]) (w := 4611756662049473090) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 671) (ns := [1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 672) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 673) (i := 1) (u := 0) (a := it % 2) (st := 0) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 674) (ns := [576, 4]) (w := 580) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 675) (ns := [4672, 4]) (w := 4676) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 676) (ns := [4676, 1073758272]) (w := 4611756662049477188) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 677) (ns := [580, 1073758272]) (w := 4611756662049473092) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 678) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 679) (i := 2) (u := 0) (a := it % 2) (st := 0) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 680) (ns := [576, 6]) (w := 582) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 681) (ns := [4672, 6]) (w := 4678) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 682) (ns := [4678, 1073758272]) (w := 4611756662049477190) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 683) (ns := [582, 1073758272]) (w := 4611756662049473094) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 684) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 685) (i := 3) (u := 0) (a := it % 2) (st := 0) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.wbar (pc := 686) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := ((516, (adr t.1 0)) :: (14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (422, (pre k G)) :: (424, G) :: (425, it) :: (507, (128 * (it % 2))) :: (508, (adr t.1 (8 * (it % 2) + 213184))) :: (509, 0) :: (427, 0) :: (426, P) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 687) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 688) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 689) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 690) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 691) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 692) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 693) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 694) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 695) (ns := [(adr t.1 0), 213120]) (w := (adr t.1 213120)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 696) (ns := [3]) (w := 3) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.commit (pc := 697) (o := 213120) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) ?_
  refine Go.wbar (pc := 698) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := ((14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (422, (pre k G)) :: (424, G) :: (425, it) :: (507, (128 * (it % 2))) :: (508, (adr t.1 (8 * (it % 2) + 213184))) :: (509, 0) :: (427, 0) :: (426, P) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

theorem w1_0e (h : Setup k d) {m : Nat} {G it a P W : Nat} {e : Prop} [Decidable e] (hr : t.1.val % 2 = 0) (hE : e) (he : (if W = ln t then 1 else 0) = 1) (hW : W = Elected k t.1 (wp t)) (ha : 0 < a ∧ a < 7) (hP : P = (7 * it + a) % 2) (hm : m = 6 + 8 * (56 * it + 8 * a + 0) + it)
    (cont : Go k d t n 699 (m + 8) 4 ((14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (422, (pre k G)) :: (424, G) :: (425, it) :: (507, (128 * (it % 2))) :: (508, (adr t.1 (8 * (it % 2) + 213184))) :: (509, (8 * a)) :: (427, 0) :: (426, P) :: cnts k) F) :
    Go k d t (n + 84) 615 m 4 ((14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (422, (pre k G)) :: (424, G) :: (425, it) :: (507, (128 * (it % 2))) :: (508, (adr t.1 (8 * (it % 2) + 213184))) :: (509, (8 * a)) :: (427, 0) :: (426, P) :: cnts k) (step1b e (56 * it + 8 * a + 0) ++ F) := by
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  have e0 : (56 * it + 8 * a + 0) % 8 = 0 := by omega
  have e1 : (56 * it + 8 * a + 0) / 8 = 7 * it + a := by omega
  have e2 : (56 * it + 8 * a + 0) / 56 = it := by omega
  have e3 : (56 * it + 8 * a + 0) % 4 = 0 := by omega
  have e4 : ((8 * a + 0 = 55) = False) := eq_false (by omega)
  have e5 : (56 * it + 8 * a + 0) % 56 = 8 * a + 0 := by omega
  simp only [step1b, only, hE, e0, e1, e2, e3, e4, e5, List.cons_append, List.nil_append, List.append_nil, List.append_assoc, ↓reduceIte]
  refine Go.shfl (pc := 615) (bv := 0) (arg := 576) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by split <;> omega) rfl ?_
  refine Go.shfl (pc := 616) (bv := 0) (arg := 4672) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by split <;> omega) rfl ?_
  refine Go.alu (pc := 617) (ns := [0, 3]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 618) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 619) (ns := [(adr t.1 0), 0]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 620) (ns := [(adr t.1 0), 212992]) (w := (adr t.1 212992)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 621) (ns := [10000000]) (w := 10000000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 622) (o := 212992) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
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
  refine Go.alu (pc := 633) (ns := [0, 504, (adr t.1 0)]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl (sMad (by omega) (by omega)) ?_
  refine Go.alu (pc := 634) (ns := [(adr t.1 0), 204800]) (w := (adr t.1 204800)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 635) (ns := [(adr t.1 204800), 4]) (w := 12864) (h.text t) rfl rfl rfl rfl rfl (sShr hr (by omega) (by omega)) ?_
  refine Go.alu (pc := 636) (ns := [12864, 16352]) (w := 12864) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 637) (ns := [12864]) (w := 12864) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 638) (ns := [12864, 70403103916032]) (w := 70403103928896) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := ((531, 70403103928896) :: (526, (adr t.1 0)) :: (516, (adr t.1 0)) :: (512, 4672) :: (510, 576) :: (14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (422, (pre k G)) :: (424, G) :: (425, it) :: (507, (128 * (it % 2))) :: (508, (adr t.1 (8 * (it % 2) + 213184))) :: (509, (8 * a)) :: (427, 0) :: (426, P) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 639) (ns := [256]) (w := 256) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.cp (pc := 640) (o := 204800) (st := 205824) h rfl rfl (by first | rfl | omega) rfl rfl (by decide +kernel) rfl (by decide) (by decide) (by simp only [sfaAt, sfbAt]) rfl ?_
  refine Go.alu (pc := 641) (ns := [(adr t.1 0), 208896]) (w := (adr t.1 208896)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 642) (ns := [(adr t.1 208896), 4]) (w := 13120) (h.text t) rfl rfl rfl rfl rfl (sShr hr (by omega) (by omega)) ?_
  refine Go.alu (pc := 643) (ns := [13120, 16352]) (w := 13120) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 644) (ns := [13120]) (w := 13120) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 645) (ns := [13120, 70403103916032]) (w := 70403103929152) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 646) (ns := [260]) (w := 260) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.cp (pc := 647) (o := 208896) (st := 209920) h rfl rfl (by first | rfl | omega) rfl rfl (by decide +kernel) rfl (by decide) (by decide) (by simp only [sfaAt, sfbAt]) rfl ?_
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
  refine Go.alu (pc := 658) (ns := [4672, 1073758272]) (w := 4611756662049477184) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 659) (ns := [576, 1073758272]) (w := 4611756662049473088) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 660) (ns := [(8 * a), 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.alu (pc := 661) (ns := [1, 0, 1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 662) (ns := [278921216]) (w := 278921216) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := ((550, 278921216) :: (549, 1) :: (547, 4611756662049473088) :: (546, 4611756662049477184) :: (545, 1073758272) :: (516, (adr t.1 0)) :: (512, 4672) :: (510, 576) :: (14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (422, (pre k G)) :: (424, G) :: (425, it) :: (507, (128 * (it % 2))) :: (508, (adr t.1 (8 * (it % 2) + 213184))) :: (509, (8 * a)) :: (427, 0) :: (426, P) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 663) (ns := [260]) (w := 260) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 664) (ns := [256]) (w := 256) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 665) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.mma (pc := 666) (i := 0) (u := 0) (a := it % 2) (st := 0) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl (decide_eq_true (by omega)) (by omega) ?_
  refine Go.alu (pc := 667) (ns := [576, 2]) (w := 578) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 668) (ns := [4672, 2]) (w := 4674) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 669) (ns := [4674, 1073758272]) (w := 4611756662049477186) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 670) (ns := [578, 1073758272]) (w := 4611756662049473090) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 671) (ns := [1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 672) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 673) (i := 1) (u := 0) (a := it % 2) (st := 0) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 674) (ns := [576, 4]) (w := 580) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 675) (ns := [4672, 4]) (w := 4676) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 676) (ns := [4676, 1073758272]) (w := 4611756662049477188) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 677) (ns := [580, 1073758272]) (w := 4611756662049473092) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 678) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 679) (i := 2) (u := 0) (a := it % 2) (st := 0) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 680) (ns := [576, 6]) (w := 582) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 681) (ns := [4672, 6]) (w := 4678) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 682) (ns := [4678, 1073758272]) (w := 4611756662049477190) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 683) (ns := [582, 1073758272]) (w := 4611756662049473094) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 684) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 685) (i := 3) (u := 0) (a := it % 2) (st := 0) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.wbar (pc := 686) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := ((516, (adr t.1 0)) :: (14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (422, (pre k G)) :: (424, G) :: (425, it) :: (507, (128 * (it % 2))) :: (508, (adr t.1 (8 * (it % 2) + 213184))) :: (509, (8 * a)) :: (427, 0) :: (426, P) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 687) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 688) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 689) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 690) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 691) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 692) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 693) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 694) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 695) (ns := [(adr t.1 0), 213120]) (w := (adr t.1 213120)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 696) (ns := [3]) (w := 3) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.commit (pc := 697) (o := 213120) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) ?_
  refine Go.wbar (pc := 698) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := ((14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (422, (pre k G)) :: (424, G) :: (425, it) :: (507, (128 * (it % 2))) :: (508, (adr t.1 (8 * (it % 2) + 213184))) :: (509, (8 * a)) :: (427, 0) :: (426, P) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

theorem w1_1e (h : Setup k d) {m : Nat} {G it a P W : Nat} {e : Prop} [Decidable e] (hr : t.1.val % 2 = 0) (hE : e) (he : (if W = ln t then 1 else 0) = 1) (hW : W = Elected k t.1 (wp t)) (ha : a < 7) (hP : P = (7 * it + a) % 2) (hm : m = 6 + 8 * (56 * it + 8 * a + 1) + it)
    (cont : Go k d t n 769 (m + 8) 4 ((583, P) :: (580, 1) :: (14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (422, (pre k G)) :: (424, G) :: (425, it) :: (507, (128 * (it % 2))) :: (508, (adr t.1 (8 * (it % 2) + 213184))) :: (509, (8 * a)) :: cnts k) F) :
    Go k d t (n + 70) 699 m 4 ((14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (422, (pre k G)) :: (424, G) :: (425, it) :: (507, (128 * (it % 2))) :: (508, (adr t.1 (8 * (it % 2) + 213184))) :: (509, (8 * a)) :: (427, 0) :: (426, P) :: cnts k) (step1b e (56 * it + 8 * a + 1) ++ F) := by
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  have e0 : (56 * it + 8 * a + 1) % 8 = 1 := by omega
  have e1 : (56 * it + 8 * a + 1) / 8 = 7 * it + a := by omega
  have e2 : (56 * it + 8 * a + 1) / 56 = it := by omega
  have e3 : (56 * it + 8 * a + 1) % 4 = 1 := by omega
  have e4 : ((8 * a + 1 = 55) = False) := eq_false (by omega)
  have e5 : (56 * it + 8 * a + 1) % 56 = 8 * a + 1 := by omega
  have e6 : ((1 : Nat) = 0) = False := eq_false (by decide)
  simp only [step1b, only, hE, e0, e1, e2, e3, e4, e5, e6, List.cons_append, List.nil_append, List.append_nil, List.append_assoc, ↓reduceIte]
  refine Go.alu (pc := 699) (ns := [0, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 700) (ns := [0, 1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 701) (ns := [0, 1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 702) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 703) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 704) (ns := [P, 0]) (w := P) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.shfl (pc := 705) (bv := 1) (arg := 1088) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by split <;> omega) rfl ?_
  refine Go.shfl (pc := 706) (bv := 1) (arg := 5696) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by split <;> omega) rfl ?_
  refine Go.alu (pc := 707) (ns := [1, 3]) (w := 8) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 708) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 709) (ns := [(adr t.1 0), 8]) (w := (adr t.1 8)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 710) (ns := [(adr t.1 8), 212992]) (w := (adr t.1 213000)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 711) (ns := [10000000]) (w := 10000000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 712) (o := 213000) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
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
  refine Go.sel (b' := ((595, 0) :: (594, 4294967295) :: (590, (adr t.1 8)) :: (586, 5696) :: (584, 1088) :: (583, P) :: (580, 1) :: (14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (422, (pre k G)) :: (424, G) :: (425, it) :: (507, (128 * (it % 2))) :: (508, (adr t.1 (8 * (it % 2) + 213184))) :: (509, (8 * a)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 723) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 724) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 725) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 726) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 727) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 728) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 729) (ns := [1073758272]) (w := 1073758272) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 730) (ns := [5696, 1073758272]) (w := 4611756662049478208) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 731) (ns := [1088, 1073758272]) (w := 4611756662049473600) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 732) (ns := [815792144]) (w := 815792144) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 733) (ns := [1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 734) (ns := [260]) (w := 260) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 735) (ns := [256]) (w := 256) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 736) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 737) (i := 0) (u := 1) (a := it % 2) (st := 1) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 738) (ns := [1088, 2]) (w := 1090) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 739) (ns := [5696, 2]) (w := 5698) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 740) (ns := [5698, 1073758272]) (w := 4611756662049478210) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 741) (ns := [1090, 1073758272]) (w := 4611756662049473602) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 742) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 743) (i := 1) (u := 1) (a := it % 2) (st := 1) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 744) (ns := [1088, 4]) (w := 1092) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 745) (ns := [5696, 4]) (w := 5700) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 746) (ns := [5700, 1073758272]) (w := 4611756662049478212) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := ((619, 4611756662049478212) :: (617, 1092) :: (610, 256) :: (609, 260) :: (608, 1) :: (607, 815792144) :: (604, 1073758272) :: (590, (adr t.1 8)) :: (586, 5696) :: (584, 1088) :: (583, P) :: (580, 1) :: (14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (422, (pre k G)) :: (424, G) :: (425, it) :: (507, (128 * (it % 2))) :: (508, (adr t.1 (8 * (it % 2) + 213184))) :: (509, (8 * a)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 747) (ns := [1092, 1073758272]) (w := 4611756662049473604) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 748) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 749) (i := 2) (u := 1) (a := it % 2) (st := 1) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 750) (ns := [1088, 6]) (w := 1094) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 751) (ns := [5696, 6]) (w := 5702) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 752) (ns := [5702, 1073758272]) (w := 4611756662049478214) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 753) (ns := [1094, 1073758272]) (w := 4611756662049473606) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 754) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 755) (i := 3) (u := 1) (a := it % 2) (st := 1) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.wbar (pc := 756) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.alu (pc := 757) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 758) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 759) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 760) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 761) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 762) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 763) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 764) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 765) (ns := [(adr t.1 8), 213120]) (w := (adr t.1 213128)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 766) (ns := [3]) (w := 3) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.commit (pc := 767) (o := 213128) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) ?_
  refine Go.wbar (pc := 768) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := ((583, P) :: (580, 1) :: (14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (422, (pre k G)) :: (424, G) :: (425, it) :: (507, (128 * (it % 2))) :: (508, (adr t.1 (8 * (it % 2) + 213184))) :: (509, (8 * a)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

theorem w1_2e (h : Setup k d) {m : Nat} {G it a P W : Nat} {e : Prop} [Decidable e] (hr : t.1.val % 2 = 0) (hE : e) (he : (if W = ln t then 1 else 0) = 1) (hW : W = Elected k t.1 (wp t)) (ha : a < 7) (hP : P = (7 * it + a) % 2) (hm : m = 6 + 8 * (56 * it + 8 * a + 2) + it)
    (cont : Go k d t n 839 (m + 8) 4 ((640, P) :: (637, 2) :: (14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (422, (pre k G)) :: (424, G) :: (425, it) :: (507, (128 * (it % 2))) :: (508, (adr t.1 (8 * (it % 2) + 213184))) :: (509, (8 * a)) :: cnts k) F) :
    Go k d t (n + 70) 769 m 4 ((14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (422, (pre k G)) :: (424, G) :: (425, it) :: (507, (128 * (it % 2))) :: (508, (adr t.1 (8 * (it % 2) + 213184))) :: (509, (8 * a)) :: (580, 1) :: (583, P) :: cnts k) (step1b e (56 * it + 8 * a + 2) ++ F) := by
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  have e0 : (56 * it + 8 * a + 2) % 8 = 2 := by omega
  have e1 : (56 * it + 8 * a + 2) / 8 = 7 * it + a := by omega
  have e2 : (56 * it + 8 * a + 2) / 56 = it := by omega
  have e3 : (56 * it + 8 * a + 2) % 4 = 2 := by omega
  have e4 : ((8 * a + 2 = 55) = False) := eq_false (by omega)
  have e5 : (56 * it + 8 * a + 2) % 56 = 8 * a + 2 := by omega
  have e6 : ((2 : Nat) = 0) = False := eq_false (by decide)
  simp only [step1b, only, hE, e0, e1, e2, e3, e4, e5, e6, List.cons_append, List.nil_append, List.append_nil, List.append_assoc, ↓reduceIte]
  refine Go.alu (pc := 769) (ns := [1, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 770) (ns := [1, 1]) (w := 2) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 771) (ns := [0, 2, 0]) (w := 2) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 772) (ns := [2, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 773) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 774) (ns := [P, 0]) (w := P) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.shfl (pc := 775) (bv := 2) (arg := 1600) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by split <;> omega) rfl ?_
  refine Go.shfl (pc := 776) (bv := 2) (arg := 6720) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by split <;> omega) rfl ?_
  refine Go.alu (pc := 777) (ns := [2, 3]) (w := 16) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 778) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 779) (ns := [(adr t.1 0), 16]) (w := (adr t.1 16)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 780) (ns := [(adr t.1 16), 212992]) (w := (adr t.1 213008)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 781) (ns := [10000000]) (w := 10000000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 782) (o := 213008) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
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
  refine Go.sel (b' := ((652, 0) :: (651, 4294967295) :: (647, (adr t.1 16)) :: (643, 6720) :: (641, 1600) :: (640, P) :: (637, 2) :: (14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (422, (pre k G)) :: (424, G) :: (425, it) :: (507, (128 * (it % 2))) :: (508, (adr t.1 (8 * (it % 2) + 213184))) :: (509, (8 * a)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 793) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 794) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 795) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 796) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 797) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 798) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 799) (ns := [1073758272]) (w := 1073758272) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 800) (ns := [6720, 1073758272]) (w := 4611756662049479232) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 801) (ns := [1600, 1073758272]) (w := 4611756662049474112) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 802) (ns := [1352663072]) (w := 1352663072) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 803) (ns := [1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 804) (ns := [260]) (w := 260) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 805) (ns := [256]) (w := 256) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 806) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 807) (i := 0) (u := 2) (a := it % 2) (st := 2) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 808) (ns := [1600, 2]) (w := 1602) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 809) (ns := [6720, 2]) (w := 6722) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 810) (ns := [6722, 1073758272]) (w := 4611756662049479234) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 811) (ns := [1602, 1073758272]) (w := 4611756662049474114) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 812) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 813) (i := 1) (u := 2) (a := it % 2) (st := 2) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 814) (ns := [1600, 4]) (w := 1604) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 815) (ns := [6720, 4]) (w := 6724) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 816) (ns := [6724, 1073758272]) (w := 4611756662049479236) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := ((676, 4611756662049479236) :: (674, 1604) :: (667, 256) :: (666, 260) :: (665, 1) :: (664, 1352663072) :: (661, 1073758272) :: (647, (adr t.1 16)) :: (643, 6720) :: (641, 1600) :: (640, P) :: (637, 2) :: (14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (422, (pre k G)) :: (424, G) :: (425, it) :: (507, (128 * (it % 2))) :: (508, (adr t.1 (8 * (it % 2) + 213184))) :: (509, (8 * a)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 817) (ns := [1604, 1073758272]) (w := 4611756662049474116) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 818) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 819) (i := 2) (u := 2) (a := it % 2) (st := 2) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 820) (ns := [1600, 6]) (w := 1606) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 821) (ns := [6720, 6]) (w := 6726) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 822) (ns := [6726, 1073758272]) (w := 4611756662049479238) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 823) (ns := [1606, 1073758272]) (w := 4611756662049474118) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 824) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 825) (i := 3) (u := 2) (a := it % 2) (st := 2) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.wbar (pc := 826) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.alu (pc := 827) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 828) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 829) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 830) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 831) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 832) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 833) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 834) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 835) (ns := [(adr t.1 16), 213120]) (w := (adr t.1 213136)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 836) (ns := [3]) (w := 3) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.commit (pc := 837) (o := 213136) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) ?_
  refine Go.wbar (pc := 838) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := ((640, P) :: (637, 2) :: (14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (422, (pre k G)) :: (424, G) :: (425, it) :: (507, (128 * (it % 2))) :: (508, (adr t.1 (8 * (it % 2) + 213184))) :: (509, (8 * a)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

theorem w1_3e (h : Setup k d) {m : Nat} {G it a P W : Nat} {e : Prop} [Decidable e] (hr : t.1.val % 2 = 0) (hE : e) (he : (if W = ln t then 1 else 0) = 1) (hW : W = Elected k t.1 (wp t)) (ha : a < 7) (hP : P = (7 * it + a) % 2) (hm : m = 6 + 8 * (56 * it + 8 * a + 3) + it)
    (cont : Go k d t n 921 (m + 8) 4 ((697, P) :: (694, 3) :: (14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (422, (pre k G)) :: (424, G) :: (425, it) :: (507, (128 * (it % 2))) :: (508, (adr t.1 (8 * (it % 2) + 213184))) :: (509, (8 * a)) :: cnts k) F) :
    Go k d t (n + 72) 839 m 4 ((14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (422, (pre k G)) :: (424, G) :: (425, it) :: (507, (128 * (it % 2))) :: (508, (adr t.1 (8 * (it % 2) + 213184))) :: (509, (8 * a)) :: (637, 2) :: (640, P) :: cnts k) (step1b e (56 * it + 8 * a + 3) ++ F) := by
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  have e0 : (56 * it + 8 * a + 3) % 8 = 3 := by omega
  have e1 : (56 * it + 8 * a + 3) / 8 = 7 * it + a := by omega
  have e2 : (56 * it + 8 * a + 3) / 56 = it := by omega
  have e3 : (56 * it + 8 * a + 3) % 4 = 3 := by omega
  have e4 : ((8 * a + 3 = 55) = False) := eq_false (by omega)
  have e5 : (56 * it + 8 * a + 3) % 56 = 8 * a + 3 := by omega
  have e6 : ((3 : Nat) = 0) = False := eq_false (by decide)
  simp only [step1b, only, hE, e0, e1, e2, e3, e4, e5, e6, List.cons_append, List.nil_append, List.append_nil, List.append_assoc, ↓reduceIte]
  refine Go.alu (pc := 839) (ns := [2, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 840) (ns := [2, 1]) (w := 3) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 841) (ns := [0, 3, 0]) (w := 3) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 842) (ns := [3, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 843) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 844) (ns := [P, 0]) (w := P) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.shfl (pc := 845) (bv := 3) (arg := 2112) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by split <;> omega) rfl ?_
  refine Go.shfl (pc := 846) (bv := 3) (arg := 7744) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by split <;> omega) rfl ?_
  refine Go.alu (pc := 847) (ns := [3, 3]) (w := 24) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 848) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 849) (ns := [(adr t.1 0), 24]) (w := (adr t.1 24)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 850) (ns := [(adr t.1 24), 212992]) (w := (adr t.1 213016)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 851) (ns := [10000000]) (w := 10000000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 852) (o := 213016) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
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
  refine Go.sel (b' := ((709, 0) :: (708, 4294967295) :: (704, (adr t.1 24)) :: (700, 7744) :: (698, 2112) :: (697, P) :: (694, 3) :: (14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (422, (pre k G)) :: (424, G) :: (425, it) :: (507, (128 * (it % 2))) :: (508, (adr t.1 (8 * (it % 2) + 213184))) :: (509, (8 * a)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 863) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 864) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 865) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 866) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 867) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 868) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 869) (ns := [1073758272]) (w := 1073758272) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 870) (ns := [7744, 1073758272]) (w := 4611756662049480256) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 871) (ns := [2112, 1073758272]) (w := 4611756662049474624) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 872) (ns := [1889534000]) (w := 1889534000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 873) (ns := [1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 874) (ns := [260]) (w := 260) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 875) (ns := [256]) (w := 256) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 876) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 877) (i := 0) (u := 3) (a := it % 2) (st := 3) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 878) (ns := [2112, 2]) (w := 2114) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 879) (ns := [7744, 2]) (w := 7746) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 880) (ns := [7746, 1073758272]) (w := 4611756662049480258) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 881) (ns := [2114, 1073758272]) (w := 4611756662049474626) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 882) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 883) (i := 1) (u := 3) (a := it % 2) (st := 3) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 884) (ns := [2112, 4]) (w := 2116) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 885) (ns := [7744, 4]) (w := 7748) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 886) (ns := [7748, 1073758272]) (w := 4611756662049480260) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := ((733, 4611756662049480260) :: (731, 2116) :: (724, 256) :: (723, 260) :: (722, 1) :: (721, 1889534000) :: (718, 1073758272) :: (704, (adr t.1 24)) :: (700, 7744) :: (698, 2112) :: (697, P) :: (694, 3) :: (14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (422, (pre k G)) :: (424, G) :: (425, it) :: (507, (128 * (it % 2))) :: (508, (adr t.1 (8 * (it % 2) + 213184))) :: (509, (8 * a)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 887) (ns := [2116, 1073758272]) (w := 4611756662049474628) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 888) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 889) (i := 2) (u := 3) (a := it % 2) (st := 3) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 890) (ns := [2112, 6]) (w := 2118) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 891) (ns := [7744, 6]) (w := 7750) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 892) (ns := [7750, 1073758272]) (w := 4611756662049480262) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 893) (ns := [2118, 1073758272]) (w := 4611756662049474630) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 894) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 895) (i := 3) (u := 3) (a := it % 2) (st := 3) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.wbar (pc := 896) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.alu (pc := 897) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 898) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 899) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 900) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 901) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 902) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 903) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 904) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 905) (ns := [(adr t.1 24), 213120]) (w := (adr t.1 213144)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 906) (ns := [3]) (w := 3) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.commit (pc := 907) (o := 213144) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) ?_
  refine Go.alu (pc := 908) (ns := [(8 * a), 52]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.taken (pc := 909) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.wbar (pc := 920) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := ((697, P) :: (694, 3) :: (14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (422, (pre k G)) :: (424, G) :: (425, it) :: (507, (128 * (it % 2))) :: (508, (adr t.1 (8 * (it % 2) + 213184))) :: (509, (8 * a)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

end
end Lachesis.MoeGemm
