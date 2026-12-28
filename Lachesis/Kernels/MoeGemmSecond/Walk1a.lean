import Kernels.MoeGemmSecond.Walk

/-! # A step of the warp that multiplies

Written by `scripts/walk1.py`. -/

namespace Lachesis.MoeGemmSecond
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {n : Nat} {F : List Entry}

theorem w1_0ef (h : Setup k d) {m : Nat} {G it a P W : Nat} {e : Prop} [Decidable e] (hr : t.1.val % 2 = 0) (hE : e) (he : (if W = ln t then 1 else 0) = 1) (hW : W = Elected k t.1 (wp t)) (ha : a = 0) (hP : P = (2 * it + a) % 2) (hm : m = 6 + 8 * (16 * it + 8 * a + 0) + it)
    (cont : Go k d t n 697 (m + 8) 4 ((14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (420, (pre k G)) :: (422, G) :: (423, it) :: (505, (128 * (it % 2))) :: (506, (adr t.1 (8 * (it % 2) + 213184))) :: (507, 0) :: (425, 0) :: (424, P) :: cnts k) F) :
    Go k d t (n + 84) 613 m 4 ((14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (420, (pre k G)) :: (422, G) :: (423, it) :: (505, (128 * (it % 2))) :: (506, (adr t.1 (8 * (it % 2) + 213184))) :: (507, 0) :: (425, 0) :: (424, P) :: cnts k) (step1b e (16 * it + 8 * a + 0) ++ F) := by
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  have e0 : (16 * it + 8 * a + 0) % 8 = 0 := by omega
  have e1 : (16 * it + 8 * a + 0) / 8 = 2 * it + a := by omega
  have e2 : (16 * it + 8 * a + 0) / 16 = it := by omega
  have e3 : (16 * it + 8 * a + 0) % 4 = 0 := by omega
  have e4 : ((8 * a + 0 = 15) = False) := eq_false (by omega)
  have e5 : (16 * it + 8 * a + 0) % 16 = 8 * a + 0 := by omega
  simp only [step1b, only, hE, e0, e1, e2, e3, e4, e5, List.cons_append, List.nil_append, List.append_nil, List.append_assoc, ↓reduceIte]
  refine Go.shfl (pc := 613) (bv := 0) (arg := 576) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by split <;> omega) rfl ?_
  refine Go.shfl (pc := 614) (bv := 0) (arg := 4672) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by split <;> omega) rfl ?_
  refine Go.alu (pc := 615) (ns := [0, 3]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 616) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 617) (ns := [(adr t.1 0), 0]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 618) (ns := [(adr t.1 0), 212992]) (w := (adr t.1 212992)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 619) (ns := [10000000]) (w := 10000000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 620) (o := 212992) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.fence (pc := 621) h rfl rfl (by first | rfl | omega) ?_
  refine Go.fence (pc := 622) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 623) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 624) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 625) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 626) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 627) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 628) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 629) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 630) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 631) (ns := [0, 504, (adr t.1 0)]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl (sMad (by omega) (by omega)) ?_
  refine Go.alu (pc := 632) (ns := [(adr t.1 0), 204800]) (w := (adr t.1 204800)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 633) (ns := [(adr t.1 204800), 4]) (w := 12864) (h.text t) rfl rfl rfl rfl rfl (sShr hr (by omega) (by omega)) ?_
  refine Go.alu (pc := 634) (ns := [12864, 16352]) (w := 12864) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 635) (ns := [12864]) (w := 12864) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 636) (ns := [12864, 70403103916032]) (w := 70403103928896) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := ((529, 70403103928896) :: (524, (adr t.1 0)) :: (514, (adr t.1 0)) :: (510, 4672) :: (508, 576) :: (14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (420, (pre k G)) :: (422, G) :: (423, it) :: (505, (128 * (it % 2))) :: (506, (adr t.1 (8 * (it % 2) + 213184))) :: (507, 0) :: (425, 0) :: (424, P) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 637) (ns := [256]) (w := 256) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.cp (pc := 638) (o := 204800) (st := 205824) h rfl rfl (by first | rfl | omega) rfl rfl (by decide +kernel) rfl (by decide) (by decide) (by simp only [sfaAt, sfbAt]) rfl ?_
  refine Go.alu (pc := 639) (ns := [(adr t.1 0), 208896]) (w := (adr t.1 208896)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 640) (ns := [(adr t.1 208896), 4]) (w := 13120) (h.text t) rfl rfl rfl rfl rfl (sShr hr (by omega) (by omega)) ?_
  refine Go.alu (pc := 641) (ns := [13120, 16352]) (w := 13120) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 642) (ns := [13120]) (w := 13120) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 643) (ns := [13120, 70403103916032]) (w := 70403103929152) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 644) (ns := [260]) (w := 260) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.cp (pc := 645) (o := 208896) (st := 209920) h rfl rfl (by first | rfl | omega) rfl rfl (by decide +kernel) rfl (by decide) (by decide) (by simp only [sfaAt, sfbAt]) rfl ?_
  refine Go.wbar (pc := 646) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.alu (pc := 647) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 648) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 649) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 650) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 651) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 652) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 653) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 654) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 655) (ns := [1073758272]) (w := 1073758272) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 656) (ns := [4672, 1073758272]) (w := 4611756662049477184) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 657) (ns := [576, 1073758272]) (w := 4611756662049473088) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 658) (ns := [0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 659) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 660) (ns := [278921216]) (w := 278921216) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := ((548, 278921216) :: (547, 0) :: (545, 4611756662049473088) :: (544, 4611756662049477184) :: (543, 1073758272) :: (514, (adr t.1 0)) :: (510, 4672) :: (508, 576) :: (14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (420, (pre k G)) :: (422, G) :: (423, it) :: (505, (128 * (it % 2))) :: (506, (adr t.1 (8 * (it % 2) + 213184))) :: (507, 0) :: (425, 0) :: (424, P) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 661) (ns := [260]) (w := 260) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 662) (ns := [256]) (w := 256) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 663) (ns := [0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 664) (i := 0) (u := 0) (a := it % 2) (st := 0) (e := 0) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl (decide_eq_false (by omega)) (by omega) ?_
  refine Go.alu (pc := 665) (ns := [576, 2]) (w := 578) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 666) (ns := [4672, 2]) (w := 4674) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 667) (ns := [4674, 1073758272]) (w := 4611756662049477186) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 668) (ns := [578, 1073758272]) (w := 4611756662049473090) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 669) (ns := [1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 670) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 671) (i := 1) (u := 0) (a := it % 2) (st := 0) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 672) (ns := [576, 4]) (w := 580) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 673) (ns := [4672, 4]) (w := 4676) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 674) (ns := [4676, 1073758272]) (w := 4611756662049477188) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 675) (ns := [580, 1073758272]) (w := 4611756662049473092) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 676) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 677) (i := 2) (u := 0) (a := it % 2) (st := 0) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 678) (ns := [576, 6]) (w := 582) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 679) (ns := [4672, 6]) (w := 4678) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 680) (ns := [4678, 1073758272]) (w := 4611756662049477190) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 681) (ns := [582, 1073758272]) (w := 4611756662049473094) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 682) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 683) (i := 3) (u := 0) (a := it % 2) (st := 0) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.wbar (pc := 684) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := ((514, (adr t.1 0)) :: (14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (420, (pre k G)) :: (422, G) :: (423, it) :: (505, (128 * (it % 2))) :: (506, (adr t.1 (8 * (it % 2) + 213184))) :: (507, 0) :: (425, 0) :: (424, P) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 685) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 686) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 687) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 688) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 689) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 690) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 691) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 692) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 693) (ns := [(adr t.1 0), 213120]) (w := (adr t.1 213120)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 694) (ns := [3]) (w := 3) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.commit (pc := 695) (o := 213120) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) ?_
  refine Go.wbar (pc := 696) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := ((14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (420, (pre k G)) :: (422, G) :: (423, it) :: (505, (128 * (it % 2))) :: (506, (adr t.1 (8 * (it % 2) + 213184))) :: (507, 0) :: (425, 0) :: (424, P) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

theorem w1_0e (h : Setup k d) {m : Nat} {G it a P W : Nat} {e : Prop} [Decidable e] (hr : t.1.val % 2 = 0) (hE : e) (he : (if W = ln t then 1 else 0) = 1) (hW : W = Elected k t.1 (wp t)) (ha : 0 < a ∧ a < 2) (hP : P = (2 * it + a) % 2) (hm : m = 6 + 8 * (16 * it + 8 * a + 0) + it)
    (cont : Go k d t n 697 (m + 8) 4 ((14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (420, (pre k G)) :: (422, G) :: (423, it) :: (505, (128 * (it % 2))) :: (506, (adr t.1 (8 * (it % 2) + 213184))) :: (507, (8 * a)) :: (425, 0) :: (424, P) :: cnts k) F) :
    Go k d t (n + 84) 613 m 4 ((14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (420, (pre k G)) :: (422, G) :: (423, it) :: (505, (128 * (it % 2))) :: (506, (adr t.1 (8 * (it % 2) + 213184))) :: (507, (8 * a)) :: (425, 0) :: (424, P) :: cnts k) (step1b e (16 * it + 8 * a + 0) ++ F) := by
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  have e0 : (16 * it + 8 * a + 0) % 8 = 0 := by omega
  have e1 : (16 * it + 8 * a + 0) / 8 = 2 * it + a := by omega
  have e2 : (16 * it + 8 * a + 0) / 16 = it := by omega
  have e3 : (16 * it + 8 * a + 0) % 4 = 0 := by omega
  have e4 : ((8 * a + 0 = 15) = False) := eq_false (by omega)
  have e5 : (16 * it + 8 * a + 0) % 16 = 8 * a + 0 := by omega
  simp only [step1b, only, hE, e0, e1, e2, e3, e4, e5, List.cons_append, List.nil_append, List.append_nil, List.append_assoc, ↓reduceIte]
  refine Go.shfl (pc := 613) (bv := 0) (arg := 576) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by split <;> omega) rfl ?_
  refine Go.shfl (pc := 614) (bv := 0) (arg := 4672) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by split <;> omega) rfl ?_
  refine Go.alu (pc := 615) (ns := [0, 3]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 616) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 617) (ns := [(adr t.1 0), 0]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 618) (ns := [(adr t.1 0), 212992]) (w := (adr t.1 212992)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 619) (ns := [10000000]) (w := 10000000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 620) (o := 212992) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.fence (pc := 621) h rfl rfl (by first | rfl | omega) ?_
  refine Go.fence (pc := 622) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 623) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 624) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 625) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 626) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 627) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 628) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 629) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 630) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 631) (ns := [0, 504, (adr t.1 0)]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl (sMad (by omega) (by omega)) ?_
  refine Go.alu (pc := 632) (ns := [(adr t.1 0), 204800]) (w := (adr t.1 204800)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 633) (ns := [(adr t.1 204800), 4]) (w := 12864) (h.text t) rfl rfl rfl rfl rfl (sShr hr (by omega) (by omega)) ?_
  refine Go.alu (pc := 634) (ns := [12864, 16352]) (w := 12864) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 635) (ns := [12864]) (w := 12864) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 636) (ns := [12864, 70403103916032]) (w := 70403103928896) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := ((529, 70403103928896) :: (524, (adr t.1 0)) :: (514, (adr t.1 0)) :: (510, 4672) :: (508, 576) :: (14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (420, (pre k G)) :: (422, G) :: (423, it) :: (505, (128 * (it % 2))) :: (506, (adr t.1 (8 * (it % 2) + 213184))) :: (507, (8 * a)) :: (425, 0) :: (424, P) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 637) (ns := [256]) (w := 256) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.cp (pc := 638) (o := 204800) (st := 205824) h rfl rfl (by first | rfl | omega) rfl rfl (by decide +kernel) rfl (by decide) (by decide) (by simp only [sfaAt, sfbAt]) rfl ?_
  refine Go.alu (pc := 639) (ns := [(adr t.1 0), 208896]) (w := (adr t.1 208896)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 640) (ns := [(adr t.1 208896), 4]) (w := 13120) (h.text t) rfl rfl rfl rfl rfl (sShr hr (by omega) (by omega)) ?_
  refine Go.alu (pc := 641) (ns := [13120, 16352]) (w := 13120) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 642) (ns := [13120]) (w := 13120) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 643) (ns := [13120, 70403103916032]) (w := 70403103929152) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 644) (ns := [260]) (w := 260) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.cp (pc := 645) (o := 208896) (st := 209920) h rfl rfl (by first | rfl | omega) rfl rfl (by decide +kernel) rfl (by decide) (by decide) (by simp only [sfaAt, sfbAt]) rfl ?_
  refine Go.wbar (pc := 646) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.alu (pc := 647) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 648) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 649) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 650) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 651) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 652) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 653) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 654) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 655) (ns := [1073758272]) (w := 1073758272) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 656) (ns := [4672, 1073758272]) (w := 4611756662049477184) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 657) (ns := [576, 1073758272]) (w := 4611756662049473088) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 658) (ns := [(8 * a), 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.alu (pc := 659) (ns := [1, 0, 1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 660) (ns := [278921216]) (w := 278921216) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := ((548, 278921216) :: (547, 1) :: (545, 4611756662049473088) :: (544, 4611756662049477184) :: (543, 1073758272) :: (514, (adr t.1 0)) :: (510, 4672) :: (508, 576) :: (14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (420, (pre k G)) :: (422, G) :: (423, it) :: (505, (128 * (it % 2))) :: (506, (adr t.1 (8 * (it % 2) + 213184))) :: (507, (8 * a)) :: (425, 0) :: (424, P) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 661) (ns := [260]) (w := 260) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 662) (ns := [256]) (w := 256) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 663) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.mma (pc := 664) (i := 0) (u := 0) (a := it % 2) (st := 0) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl (decide_eq_true (by omega)) (by omega) ?_
  refine Go.alu (pc := 665) (ns := [576, 2]) (w := 578) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 666) (ns := [4672, 2]) (w := 4674) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 667) (ns := [4674, 1073758272]) (w := 4611756662049477186) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 668) (ns := [578, 1073758272]) (w := 4611756662049473090) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 669) (ns := [1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 670) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 671) (i := 1) (u := 0) (a := it % 2) (st := 0) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 672) (ns := [576, 4]) (w := 580) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 673) (ns := [4672, 4]) (w := 4676) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 674) (ns := [4676, 1073758272]) (w := 4611756662049477188) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 675) (ns := [580, 1073758272]) (w := 4611756662049473092) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 676) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 677) (i := 2) (u := 0) (a := it % 2) (st := 0) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 678) (ns := [576, 6]) (w := 582) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 679) (ns := [4672, 6]) (w := 4678) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 680) (ns := [4678, 1073758272]) (w := 4611756662049477190) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 681) (ns := [582, 1073758272]) (w := 4611756662049473094) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 682) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 683) (i := 3) (u := 0) (a := it % 2) (st := 0) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.wbar (pc := 684) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := ((514, (adr t.1 0)) :: (14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (420, (pre k G)) :: (422, G) :: (423, it) :: (505, (128 * (it % 2))) :: (506, (adr t.1 (8 * (it % 2) + 213184))) :: (507, (8 * a)) :: (425, 0) :: (424, P) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 685) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 686) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 687) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 688) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 689) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 690) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 691) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 692) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 693) (ns := [(adr t.1 0), 213120]) (w := (adr t.1 213120)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 694) (ns := [3]) (w := 3) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.commit (pc := 695) (o := 213120) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) ?_
  refine Go.wbar (pc := 696) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := ((14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (420, (pre k G)) :: (422, G) :: (423, it) :: (505, (128 * (it % 2))) :: (506, (adr t.1 (8 * (it % 2) + 213184))) :: (507, (8 * a)) :: (425, 0) :: (424, P) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

theorem w1_1e (h : Setup k d) {m : Nat} {G it a P W : Nat} {e : Prop} [Decidable e] (hr : t.1.val % 2 = 0) (hE : e) (he : (if W = ln t then 1 else 0) = 1) (hW : W = Elected k t.1 (wp t)) (ha : a < 2) (hP : P = (2 * it + a) % 2) (hm : m = 6 + 8 * (16 * it + 8 * a + 1) + it)
    (cont : Go k d t n 767 (m + 8) 4 ((581, P) :: (578, 1) :: (14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (420, (pre k G)) :: (422, G) :: (423, it) :: (505, (128 * (it % 2))) :: (506, (adr t.1 (8 * (it % 2) + 213184))) :: (507, (8 * a)) :: cnts k) F) :
    Go k d t (n + 70) 697 m 4 ((14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (420, (pre k G)) :: (422, G) :: (423, it) :: (505, (128 * (it % 2))) :: (506, (adr t.1 (8 * (it % 2) + 213184))) :: (507, (8 * a)) :: (425, 0) :: (424, P) :: cnts k) (step1b e (16 * it + 8 * a + 1) ++ F) := by
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  have e0 : (16 * it + 8 * a + 1) % 8 = 1 := by omega
  have e1 : (16 * it + 8 * a + 1) / 8 = 2 * it + a := by omega
  have e2 : (16 * it + 8 * a + 1) / 16 = it := by omega
  have e3 : (16 * it + 8 * a + 1) % 4 = 1 := by omega
  have e4 : ((8 * a + 1 = 15) = False) := eq_false (by omega)
  have e5 : (16 * it + 8 * a + 1) % 16 = 8 * a + 1 := by omega
  have e6 : ((1 : Nat) = 0) = False := eq_false (by decide)
  simp only [step1b, only, hE, e0, e1, e2, e3, e4, e5, e6, List.cons_append, List.nil_append, List.append_nil, List.append_assoc, ↓reduceIte]
  refine Go.alu (pc := 697) (ns := [0, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 698) (ns := [0, 1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 699) (ns := [0, 1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 700) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 701) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 702) (ns := [P, 0]) (w := P) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.shfl (pc := 703) (bv := 1) (arg := 1088) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by split <;> omega) rfl ?_
  refine Go.shfl (pc := 704) (bv := 1) (arg := 5696) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by split <;> omega) rfl ?_
  refine Go.alu (pc := 705) (ns := [1, 3]) (w := 8) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 706) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 707) (ns := [(adr t.1 0), 8]) (w := (adr t.1 8)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 708) (ns := [(adr t.1 8), 212992]) (w := (adr t.1 213000)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 709) (ns := [10000000]) (w := 10000000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 710) (o := 213000) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.fence (pc := 711) h rfl rfl (by first | rfl | omega) ?_
  refine Go.fence (pc := 712) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 713) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 714) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 715) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 716) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 717) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 718) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 719) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wbar (pc := 720) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := ((593, 0) :: (592, 4294967295) :: (588, (adr t.1 8)) :: (584, 5696) :: (582, 1088) :: (581, P) :: (578, 1) :: (14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (420, (pre k G)) :: (422, G) :: (423, it) :: (505, (128 * (it % 2))) :: (506, (adr t.1 (8 * (it % 2) + 213184))) :: (507, (8 * a)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 721) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 722) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 723) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 724) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 725) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 726) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 727) (ns := [1073758272]) (w := 1073758272) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 728) (ns := [5696, 1073758272]) (w := 4611756662049478208) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 729) (ns := [1088, 1073758272]) (w := 4611756662049473600) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 730) (ns := [815792144]) (w := 815792144) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 731) (ns := [1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 732) (ns := [260]) (w := 260) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 733) (ns := [256]) (w := 256) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 734) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 735) (i := 0) (u := 1) (a := it % 2) (st := 1) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 736) (ns := [1088, 2]) (w := 1090) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 737) (ns := [5696, 2]) (w := 5698) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 738) (ns := [5698, 1073758272]) (w := 4611756662049478210) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 739) (ns := [1090, 1073758272]) (w := 4611756662049473602) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 740) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 741) (i := 1) (u := 1) (a := it % 2) (st := 1) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 742) (ns := [1088, 4]) (w := 1092) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 743) (ns := [5696, 4]) (w := 5700) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 744) (ns := [5700, 1073758272]) (w := 4611756662049478212) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := ((617, 4611756662049478212) :: (615, 1092) :: (608, 256) :: (607, 260) :: (606, 1) :: (605, 815792144) :: (602, 1073758272) :: (588, (adr t.1 8)) :: (584, 5696) :: (582, 1088) :: (581, P) :: (578, 1) :: (14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (420, (pre k G)) :: (422, G) :: (423, it) :: (505, (128 * (it % 2))) :: (506, (adr t.1 (8 * (it % 2) + 213184))) :: (507, (8 * a)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 745) (ns := [1092, 1073758272]) (w := 4611756662049473604) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 746) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 747) (i := 2) (u := 1) (a := it % 2) (st := 1) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 748) (ns := [1088, 6]) (w := 1094) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 749) (ns := [5696, 6]) (w := 5702) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 750) (ns := [5702, 1073758272]) (w := 4611756662049478214) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 751) (ns := [1094, 1073758272]) (w := 4611756662049473606) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 752) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 753) (i := 3) (u := 1) (a := it % 2) (st := 1) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.wbar (pc := 754) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.alu (pc := 755) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 756) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 757) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 758) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 759) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 760) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 761) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 762) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 763) (ns := [(adr t.1 8), 213120]) (w := (adr t.1 213128)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 764) (ns := [3]) (w := 3) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.commit (pc := 765) (o := 213128) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) ?_
  refine Go.wbar (pc := 766) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := ((581, P) :: (578, 1) :: (14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (420, (pre k G)) :: (422, G) :: (423, it) :: (505, (128 * (it % 2))) :: (506, (adr t.1 (8 * (it % 2) + 213184))) :: (507, (8 * a)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

theorem w1_2e (h : Setup k d) {m : Nat} {G it a P W : Nat} {e : Prop} [Decidable e] (hr : t.1.val % 2 = 0) (hE : e) (he : (if W = ln t then 1 else 0) = 1) (hW : W = Elected k t.1 (wp t)) (ha : a < 2) (hP : P = (2 * it + a) % 2) (hm : m = 6 + 8 * (16 * it + 8 * a + 2) + it)
    (cont : Go k d t n 837 (m + 8) 4 ((638, P) :: (635, 2) :: (14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (420, (pre k G)) :: (422, G) :: (423, it) :: (505, (128 * (it % 2))) :: (506, (adr t.1 (8 * (it % 2) + 213184))) :: (507, (8 * a)) :: cnts k) F) :
    Go k d t (n + 70) 767 m 4 ((14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (420, (pre k G)) :: (422, G) :: (423, it) :: (505, (128 * (it % 2))) :: (506, (adr t.1 (8 * (it % 2) + 213184))) :: (507, (8 * a)) :: (578, 1) :: (581, P) :: cnts k) (step1b e (16 * it + 8 * a + 2) ++ F) := by
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  have e0 : (16 * it + 8 * a + 2) % 8 = 2 := by omega
  have e1 : (16 * it + 8 * a + 2) / 8 = 2 * it + a := by omega
  have e2 : (16 * it + 8 * a + 2) / 16 = it := by omega
  have e3 : (16 * it + 8 * a + 2) % 4 = 2 := by omega
  have e4 : ((8 * a + 2 = 15) = False) := eq_false (by omega)
  have e5 : (16 * it + 8 * a + 2) % 16 = 8 * a + 2 := by omega
  have e6 : ((2 : Nat) = 0) = False := eq_false (by decide)
  simp only [step1b, only, hE, e0, e1, e2, e3, e4, e5, e6, List.cons_append, List.nil_append, List.append_nil, List.append_assoc, ↓reduceIte]
  refine Go.alu (pc := 767) (ns := [1, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 768) (ns := [1, 1]) (w := 2) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 769) (ns := [0, 2, 0]) (w := 2) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 770) (ns := [2, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 771) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 772) (ns := [P, 0]) (w := P) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.shfl (pc := 773) (bv := 2) (arg := 1600) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by split <;> omega) rfl ?_
  refine Go.shfl (pc := 774) (bv := 2) (arg := 6720) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by split <;> omega) rfl ?_
  refine Go.alu (pc := 775) (ns := [2, 3]) (w := 16) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 776) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 777) (ns := [(adr t.1 0), 16]) (w := (adr t.1 16)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 778) (ns := [(adr t.1 16), 212992]) (w := (adr t.1 213008)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 779) (ns := [10000000]) (w := 10000000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 780) (o := 213008) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.fence (pc := 781) h rfl rfl (by first | rfl | omega) ?_
  refine Go.fence (pc := 782) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 783) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 784) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 785) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 786) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 787) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 788) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 789) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wbar (pc := 790) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := ((650, 0) :: (649, 4294967295) :: (645, (adr t.1 16)) :: (641, 6720) :: (639, 1600) :: (638, P) :: (635, 2) :: (14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (420, (pre k G)) :: (422, G) :: (423, it) :: (505, (128 * (it % 2))) :: (506, (adr t.1 (8 * (it % 2) + 213184))) :: (507, (8 * a)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 791) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 792) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 793) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 794) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 795) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 796) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 797) (ns := [1073758272]) (w := 1073758272) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 798) (ns := [6720, 1073758272]) (w := 4611756662049479232) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 799) (ns := [1600, 1073758272]) (w := 4611756662049474112) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 800) (ns := [1352663072]) (w := 1352663072) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 801) (ns := [1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 802) (ns := [260]) (w := 260) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 803) (ns := [256]) (w := 256) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 804) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 805) (i := 0) (u := 2) (a := it % 2) (st := 2) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 806) (ns := [1600, 2]) (w := 1602) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 807) (ns := [6720, 2]) (w := 6722) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 808) (ns := [6722, 1073758272]) (w := 4611756662049479234) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 809) (ns := [1602, 1073758272]) (w := 4611756662049474114) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 810) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 811) (i := 1) (u := 2) (a := it % 2) (st := 2) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 812) (ns := [1600, 4]) (w := 1604) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 813) (ns := [6720, 4]) (w := 6724) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 814) (ns := [6724, 1073758272]) (w := 4611756662049479236) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := ((674, 4611756662049479236) :: (672, 1604) :: (665, 256) :: (664, 260) :: (663, 1) :: (662, 1352663072) :: (659, 1073758272) :: (645, (adr t.1 16)) :: (641, 6720) :: (639, 1600) :: (638, P) :: (635, 2) :: (14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (420, (pre k G)) :: (422, G) :: (423, it) :: (505, (128 * (it % 2))) :: (506, (adr t.1 (8 * (it % 2) + 213184))) :: (507, (8 * a)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 815) (ns := [1604, 1073758272]) (w := 4611756662049474116) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 816) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 817) (i := 2) (u := 2) (a := it % 2) (st := 2) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 818) (ns := [1600, 6]) (w := 1606) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 819) (ns := [6720, 6]) (w := 6726) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 820) (ns := [6726, 1073758272]) (w := 4611756662049479238) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 821) (ns := [1606, 1073758272]) (w := 4611756662049474118) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 822) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 823) (i := 3) (u := 2) (a := it % 2) (st := 2) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.wbar (pc := 824) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.alu (pc := 825) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 826) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 827) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 828) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 829) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 830) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 831) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 832) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 833) (ns := [(adr t.1 16), 213120]) (w := (adr t.1 213136)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 834) (ns := [3]) (w := 3) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.commit (pc := 835) (o := 213136) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) ?_
  refine Go.wbar (pc := 836) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := ((638, P) :: (635, 2) :: (14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (420, (pre k G)) :: (422, G) :: (423, it) :: (505, (128 * (it % 2))) :: (506, (adr t.1 (8 * (it % 2) + 213184))) :: (507, (8 * a)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

theorem w1_3e (h : Setup k d) {m : Nat} {G it a P W : Nat} {e : Prop} [Decidable e] (hr : t.1.val % 2 = 0) (hE : e) (he : (if W = ln t then 1 else 0) = 1) (hW : W = Elected k t.1 (wp t)) (ha : a < 2) (hP : P = (2 * it + a) % 2) (hm : m = 6 + 8 * (16 * it + 8 * a + 3) + it)
    (cont : Go k d t n 919 (m + 8) 4 ((695, P) :: (692, 3) :: (14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (420, (pre k G)) :: (422, G) :: (423, it) :: (505, (128 * (it % 2))) :: (506, (adr t.1 (8 * (it % 2) + 213184))) :: (507, (8 * a)) :: cnts k) F) :
    Go k d t (n + 72) 837 m 4 ((14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (420, (pre k G)) :: (422, G) :: (423, it) :: (505, (128 * (it % 2))) :: (506, (adr t.1 (8 * (it % 2) + 213184))) :: (507, (8 * a)) :: (635, 2) :: (638, P) :: cnts k) (step1b e (16 * it + 8 * a + 3) ++ F) := by
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  have e0 : (16 * it + 8 * a + 3) % 8 = 3 := by omega
  have e1 : (16 * it + 8 * a + 3) / 8 = 2 * it + a := by omega
  have e2 : (16 * it + 8 * a + 3) / 16 = it := by omega
  have e3 : (16 * it + 8 * a + 3) % 4 = 3 := by omega
  have e4 : ((8 * a + 3 = 15) = False) := eq_false (by omega)
  have e5 : (16 * it + 8 * a + 3) % 16 = 8 * a + 3 := by omega
  have e6 : ((3 : Nat) = 0) = False := eq_false (by decide)
  simp only [step1b, only, hE, e0, e1, e2, e3, e4, e5, e6, List.cons_append, List.nil_append, List.append_nil, List.append_assoc, ↓reduceIte]
  refine Go.alu (pc := 837) (ns := [2, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 838) (ns := [2, 1]) (w := 3) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 839) (ns := [0, 3, 0]) (w := 3) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 840) (ns := [3, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 841) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 842) (ns := [P, 0]) (w := P) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.shfl (pc := 843) (bv := 3) (arg := 2112) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by split <;> omega) rfl ?_
  refine Go.shfl (pc := 844) (bv := 3) (arg := 7744) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by split <;> omega) rfl ?_
  refine Go.alu (pc := 845) (ns := [3, 3]) (w := 24) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 846) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 847) (ns := [(adr t.1 0), 24]) (w := (adr t.1 24)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 848) (ns := [(adr t.1 24), 212992]) (w := (adr t.1 213016)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 849) (ns := [10000000]) (w := 10000000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 850) (o := 213016) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.fence (pc := 851) h rfl rfl (by first | rfl | omega) ?_
  refine Go.fence (pc := 852) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 853) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 854) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 855) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 856) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 857) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 858) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 859) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wbar (pc := 860) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := ((707, 0) :: (706, 4294967295) :: (702, (adr t.1 24)) :: (698, 7744) :: (696, 2112) :: (695, P) :: (692, 3) :: (14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (420, (pre k G)) :: (422, G) :: (423, it) :: (505, (128 * (it % 2))) :: (506, (adr t.1 (8 * (it % 2) + 213184))) :: (507, (8 * a)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 861) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 862) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 863) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 864) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 865) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 866) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 867) (ns := [1073758272]) (w := 1073758272) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 868) (ns := [7744, 1073758272]) (w := 4611756662049480256) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 869) (ns := [2112, 1073758272]) (w := 4611756662049474624) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 870) (ns := [1889534000]) (w := 1889534000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 871) (ns := [1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 872) (ns := [260]) (w := 260) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 873) (ns := [256]) (w := 256) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 874) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 875) (i := 0) (u := 3) (a := it % 2) (st := 3) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 876) (ns := [2112, 2]) (w := 2114) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 877) (ns := [7744, 2]) (w := 7746) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 878) (ns := [7746, 1073758272]) (w := 4611756662049480258) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 879) (ns := [2114, 1073758272]) (w := 4611756662049474626) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 880) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 881) (i := 1) (u := 3) (a := it % 2) (st := 3) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 882) (ns := [2112, 4]) (w := 2116) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 883) (ns := [7744, 4]) (w := 7748) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 884) (ns := [7748, 1073758272]) (w := 4611756662049480260) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := ((731, 4611756662049480260) :: (729, 2116) :: (722, 256) :: (721, 260) :: (720, 1) :: (719, 1889534000) :: (716, 1073758272) :: (702, (adr t.1 24)) :: (698, 7744) :: (696, 2112) :: (695, P) :: (692, 3) :: (14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (420, (pre k G)) :: (422, G) :: (423, it) :: (505, (128 * (it % 2))) :: (506, (adr t.1 (8 * (it % 2) + 213184))) :: (507, (8 * a)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 885) (ns := [2116, 1073758272]) (w := 4611756662049474628) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 886) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 887) (i := 2) (u := 3) (a := it % 2) (st := 3) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 888) (ns := [2112, 6]) (w := 2118) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 889) (ns := [7744, 6]) (w := 7750) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 890) (ns := [7750, 1073758272]) (w := 4611756662049480262) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 891) (ns := [2118, 1073758272]) (w := 4611756662049474630) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 892) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 893) (i := 3) (u := 3) (a := it % 2) (st := 3) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.wbar (pc := 894) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.alu (pc := 895) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 896) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 897) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 898) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 899) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 900) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 901) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 902) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 903) (ns := [(adr t.1 24), 213120]) (w := (adr t.1 213144)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 904) (ns := [3]) (w := 3) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.commit (pc := 905) (o := 213144) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) ?_
  refine Go.alu (pc := 906) (ns := [(8 * a), 12]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.taken (pc := 907) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.wbar (pc := 918) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := ((695, P) :: (692, 3) :: (14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (420, (pre k G)) :: (422, G) :: (423, it) :: (505, (128 * (it % 2))) :: (506, (adr t.1 (8 * (it % 2) + 213184))) :: (507, (8 * a)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

end
end Lachesis.MoeGemmSecond
