import Kernels.MoeGemmSecond.Walk

/-! # A step of the warp that multiplies

Written by `scripts/walk1.py`. -/

namespace Lachesis.MoeGemmSecond
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {n : Nat} {F : List Entry}

theorem w1_4e (h : Setup k d) {m : Nat} {G it a P W : Nat} {e : Prop} [Decidable e] (hr : t.1.val % 2 = 0) (hE : e) (he : (if W = ln t then 1 else 0) = 1) (hW : W = Elected k t.1 (wp t)) (ha : a < 2) (hP : P = (2 * it + a) % 2) (hm : m = 6 + 8 * (16 * it + 8 * a + 4) + it)
    (cont : Go k d t n 697 (m + 8) 4 ((14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (420, (pre k G)) :: (422, G) :: (423, it) :: (505, (128 * (it % 2))) :: (506, (adr t.1 (8 * (it % 2) + 213184))) :: (507, (8 * a + 4)) :: (425, 4) :: (424, P) :: cnts k) F) :
    Go k d t (n + 84) 613 m 4 ((14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (420, (pre k G)) :: (422, G) :: (423, it) :: (505, (128 * (it % 2))) :: (506, (adr t.1 (8 * (it % 2) + 213184))) :: (507, (8 * a + 4)) :: (425, 4) :: (424, P) :: cnts k) (step1b e (16 * it + 8 * a + 4) ++ F) := by
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  have e0 : (16 * it + 8 * a + 4) % 8 = 4 := by omega
  have e1 : (16 * it + 8 * a + 4) / 8 = 2 * it + a := by omega
  have e2 : (16 * it + 8 * a + 4) / 16 = it := by omega
  have e3 : (16 * it + 8 * a + 4) % 4 = 0 := by omega
  have e4 : ((8 * a + 4 = 15) = False) := eq_false (by omega)
  have e5 : (16 * it + 8 * a + 4) % 16 = 8 * a + 4 := by omega
  simp only [step1b, only, hE, e0, e1, e2, e3, e4, e5, List.cons_append, List.nil_append, List.append_nil, List.append_assoc, ↓reduceIte]
  refine Go.shfl (pc := 613) (bv := 4) (arg := 2624) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by split <;> omega) rfl ?_
  refine Go.shfl (pc := 614) (bv := 4) (arg := 8768) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by split <;> omega) rfl ?_
  refine Go.alu (pc := 615) (ns := [4, 3]) (w := 32) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 616) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 617) (ns := [(adr t.1 0), 32]) (w := (adr t.1 32)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 618) (ns := [(adr t.1 32), 212992]) (w := (adr t.1 213024)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 619) (ns := [10000000]) (w := 10000000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 620) (o := 213024) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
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
  refine Go.alu (pc := 631) (ns := [4, 504, (adr t.1 32)]) (w := (adr t.1 2048)) (h.text t) rfl rfl rfl rfl rfl (sMad (by omega) (by omega)) ?_
  refine Go.alu (pc := 632) (ns := [(adr t.1 2048), 204800]) (w := (adr t.1 206848)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 633) (ns := [(adr t.1 206848), 4]) (w := 12992) (h.text t) rfl rfl rfl rfl rfl (sShr hr (by omega) (by omega)) ?_
  refine Go.alu (pc := 634) (ns := [12992, 16352]) (w := 12992) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 635) (ns := [12992]) (w := 12992) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 636) (ns := [12992, 70403103916032]) (w := 70403103929024) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := ((529, 70403103929024) :: (524, (adr t.1 2048)) :: (514, (adr t.1 32)) :: (510, 8768) :: (508, 2624) :: (14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (420, (pre k G)) :: (422, G) :: (423, it) :: (505, (128 * (it % 2))) :: (506, (adr t.1 (8 * (it % 2) + 213184))) :: (507, (8 * a + 4)) :: (425, 4) :: (424, P) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 637) (ns := [256]) (w := 256) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.cp (pc := 638) (o := 206848) (st := 207872) h rfl rfl (by first | rfl | omega) rfl rfl (by decide +kernel) rfl (by decide) (by decide) (by simp only [sfaAt, sfbAt]) rfl ?_
  refine Go.alu (pc := 639) (ns := [(adr t.1 2048), 208896]) (w := (adr t.1 210944)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 640) (ns := [(adr t.1 210944), 4]) (w := 13248) (h.text t) rfl rfl rfl rfl rfl (sShr hr (by omega) (by omega)) ?_
  refine Go.alu (pc := 641) (ns := [13248, 16352]) (w := 13248) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 642) (ns := [13248]) (w := 13248) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 643) (ns := [13248, 70403103916032]) (w := 70403103929280) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 644) (ns := [260]) (w := 260) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.cp (pc := 645) (o := 210944) (st := 211968) h rfl rfl (by first | rfl | omega) rfl rfl (by decide +kernel) rfl (by decide) (by decide) (by simp only [sfaAt, sfbAt]) rfl ?_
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
  refine Go.alu (pc := 656) (ns := [8768, 1073758272]) (w := 4611756662049481280) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 657) (ns := [2624, 1073758272]) (w := 4611756662049475136) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 658) (ns := [(8 * a + 4), 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.alu (pc := 659) (ns := [1, 0, 1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 660) (ns := [278921216]) (w := 278921216) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := ((548, 278921216) :: (547, 1) :: (545, 4611756662049475136) :: (544, 4611756662049481280) :: (543, 1073758272) :: (514, (adr t.1 32)) :: (510, 8768) :: (508, 2624) :: (14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (420, (pre k G)) :: (422, G) :: (423, it) :: (505, (128 * (it % 2))) :: (506, (adr t.1 (8 * (it % 2) + 213184))) :: (507, (8 * a + 4)) :: (425, 4) :: (424, P) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 661) (ns := [260]) (w := 260) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 662) (ns := [256]) (w := 256) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 663) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.mma (pc := 664) (i := 0) (u := 0) (a := it % 2) (st := 4) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl (decide_eq_true (by omega)) (by omega) ?_
  refine Go.alu (pc := 665) (ns := [2624, 2]) (w := 2626) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 666) (ns := [8768, 2]) (w := 8770) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 667) (ns := [8770, 1073758272]) (w := 4611756662049481282) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 668) (ns := [2626, 1073758272]) (w := 4611756662049475138) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 669) (ns := [1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 670) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 671) (i := 1) (u := 0) (a := it % 2) (st := 4) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 672) (ns := [2624, 4]) (w := 2628) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 673) (ns := [8768, 4]) (w := 8772) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 674) (ns := [8772, 1073758272]) (w := 4611756662049481284) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 675) (ns := [2628, 1073758272]) (w := 4611756662049475140) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 676) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 677) (i := 2) (u := 0) (a := it % 2) (st := 4) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 678) (ns := [2624, 6]) (w := 2630) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 679) (ns := [8768, 6]) (w := 8774) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 680) (ns := [8774, 1073758272]) (w := 4611756662049481286) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 681) (ns := [2630, 1073758272]) (w := 4611756662049475142) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 682) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 683) (i := 3) (u := 0) (a := it % 2) (st := 4) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.wbar (pc := 684) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := ((514, (adr t.1 32)) :: (14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (420, (pre k G)) :: (422, G) :: (423, it) :: (505, (128 * (it % 2))) :: (506, (adr t.1 (8 * (it % 2) + 213184))) :: (507, (8 * a + 4)) :: (425, 4) :: (424, P) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 685) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 686) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 687) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 688) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 689) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 690) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 691) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 692) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 693) (ns := [(adr t.1 32), 213120]) (w := (adr t.1 213152)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 694) (ns := [3]) (w := 3) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.commit (pc := 695) (o := 213152) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) ?_
  refine Go.wbar (pc := 696) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := ((14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (420, (pre k G)) :: (422, G) :: (423, it) :: (505, (128 * (it % 2))) :: (506, (adr t.1 (8 * (it % 2) + 213184))) :: (507, (8 * a + 4)) :: (425, 4) :: (424, P) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

theorem w1_5e (h : Setup k d) {m : Nat} {G it a P W : Nat} {e : Prop} [Decidable e] (hr : t.1.val % 2 = 0) (hE : e) (he : (if W = ln t then 1 else 0) = 1) (hW : W = Elected k t.1 (wp t)) (ha : a < 2) (hP : P = (2 * it + a) % 2) (hm : m = 6 + 8 * (16 * it + 8 * a + 5) + it)
    (cont : Go k d t n 767 (m + 8) 4 ((581, P) :: (578, 5) :: (14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (420, (pre k G)) :: (422, G) :: (423, it) :: (505, (128 * (it % 2))) :: (506, (adr t.1 (8 * (it % 2) + 213184))) :: (507, (8 * a + 4)) :: cnts k) F) :
    Go k d t (n + 70) 697 m 4 ((14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (420, (pre k G)) :: (422, G) :: (423, it) :: (505, (128 * (it % 2))) :: (506, (adr t.1 (8 * (it % 2) + 213184))) :: (507, (8 * a + 4)) :: (425, 4) :: (424, P) :: cnts k) (step1b e (16 * it + 8 * a + 5) ++ F) := by
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  have e0 : (16 * it + 8 * a + 5) % 8 = 5 := by omega
  have e1 : (16 * it + 8 * a + 5) / 8 = 2 * it + a := by omega
  have e2 : (16 * it + 8 * a + 5) / 16 = it := by omega
  have e3 : (16 * it + 8 * a + 5) % 4 = 1 := by omega
  have e4 : ((8 * a + 5 = 15) = False) := eq_false (by omega)
  have e5 : (16 * it + 8 * a + 5) % 16 = 8 * a + 5 := by omega
  have e6 : ((1 : Nat) = 0) = False := eq_false (by decide)
  simp only [step1b, only, hE, e0, e1, e2, e3, e4, e5, e6, List.cons_append, List.nil_append, List.append_nil, List.append_assoc, ↓reduceIte]
  refine Go.alu (pc := 697) (ns := [4, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 698) (ns := [4, 1]) (w := 5) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 699) (ns := [0, 5, 0]) (w := 5) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 700) (ns := [5, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 701) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 702) (ns := [P, 0]) (w := P) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.shfl (pc := 703) (bv := 5) (arg := 3136) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by split <;> omega) rfl ?_
  refine Go.shfl (pc := 704) (bv := 5) (arg := 9792) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by split <;> omega) rfl ?_
  refine Go.alu (pc := 705) (ns := [5, 3]) (w := 40) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 706) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 707) (ns := [(adr t.1 0), 40]) (w := (adr t.1 40)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 708) (ns := [(adr t.1 40), 212992]) (w := (adr t.1 213032)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 709) (ns := [10000000]) (w := 10000000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 710) (o := 213032) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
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
  refine Go.sel (b' := ((593, 0) :: (592, 4294967295) :: (588, (adr t.1 40)) :: (584, 9792) :: (582, 3136) :: (581, P) :: (578, 5) :: (14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (420, (pre k G)) :: (422, G) :: (423, it) :: (505, (128 * (it % 2))) :: (506, (adr t.1 (8 * (it % 2) + 213184))) :: (507, (8 * a + 4)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 721) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 722) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 723) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 724) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 725) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 726) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 727) (ns := [1073758272]) (w := 1073758272) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 728) (ns := [9792, 1073758272]) (w := 4611756662049482304) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 729) (ns := [3136, 1073758272]) (w := 4611756662049475648) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 730) (ns := [815792144]) (w := 815792144) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 731) (ns := [1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 732) (ns := [260]) (w := 260) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 733) (ns := [256]) (w := 256) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 734) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 735) (i := 0) (u := 1) (a := it % 2) (st := 5) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 736) (ns := [3136, 2]) (w := 3138) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 737) (ns := [9792, 2]) (w := 9794) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 738) (ns := [9794, 1073758272]) (w := 4611756662049482306) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 739) (ns := [3138, 1073758272]) (w := 4611756662049475650) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 740) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 741) (i := 1) (u := 1) (a := it % 2) (st := 5) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 742) (ns := [3136, 4]) (w := 3140) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 743) (ns := [9792, 4]) (w := 9796) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 744) (ns := [9796, 1073758272]) (w := 4611756662049482308) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := ((617, 4611756662049482308) :: (615, 3140) :: (608, 256) :: (607, 260) :: (606, 1) :: (605, 815792144) :: (602, 1073758272) :: (588, (adr t.1 40)) :: (584, 9792) :: (582, 3136) :: (581, P) :: (578, 5) :: (14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (420, (pre k G)) :: (422, G) :: (423, it) :: (505, (128 * (it % 2))) :: (506, (adr t.1 (8 * (it % 2) + 213184))) :: (507, (8 * a + 4)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 745) (ns := [3140, 1073758272]) (w := 4611756662049475652) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 746) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 747) (i := 2) (u := 1) (a := it % 2) (st := 5) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 748) (ns := [3136, 6]) (w := 3142) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 749) (ns := [9792, 6]) (w := 9798) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 750) (ns := [9798, 1073758272]) (w := 4611756662049482310) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 751) (ns := [3142, 1073758272]) (w := 4611756662049475654) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 752) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 753) (i := 3) (u := 1) (a := it % 2) (st := 5) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.wbar (pc := 754) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.alu (pc := 755) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 756) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 757) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 758) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 759) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 760) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 761) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 762) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 763) (ns := [(adr t.1 40), 213120]) (w := (adr t.1 213160)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 764) (ns := [3]) (w := 3) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.commit (pc := 765) (o := 213160) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) ?_
  refine Go.wbar (pc := 766) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := ((581, P) :: (578, 5) :: (14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (420, (pre k G)) :: (422, G) :: (423, it) :: (505, (128 * (it % 2))) :: (506, (adr t.1 (8 * (it % 2) + 213184))) :: (507, (8 * a + 4)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

theorem w1_6e (h : Setup k d) {m : Nat} {G it a P W : Nat} {e : Prop} [Decidable e] (hr : t.1.val % 2 = 0) (hE : e) (he : (if W = ln t then 1 else 0) = 1) (hW : W = Elected k t.1 (wp t)) (ha : a < 2) (hP : P = (2 * it + a) % 2) (hm : m = 6 + 8 * (16 * it + 8 * a + 6) + it)
    (cont : Go k d t n 837 (m + 8) 4 ((638, P) :: (635, 6) :: (14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (420, (pre k G)) :: (422, G) :: (423, it) :: (505, (128 * (it % 2))) :: (506, (adr t.1 (8 * (it % 2) + 213184))) :: (507, (8 * a + 4)) :: cnts k) F) :
    Go k d t (n + 70) 767 m 4 ((14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (420, (pre k G)) :: (422, G) :: (423, it) :: (505, (128 * (it % 2))) :: (506, (adr t.1 (8 * (it % 2) + 213184))) :: (507, (8 * a + 4)) :: (578, 5) :: (581, P) :: cnts k) (step1b e (16 * it + 8 * a + 6) ++ F) := by
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  have e0 : (16 * it + 8 * a + 6) % 8 = 6 := by omega
  have e1 : (16 * it + 8 * a + 6) / 8 = 2 * it + a := by omega
  have e2 : (16 * it + 8 * a + 6) / 16 = it := by omega
  have e3 : (16 * it + 8 * a + 6) % 4 = 2 := by omega
  have e4 : ((8 * a + 6 = 15) = False) := eq_false (by omega)
  have e5 : (16 * it + 8 * a + 6) % 16 = 8 * a + 6 := by omega
  have e6 : ((2 : Nat) = 0) = False := eq_false (by decide)
  simp only [step1b, only, hE, e0, e1, e2, e3, e4, e5, e6, List.cons_append, List.nil_append, List.append_nil, List.append_assoc, ↓reduceIte]
  refine Go.alu (pc := 767) (ns := [5, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 768) (ns := [5, 1]) (w := 6) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 769) (ns := [0, 6, 0]) (w := 6) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 770) (ns := [6, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 771) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 772) (ns := [P, 0]) (w := P) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.shfl (pc := 773) (bv := 6) (arg := 3648) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by split <;> omega) rfl ?_
  refine Go.shfl (pc := 774) (bv := 6) (arg := 10816) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by split <;> omega) rfl ?_
  refine Go.alu (pc := 775) (ns := [6, 3]) (w := 48) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 776) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 777) (ns := [(adr t.1 0), 48]) (w := (adr t.1 48)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 778) (ns := [(adr t.1 48), 212992]) (w := (adr t.1 213040)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 779) (ns := [10000000]) (w := 10000000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 780) (o := 213040) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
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
  refine Go.sel (b' := ((650, 0) :: (649, 4294967295) :: (645, (adr t.1 48)) :: (641, 10816) :: (639, 3648) :: (638, P) :: (635, 6) :: (14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (420, (pre k G)) :: (422, G) :: (423, it) :: (505, (128 * (it % 2))) :: (506, (adr t.1 (8 * (it % 2) + 213184))) :: (507, (8 * a + 4)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 791) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 792) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 793) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 794) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 795) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 796) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 797) (ns := [1073758272]) (w := 1073758272) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 798) (ns := [10816, 1073758272]) (w := 4611756662049483328) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 799) (ns := [3648, 1073758272]) (w := 4611756662049476160) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 800) (ns := [1352663072]) (w := 1352663072) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 801) (ns := [1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 802) (ns := [260]) (w := 260) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 803) (ns := [256]) (w := 256) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 804) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 805) (i := 0) (u := 2) (a := it % 2) (st := 6) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 806) (ns := [3648, 2]) (w := 3650) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 807) (ns := [10816, 2]) (w := 10818) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 808) (ns := [10818, 1073758272]) (w := 4611756662049483330) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 809) (ns := [3650, 1073758272]) (w := 4611756662049476162) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 810) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 811) (i := 1) (u := 2) (a := it % 2) (st := 6) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 812) (ns := [3648, 4]) (w := 3652) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 813) (ns := [10816, 4]) (w := 10820) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 814) (ns := [10820, 1073758272]) (w := 4611756662049483332) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := ((674, 4611756662049483332) :: (672, 3652) :: (665, 256) :: (664, 260) :: (663, 1) :: (662, 1352663072) :: (659, 1073758272) :: (645, (adr t.1 48)) :: (641, 10816) :: (639, 3648) :: (638, P) :: (635, 6) :: (14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (420, (pre k G)) :: (422, G) :: (423, it) :: (505, (128 * (it % 2))) :: (506, (adr t.1 (8 * (it % 2) + 213184))) :: (507, (8 * a + 4)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 815) (ns := [3652, 1073758272]) (w := 4611756662049476164) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 816) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 817) (i := 2) (u := 2) (a := it % 2) (st := 6) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 818) (ns := [3648, 6]) (w := 3654) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 819) (ns := [10816, 6]) (w := 10822) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 820) (ns := [10822, 1073758272]) (w := 4611756662049483334) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 821) (ns := [3654, 1073758272]) (w := 4611756662049476166) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 822) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 823) (i := 3) (u := 2) (a := it % 2) (st := 6) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.wbar (pc := 824) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.alu (pc := 825) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 826) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 827) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 828) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 829) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 830) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 831) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 832) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 833) (ns := [(adr t.1 48), 213120]) (w := (adr t.1 213168)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 834) (ns := [3]) (w := 3) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.commit (pc := 835) (o := 213168) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) ?_
  refine Go.wbar (pc := 836) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := ((638, P) :: (635, 6) :: (14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (420, (pre k G)) :: (422, G) :: (423, it) :: (505, (128 * (it % 2))) :: (506, (adr t.1 (8 * (it % 2) + 213184))) :: (507, (8 * a + 4)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

theorem w1_7el (h : Setup k d) {m : Nat} {G it a P W : Nat} {e : Prop} [Decidable e] (hr : t.1.val % 2 = 0) (hE : e) (he : (if W = ln t then 1 else 0) = 1) (hW : W = Elected k t.1 (wp t)) (ha : a = 1) (hP : P = (2 * it + a) % 2) (hm : m = 6 + 8 * (16 * it + 8 * a + 7) + it)
    (cont : Go k d t n 919 (m + 9) 4 ((695, P) :: (692, 7) :: (14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (420, (pre k G)) :: (422, G) :: (423, it) :: (505, (128 * (it % 2))) :: (506, (adr t.1 (8 * (it % 2) + 213184))) :: (507, (8 * a + 4)) :: cnts k) F) :
    Go k d t (n + 82) 837 m 4 ((14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (420, (pre k G)) :: (422, G) :: (423, it) :: (505, (128 * (it % 2))) :: (506, (adr t.1 (8 * (it % 2) + 213184))) :: (507, (8 * a + 4)) :: (635, 6) :: (638, P) :: cnts k) (step1b e (16 * it + 8 * a + 7) ++ F) := by
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  have e0 : (16 * it + 8 * a + 7) % 8 = 7 := by omega
  have e1 : (16 * it + 8 * a + 7) / 8 = 2 * it + a := by omega
  have e2 : (16 * it + 8 * a + 7) / 16 = it := by omega
  have e3 : (16 * it + 8 * a + 7) % 4 = 3 := by omega
  have e4 : ((8 * a + 7 = 15) = True) := eq_true (by omega)
  have e5 : (16 * it + 8 * a + 7) % 16 = 8 * a + 7 := by omega
  have e6 : ((3 : Nat) = 0) = False := eq_false (by decide)
  simp only [step1b, only, hE, e0, e1, e2, e3, e4, e5, e6, List.cons_append, List.nil_append, List.append_nil, List.append_assoc, ↓reduceIte]
  refine Go.alu (pc := 837) (ns := [6, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 838) (ns := [6, 1]) (w := 7) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 839) (ns := [0, 7, 0]) (w := 7) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 840) (ns := [7, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 841) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 842) (ns := [P, 0]) (w := P) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.shfl (pc := 843) (bv := 7) (arg := 4160) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by split <;> omega) rfl ?_
  refine Go.shfl (pc := 844) (bv := 7) (arg := 11840) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by split <;> omega) rfl ?_
  refine Go.alu (pc := 845) (ns := [7, 3]) (w := 56) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 846) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 847) (ns := [(adr t.1 0), 56]) (w := (adr t.1 56)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 848) (ns := [(adr t.1 56), 212992]) (w := (adr t.1 213048)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 849) (ns := [10000000]) (w := 10000000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 850) (o := 213048) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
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
  refine Go.sel (b' := ((707, 0) :: (706, 4294967295) :: (702, (adr t.1 56)) :: (698, 11840) :: (696, 4160) :: (695, P) :: (692, 7) :: (14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (420, (pre k G)) :: (422, G) :: (423, it) :: (505, (128 * (it % 2))) :: (506, (adr t.1 (8 * (it % 2) + 213184))) :: (507, (8 * a + 4)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 861) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 862) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 863) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 864) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 865) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 866) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 867) (ns := [1073758272]) (w := 1073758272) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 868) (ns := [11840, 1073758272]) (w := 4611756662049484352) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 869) (ns := [4160, 1073758272]) (w := 4611756662049476672) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 870) (ns := [1889534000]) (w := 1889534000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 871) (ns := [1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 872) (ns := [260]) (w := 260) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 873) (ns := [256]) (w := 256) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 874) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 875) (i := 0) (u := 3) (a := it % 2) (st := 7) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 876) (ns := [4160, 2]) (w := 4162) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 877) (ns := [11840, 2]) (w := 11842) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 878) (ns := [11842, 1073758272]) (w := 4611756662049484354) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 879) (ns := [4162, 1073758272]) (w := 4611756662049476674) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 880) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 881) (i := 1) (u := 3) (a := it % 2) (st := 7) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 882) (ns := [4160, 4]) (w := 4164) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 883) (ns := [11840, 4]) (w := 11844) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 884) (ns := [11844, 1073758272]) (w := 4611756662049484356) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := ((731, 4611756662049484356) :: (729, 4164) :: (722, 256) :: (721, 260) :: (720, 1) :: (719, 1889534000) :: (716, 1073758272) :: (702, (adr t.1 56)) :: (698, 11840) :: (696, 4160) :: (695, P) :: (692, 7) :: (14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (420, (pre k G)) :: (422, G) :: (423, it) :: (505, (128 * (it % 2))) :: (506, (adr t.1 (8 * (it % 2) + 213184))) :: (507, (8 * a + 4)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 885) (ns := [4164, 1073758272]) (w := 4611756662049476676) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 886) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 887) (i := 2) (u := 3) (a := it % 2) (st := 7) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 888) (ns := [4160, 6]) (w := 4166) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 889) (ns := [11840, 6]) (w := 11846) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 890) (ns := [11846, 1073758272]) (w := 4611756662049484358) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 891) (ns := [4166, 1073758272]) (w := 4611756662049476678) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 892) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 893) (i := 3) (u := 3) (a := it % 2) (st := 7) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.wbar (pc := 894) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.alu (pc := 895) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 896) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 897) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 898) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 899) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 900) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 901) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 902) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 903) (ns := [(adr t.1 56), 213120]) (w := (adr t.1 213176)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 904) (ns := [3]) (w := 3) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.commit (pc := 905) (o := 213176) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) ?_
  refine Go.alu (pc := 906) (ns := [(8 * a + 4), 12]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_zero (by omega))) ?_
  refine Go.past (pc := 907) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 908) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := ((748, 4294967295) :: (695, P) :: (692, 7) :: (14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (420, (pre k G)) :: (422, G) :: (423, it) :: (505, (128 * (it % 2))) :: (506, (adr t.1 (8 * (it % 2) + 213184))) :: (507, (8 * a + 4)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 909) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 910) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 911) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 912) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 913) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 914) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 915) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 916) (ns := [3]) (w := 3) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.commit (pc := 917) (o := (8 * (it % 2) + 213184)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) ?_
  refine Go.wbar (pc := 918) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := ((695, P) :: (692, 7) :: (14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (420, (pre k G)) :: (422, G) :: (423, it) :: (505, (128 * (it % 2))) :: (506, (adr t.1 (8 * (it % 2) + 213184))) :: (507, (8 * a + 4)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

theorem w1_7e (h : Setup k d) {m : Nat} {G it a P W : Nat} {e : Prop} [Decidable e] (hr : t.1.val % 2 = 0) (hE : e) (he : (if W = ln t then 1 else 0) = 1) (hW : W = Elected k t.1 (wp t)) (ha : a < 1) (hP : P = (2 * it + a) % 2) (hm : m = 6 + 8 * (16 * it + 8 * a + 7) + it)
    (cont : Go k d t n 919 (m + 8) 4 ((695, P) :: (692, 7) :: (14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (420, (pre k G)) :: (422, G) :: (423, it) :: (505, (128 * (it % 2))) :: (506, (adr t.1 (8 * (it % 2) + 213184))) :: (507, (8 * a + 4)) :: cnts k) F) :
    Go k d t (n + 72) 837 m 4 ((14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (420, (pre k G)) :: (422, G) :: (423, it) :: (505, (128 * (it % 2))) :: (506, (adr t.1 (8 * (it % 2) + 213184))) :: (507, (8 * a + 4)) :: (635, 6) :: (638, P) :: cnts k) (step1b e (16 * it + 8 * a + 7) ++ F) := by
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  have e0 : (16 * it + 8 * a + 7) % 8 = 7 := by omega
  have e1 : (16 * it + 8 * a + 7) / 8 = 2 * it + a := by omega
  have e2 : (16 * it + 8 * a + 7) / 16 = it := by omega
  have e3 : (16 * it + 8 * a + 7) % 4 = 3 := by omega
  have e4 : ((8 * a + 7 = 15) = False) := eq_false (by omega)
  have e5 : (16 * it + 8 * a + 7) % 16 = 8 * a + 7 := by omega
  have e6 : ((3 : Nat) = 0) = False := eq_false (by decide)
  simp only [step1b, only, hE, e0, e1, e2, e3, e4, e5, e6, List.cons_append, List.nil_append, List.append_nil, List.append_assoc, ↓reduceIte]
  refine Go.alu (pc := 837) (ns := [6, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 838) (ns := [6, 1]) (w := 7) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 839) (ns := [0, 7, 0]) (w := 7) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 840) (ns := [7, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 841) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 842) (ns := [P, 0]) (w := P) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.shfl (pc := 843) (bv := 7) (arg := 4160) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by split <;> omega) rfl ?_
  refine Go.shfl (pc := 844) (bv := 7) (arg := 11840) h rfl rfl (by first | rfl | omega) rfl rfl rfl rfl rfl rfl rfl (by split <;> omega) rfl ?_
  refine Go.alu (pc := 845) (ns := [7, 3]) (w := 56) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 846) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 847) (ns := [(adr t.1 0), 56]) (w := (adr t.1 56)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 848) (ns := [(adr t.1 56), 212992]) (w := (adr t.1 213048)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 849) (ns := [10000000]) (w := 10000000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 850) (o := 213048) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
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
  refine Go.sel (b' := ((707, 0) :: (706, 4294967295) :: (702, (adr t.1 56)) :: (698, 11840) :: (696, 4160) :: (695, P) :: (692, 7) :: (14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (420, (pre k G)) :: (422, G) :: (423, it) :: (505, (128 * (it % 2))) :: (506, (adr t.1 (8 * (it % 2) + 213184))) :: (507, (8 * a + 4)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 861) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 862) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 863) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 864) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 865) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 866) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 867) (ns := [1073758272]) (w := 1073758272) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 868) (ns := [11840, 1073758272]) (w := 4611756662049484352) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 869) (ns := [4160, 1073758272]) (w := 4611756662049476672) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 870) (ns := [1889534000]) (w := 1889534000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 871) (ns := [1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 872) (ns := [260]) (w := 260) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 873) (ns := [256]) (w := 256) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 874) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 875) (i := 0) (u := 3) (a := it % 2) (st := 7) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 876) (ns := [4160, 2]) (w := 4162) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 877) (ns := [11840, 2]) (w := 11842) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 878) (ns := [11842, 1073758272]) (w := 4611756662049484354) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 879) (ns := [4162, 1073758272]) (w := 4611756662049476674) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 880) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 881) (i := 1) (u := 3) (a := it % 2) (st := 7) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 882) (ns := [4160, 4]) (w := 4164) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 883) (ns := [11840, 4]) (w := 11844) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 884) (ns := [11844, 1073758272]) (w := 4611756662049484356) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := ((731, 4611756662049484356) :: (729, 4164) :: (722, 256) :: (721, 260) :: (720, 1) :: (719, 1889534000) :: (716, 1073758272) :: (702, (adr t.1 56)) :: (698, 11840) :: (696, 4160) :: (695, P) :: (692, 7) :: (14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (420, (pre k G)) :: (422, G) :: (423, it) :: (505, (128 * (it % 2))) :: (506, (adr t.1 (8 * (it % 2) + 213184))) :: (507, (8 * a + 4)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 885) (ns := [4164, 1073758272]) (w := 4611756662049476676) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 886) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 887) (i := 2) (u := 3) (a := it % 2) (st := 7) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 888) (ns := [4160, 6]) (w := 4166) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 889) (ns := [11840, 6]) (w := 11846) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 890) (ns := [11846, 1073758272]) (w := 4611756662049484358) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 891) (ns := [4166, 1073758272]) (w := 4611756662049476678) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 892) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 893) (i := 3) (u := 3) (a := it % 2) (st := 7) (e := 1) h rfl rfl (by first | rfl | omega) (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl rfl (by omega) ?_
  refine Go.wbar (pc := 894) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.alu (pc := 895) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 896) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 897) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 898) (W := W) (v := 1) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluYes (pc := 899) (ns := [1]) (v := 1) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 900) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 901) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 902) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 903) (ns := [(adr t.1 56), 213120]) (w := (adr t.1 213176)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 904) (ns := [3]) (w := 3) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.commit (pc := 905) (o := 213176) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) ?_
  refine Go.alu (pc := 906) (ns := [(8 * a + 4), 12]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.taken (pc := 907) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.wbar (pc := 918) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := ((695, P) :: (692, 7) :: (14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (420, (pre k G)) :: (422, G) :: (423, it) :: (505, (128 * (it % 2))) :: (506, (adr t.1 (8 * (it % 2) + 213184))) :: (507, (8 * a + 4)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

end
end Lachesis.MoeGemmSecond
