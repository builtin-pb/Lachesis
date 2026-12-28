import Kernels.MoeGemmSecond.Walk

/-! # A step of the warp that multiplies

Written by `scripts/walk1.py`. -/

namespace Lachesis.MoeGemmSecond
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {n : Nat} {F : List Entry}

theorem w1_4n (h : Setup k d) {m : Nat} {G it a P W : Nat} {e : Prop} [Decidable e] (hE : ¬e) (he : (if W = ln t then 1 else 0) = 0) (hW : W = Elected k t.1 (wp t)) (ha : a < 2) (hP : P = (2 * it + a) % 2) (hm : m = 6 + 8 * (16 * it + 8 * a + 4) + it)
    (cont : Go k d t n 697 (m + 8) 4 ((14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (420, (pre k G)) :: (422, G) :: (423, it) :: (505, (128 * (it % 2))) :: (506, (adr t.1 (8 * (it % 2) + 213184))) :: (507, (8 * a + 4)) :: (425, 4) :: (424, P) :: cnts k) F) :
    Go k d t (n + 37) 613 m 4 ((14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (420, (pre k G)) :: (422, G) :: (423, it) :: (505, (128 * (it % 2))) :: (506, (adr t.1 (8 * (it % 2) + 213184))) :: (507, (8 * a + 4)) :: (425, 4) :: (424, P) :: cnts k) (step1b e (16 * it + 8 * a + 4) ++ F) := by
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
  refine Go.elect (pc := 626) (W := W) (v := 0) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluNo (pc := 627) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 628) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 629) (ns := [0, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 630) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.wbar (pc := 646) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.alu (pc := 647) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 648) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 649) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 650) (W := W) (v := 0) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluNo (pc := 651) (h.text t) rfl rfl rfl rfl ?_
  refine Go.sel (b' := ((540, W) :: (538, 0) :: (514, (adr t.1 32)) :: (510, 8768) :: (508, 2624) :: (14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (420, (pre k G)) :: (422, G) :: (423, it) :: (505, (128 * (it % 2))) :: (506, (adr t.1 (8 * (it % 2) + 213184))) :: (507, (8 * a + 4)) :: (425, 4) :: (424, P) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 652) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 653) (ns := [0, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 654) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.wbar (pc := 684) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.alu (pc := 685) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 686) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 687) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 688) (W := W) (v := 0) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluNo (pc := 689) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 690) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 691) (ns := [0, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 692) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.wbar (pc := 696) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := ((14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (420, (pre k G)) :: (422, G) :: (423, it) :: (505, (128 * (it % 2))) :: (506, (adr t.1 (8 * (it % 2) + 213184))) :: (507, (8 * a + 4)) :: (425, 4) :: (424, P) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

theorem w1_5n (h : Setup k d) {m : Nat} {G it a P W : Nat} {e : Prop} [Decidable e] (hE : ¬e) (he : (if W = ln t then 1 else 0) = 0) (hW : W = Elected k t.1 (wp t)) (ha : a < 2) (hP : P = (2 * it + a) % 2) (hm : m = 6 + 8 * (16 * it + 8 * a + 5) + it)
    (cont : Go k d t n 767 (m + 8) 4 ((581, P) :: (578, 5) :: (14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (420, (pre k G)) :: (422, G) :: (423, it) :: (505, (128 * (it % 2))) :: (506, (adr t.1 (8 * (it % 2) + 213184))) :: (507, (8 * a + 4)) :: cnts k) F) :
    Go k d t (n + 40) 697 m 4 ((14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (420, (pre k G)) :: (422, G) :: (423, it) :: (505, (128 * (it % 2))) :: (506, (adr t.1 (8 * (it % 2) + 213184))) :: (507, (8 * a + 4)) :: (425, 4) :: (424, P) :: cnts k) (step1b e (16 * it + 8 * a + 5) ++ F) := by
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
  refine Go.elect (pc := 717) (W := W) (v := 0) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluNo (pc := 718) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 719) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wbar (pc := 720) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := ((593, 0) :: (592, 4294967295) :: (588, (adr t.1 40)) :: (584, 9792) :: (582, 3136) :: (581, P) :: (578, 5) :: (14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (420, (pre k G)) :: (422, G) :: (423, it) :: (505, (128 * (it % 2))) :: (506, (adr t.1 (8 * (it % 2) + 213184))) :: (507, (8 * a + 4)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 721) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 722) (W := W) (v := 0) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluNo (pc := 723) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 724) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 725) (ns := [0, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 726) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.wbar (pc := 754) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.alu (pc := 755) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 756) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 757) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 758) (W := W) (v := 0) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluNo (pc := 759) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 760) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 761) (ns := [0, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 762) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.wbar (pc := 766) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := ((581, P) :: (578, 5) :: (14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (420, (pre k G)) :: (422, G) :: (423, it) :: (505, (128 * (it % 2))) :: (506, (adr t.1 (8 * (it % 2) + 213184))) :: (507, (8 * a + 4)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

theorem w1_6n (h : Setup k d) {m : Nat} {G it a P W : Nat} {e : Prop} [Decidable e] (hE : ¬e) (he : (if W = ln t then 1 else 0) = 0) (hW : W = Elected k t.1 (wp t)) (ha : a < 2) (hP : P = (2 * it + a) % 2) (hm : m = 6 + 8 * (16 * it + 8 * a + 6) + it)
    (cont : Go k d t n 837 (m + 8) 4 ((638, P) :: (635, 6) :: (14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (420, (pre k G)) :: (422, G) :: (423, it) :: (505, (128 * (it % 2))) :: (506, (adr t.1 (8 * (it % 2) + 213184))) :: (507, (8 * a + 4)) :: cnts k) F) :
    Go k d t (n + 40) 767 m 4 ((14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (420, (pre k G)) :: (422, G) :: (423, it) :: (505, (128 * (it % 2))) :: (506, (adr t.1 (8 * (it % 2) + 213184))) :: (507, (8 * a + 4)) :: (578, 5) :: (581, P) :: cnts k) (step1b e (16 * it + 8 * a + 6) ++ F) := by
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
  refine Go.elect (pc := 787) (W := W) (v := 0) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluNo (pc := 788) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 789) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wbar (pc := 790) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := ((650, 0) :: (649, 4294967295) :: (645, (adr t.1 48)) :: (641, 10816) :: (639, 3648) :: (638, P) :: (635, 6) :: (14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (420, (pre k G)) :: (422, G) :: (423, it) :: (505, (128 * (it % 2))) :: (506, (adr t.1 (8 * (it % 2) + 213184))) :: (507, (8 * a + 4)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 791) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 792) (W := W) (v := 0) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluNo (pc := 793) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 794) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 795) (ns := [0, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 796) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.wbar (pc := 824) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.alu (pc := 825) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 826) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 827) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 828) (W := W) (v := 0) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluNo (pc := 829) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 830) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 831) (ns := [0, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 832) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.wbar (pc := 836) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := ((638, P) :: (635, 6) :: (14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (420, (pre k G)) :: (422, G) :: (423, it) :: (505, (128 * (it % 2))) :: (506, (adr t.1 (8 * (it % 2) + 213184))) :: (507, (8 * a + 4)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

theorem w1_7nl (h : Setup k d) {m : Nat} {G it a P W : Nat} {e : Prop} [Decidable e] (hE : ¬e) (he : (if W = ln t then 1 else 0) = 0) (hW : W = Elected k t.1 (wp t)) (ha : a = 1) (hP : P = (2 * it + a) % 2) (hm : m = 6 + 8 * (16 * it + 8 * a + 7) + it)
    (cont : Go k d t n 919 (m + 9) 4 ((695, P) :: (692, 7) :: (14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (420, (pre k G)) :: (422, G) :: (423, it) :: (505, (128 * (it % 2))) :: (506, (adr t.1 (8 * (it % 2) + 213184))) :: (507, (8 * a + 4)) :: cnts k) F) :
    Go k d t (n + 50) 837 m 4 ((14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (420, (pre k G)) :: (422, G) :: (423, it) :: (505, (128 * (it % 2))) :: (506, (adr t.1 (8 * (it % 2) + 213184))) :: (507, (8 * a + 4)) :: (635, 6) :: (638, P) :: cnts k) (step1b e (16 * it + 8 * a + 7) ++ F) := by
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
  refine Go.elect (pc := 857) (W := W) (v := 0) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluNo (pc := 858) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 859) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wbar (pc := 860) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := ((707, 0) :: (706, 4294967295) :: (702, (adr t.1 56)) :: (698, 11840) :: (696, 4160) :: (695, P) :: (692, 7) :: (14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (420, (pre k G)) :: (422, G) :: (423, it) :: (505, (128 * (it % 2))) :: (506, (adr t.1 (8 * (it % 2) + 213184))) :: (507, (8 * a + 4)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 861) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 862) (W := W) (v := 0) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluNo (pc := 863) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 864) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 865) (ns := [0, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 866) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.wbar (pc := 894) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.alu (pc := 895) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 896) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 897) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 898) (W := W) (v := 0) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluNo (pc := 899) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 900) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 901) (ns := [0, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 902) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 906) (ns := [(8 * a + 4), 12]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_zero (by omega))) ?_
  refine Go.past (pc := 907) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 908) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 909) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 910) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 911) (W := W) (v := 0) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluNo (pc := 912) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 913) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 914) (ns := [0, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := ((753, 1) :: (695, P) :: (692, 7) :: (14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (420, (pre k G)) :: (422, G) :: (423, it) :: (505, (128 * (it % 2))) :: (506, (adr t.1 (8 * (it % 2) + 213184))) :: (507, (8 * a + 4)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.taken (pc := 915) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.wbar (pc := 918) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := ((695, P) :: (692, 7) :: (14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (420, (pre k G)) :: (422, G) :: (423, it) :: (505, (128 * (it % 2))) :: (506, (adr t.1 (8 * (it % 2) + 213184))) :: (507, (8 * a + 4)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

theorem w1_7n (h : Setup k d) {m : Nat} {G it a P W : Nat} {e : Prop} [Decidable e] (hE : ¬e) (he : (if W = ln t then 1 else 0) = 0) (hW : W = Elected k t.1 (wp t)) (ha : a < 1) (hP : P = (2 * it + a) % 2) (hm : m = 6 + 8 * (16 * it + 8 * a + 7) + it)
    (cont : Go k d t n 919 (m + 8) 4 ((695, P) :: (692, 7) :: (14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (420, (pre k G)) :: (422, G) :: (423, it) :: (505, (128 * (it % 2))) :: (506, (adr t.1 (8 * (it % 2) + 213184))) :: (507, (8 * a + 4)) :: cnts k) F) :
    Go k d t (n + 42) 837 m 4 ((14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (420, (pre k G)) :: (422, G) :: (423, it) :: (505, (128 * (it % 2))) :: (506, (adr t.1 (8 * (it % 2) + 213184))) :: (507, (8 * a + 4)) :: (635, 6) :: (638, P) :: cnts k) (step1b e (16 * it + 8 * a + 7) ++ F) := by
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
  refine Go.elect (pc := 857) (W := W) (v := 0) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluNo (pc := 858) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 859) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wbar (pc := 860) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := ((707, 0) :: (706, 4294967295) :: (702, (adr t.1 56)) :: (698, 11840) :: (696, 4160) :: (695, P) :: (692, 7) :: (14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (420, (pre k G)) :: (422, G) :: (423, it) :: (505, (128 * (it % 2))) :: (506, (adr t.1 (8 * (it % 2) + 213184))) :: (507, (8 * a + 4)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 861) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 862) (W := W) (v := 0) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluNo (pc := 863) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 864) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 865) (ns := [0, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 866) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.wbar (pc := 894) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.alu (pc := 895) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 896) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 897) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 898) (W := W) (v := 0) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluNo (pc := 899) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 900) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 901) (ns := [0, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 902) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 906) (ns := [(8 * a + 4), 12]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.taken (pc := 907) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.wbar (pc := 918) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := ((695, P) :: (692, 7) :: (14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (420, (pre k G)) :: (422, G) :: (423, it) :: (505, (128 * (it % 2))) :: (506, (adr t.1 (8 * (it % 2) + 213184))) :: (507, (8 * a + 4)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

end
end Lachesis.MoeGemmSecond
