import Kernels.MoeGemm.Walk

/-! # A step of the warp that multiplies

Written by `scripts/walk1.py`. -/

namespace Lachesis.MoeGemm
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {n : Nat} {F : List Entry}

theorem w1_4n (h : Setup k d) {m : Nat} {G it a P W : Nat} {e : Prop} [Decidable e] (hE : ¬e) (he : (if W = ln t then 1 else 0) = 0) (hW : W = Elected k t.1 (wp t)) (ha : a < 7) (hP : P = (7 * it + a) % 2) (hm : m = 6 + 8 * (56 * it + 8 * a + 4) + it)
    (cont : Go k d t n 699 (m + 8) 4 ((14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (422, (pre k G)) :: (424, G) :: (425, it) :: (507, (128 * (it % 2))) :: (508, (adr t.1 (8 * (it % 2) + 213184))) :: (509, (8 * a + 4)) :: (427, 4) :: (426, P) :: cnts k) F) :
    Go k d t (n + 37) 615 m 4 ((14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (422, (pre k G)) :: (424, G) :: (425, it) :: (507, (128 * (it % 2))) :: (508, (adr t.1 (8 * (it % 2) + 213184))) :: (509, (8 * a + 4)) :: (427, 4) :: (426, P) :: cnts k) (step1b e (56 * it + 8 * a + 4) ++ F) := by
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
  refine Go.elect (pc := 628) (W := W) (v := 0) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluNo (pc := 629) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 630) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 631) (ns := [0, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 632) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.wbar (pc := 648) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.alu (pc := 649) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 650) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 651) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 652) (W := W) (v := 0) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluNo (pc := 653) (h.text t) rfl rfl rfl rfl ?_
  refine Go.sel (b' := ((542, W) :: (540, 0) :: (516, (adr t.1 32)) :: (512, 8768) :: (510, 2624) :: (14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (422, (pre k G)) :: (424, G) :: (425, it) :: (507, (128 * (it % 2))) :: (508, (adr t.1 (8 * (it % 2) + 213184))) :: (509, (8 * a + 4)) :: (427, 4) :: (426, P) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 654) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 655) (ns := [0, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 656) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.wbar (pc := 686) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.alu (pc := 687) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 688) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 689) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 690) (W := W) (v := 0) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluNo (pc := 691) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 692) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 693) (ns := [0, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 694) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.wbar (pc := 698) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := ((14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (422, (pre k G)) :: (424, G) :: (425, it) :: (507, (128 * (it % 2))) :: (508, (adr t.1 (8 * (it % 2) + 213184))) :: (509, (8 * a + 4)) :: (427, 4) :: (426, P) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

theorem w1_5n (h : Setup k d) {m : Nat} {G it a P W : Nat} {e : Prop} [Decidable e] (hE : ¬e) (he : (if W = ln t then 1 else 0) = 0) (hW : W = Elected k t.1 (wp t)) (ha : a < 7) (hP : P = (7 * it + a) % 2) (hm : m = 6 + 8 * (56 * it + 8 * a + 5) + it)
    (cont : Go k d t n 769 (m + 8) 4 ((583, P) :: (580, 5) :: (14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (422, (pre k G)) :: (424, G) :: (425, it) :: (507, (128 * (it % 2))) :: (508, (adr t.1 (8 * (it % 2) + 213184))) :: (509, (8 * a + 4)) :: cnts k) F) :
    Go k d t (n + 40) 699 m 4 ((14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (422, (pre k G)) :: (424, G) :: (425, it) :: (507, (128 * (it % 2))) :: (508, (adr t.1 (8 * (it % 2) + 213184))) :: (509, (8 * a + 4)) :: (427, 4) :: (426, P) :: cnts k) (step1b e (56 * it + 8 * a + 5) ++ F) := by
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
  refine Go.elect (pc := 719) (W := W) (v := 0) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluNo (pc := 720) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 721) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wbar (pc := 722) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := ((595, 0) :: (594, 4294967295) :: (590, (adr t.1 40)) :: (586, 9792) :: (584, 3136) :: (583, P) :: (580, 5) :: (14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (422, (pre k G)) :: (424, G) :: (425, it) :: (507, (128 * (it % 2))) :: (508, (adr t.1 (8 * (it % 2) + 213184))) :: (509, (8 * a + 4)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 723) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 724) (W := W) (v := 0) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluNo (pc := 725) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 726) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 727) (ns := [0, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 728) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.wbar (pc := 756) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.alu (pc := 757) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 758) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 759) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 760) (W := W) (v := 0) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluNo (pc := 761) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 762) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 763) (ns := [0, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 764) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.wbar (pc := 768) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := ((583, P) :: (580, 5) :: (14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (422, (pre k G)) :: (424, G) :: (425, it) :: (507, (128 * (it % 2))) :: (508, (adr t.1 (8 * (it % 2) + 213184))) :: (509, (8 * a + 4)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

theorem w1_6n (h : Setup k d) {m : Nat} {G it a P W : Nat} {e : Prop} [Decidable e] (hE : ¬e) (he : (if W = ln t then 1 else 0) = 0) (hW : W = Elected k t.1 (wp t)) (ha : a < 7) (hP : P = (7 * it + a) % 2) (hm : m = 6 + 8 * (56 * it + 8 * a + 6) + it)
    (cont : Go k d t n 839 (m + 8) 4 ((640, P) :: (637, 6) :: (14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (422, (pre k G)) :: (424, G) :: (425, it) :: (507, (128 * (it % 2))) :: (508, (adr t.1 (8 * (it % 2) + 213184))) :: (509, (8 * a + 4)) :: cnts k) F) :
    Go k d t (n + 40) 769 m 4 ((14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (422, (pre k G)) :: (424, G) :: (425, it) :: (507, (128 * (it % 2))) :: (508, (adr t.1 (8 * (it % 2) + 213184))) :: (509, (8 * a + 4)) :: (580, 5) :: (583, P) :: cnts k) (step1b e (56 * it + 8 * a + 6) ++ F) := by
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
  refine Go.elect (pc := 789) (W := W) (v := 0) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluNo (pc := 790) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 791) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wbar (pc := 792) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := ((652, 0) :: (651, 4294967295) :: (647, (adr t.1 48)) :: (643, 10816) :: (641, 3648) :: (640, P) :: (637, 6) :: (14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (422, (pre k G)) :: (424, G) :: (425, it) :: (507, (128 * (it % 2))) :: (508, (adr t.1 (8 * (it % 2) + 213184))) :: (509, (8 * a + 4)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 793) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 794) (W := W) (v := 0) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluNo (pc := 795) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 796) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 797) (ns := [0, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 798) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.wbar (pc := 826) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.alu (pc := 827) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 828) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 829) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 830) (W := W) (v := 0) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluNo (pc := 831) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 832) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 833) (ns := [0, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 834) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.wbar (pc := 838) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := ((640, P) :: (637, 6) :: (14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (422, (pre k G)) :: (424, G) :: (425, it) :: (507, (128 * (it % 2))) :: (508, (adr t.1 (8 * (it % 2) + 213184))) :: (509, (8 * a + 4)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

theorem w1_7nl (h : Setup k d) {m : Nat} {G it a P W : Nat} {e : Prop} [Decidable e] (hE : ¬e) (he : (if W = ln t then 1 else 0) = 0) (hW : W = Elected k t.1 (wp t)) (ha : a = 6) (hP : P = (7 * it + a) % 2) (hm : m = 6 + 8 * (56 * it + 8 * a + 7) + it)
    (cont : Go k d t n 921 (m + 9) 4 ((697, P) :: (694, 7) :: (14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (422, (pre k G)) :: (424, G) :: (425, it) :: (507, (128 * (it % 2))) :: (508, (adr t.1 (8 * (it % 2) + 213184))) :: (509, (8 * a + 4)) :: cnts k) F) :
    Go k d t (n + 50) 839 m 4 ((14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (422, (pre k G)) :: (424, G) :: (425, it) :: (507, (128 * (it % 2))) :: (508, (adr t.1 (8 * (it % 2) + 213184))) :: (509, (8 * a + 4)) :: (637, 6) :: (640, P) :: cnts k) (step1b e (56 * it + 8 * a + 7) ++ F) := by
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
  refine Go.elect (pc := 859) (W := W) (v := 0) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluNo (pc := 860) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 861) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wbar (pc := 862) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := ((709, 0) :: (708, 4294967295) :: (704, (adr t.1 56)) :: (700, 11840) :: (698, 4160) :: (697, P) :: (694, 7) :: (14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (422, (pre k G)) :: (424, G) :: (425, it) :: (507, (128 * (it % 2))) :: (508, (adr t.1 (8 * (it % 2) + 213184))) :: (509, (8 * a + 4)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 863) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 864) (W := W) (v := 0) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluNo (pc := 865) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 866) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 867) (ns := [0, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 868) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.wbar (pc := 896) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.alu (pc := 897) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 898) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 899) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 900) (W := W) (v := 0) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluNo (pc := 901) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 902) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 903) (ns := [0, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 904) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 908) (ns := [(8 * a + 4), 52]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_zero (by omega))) ?_
  refine Go.past (pc := 909) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 910) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 911) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 912) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 913) (W := W) (v := 0) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluNo (pc := 914) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 915) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 916) (ns := [0, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := ((755, 1) :: (697, P) :: (694, 7) :: (14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (422, (pre k G)) :: (424, G) :: (425, it) :: (507, (128 * (it % 2))) :: (508, (adr t.1 (8 * (it % 2) + 213184))) :: (509, (8 * a + 4)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.taken (pc := 917) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.wbar (pc := 920) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := ((697, P) :: (694, 7) :: (14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (422, (pre k G)) :: (424, G) :: (425, it) :: (507, (128 * (it % 2))) :: (508, (adr t.1 (8 * (it % 2) + 213184))) :: (509, (8 * a + 4)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

theorem w1_7n (h : Setup k d) {m : Nat} {G it a P W : Nat} {e : Prop} [Decidable e] (hE : ¬e) (he : (if W = ln t then 1 else 0) = 0) (hW : W = Elected k t.1 (wp t)) (ha : a < 6) (hP : P = (7 * it + a) % 2) (hm : m = 6 + 8 * (56 * it + 8 * a + 7) + it)
    (cont : Go k d t n 921 (m + 8) 4 ((697, P) :: (694, 7) :: (14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (422, (pre k G)) :: (424, G) :: (425, it) :: (507, (128 * (it % 2))) :: (508, (adr t.1 (8 * (it % 2) + 213184))) :: (509, (8 * a + 4)) :: cnts k) F) :
    Go k d t (n + 42) 839 m 4 ((14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (422, (pre k G)) :: (424, G) :: (425, it) :: (507, (128 * (it % 2))) :: (508, (adr t.1 (8 * (it % 2) + 213184))) :: (509, (8 * a + 4)) :: (637, 6) :: (640, P) :: cnts k) (step1b e (56 * it + 8 * a + 7) ++ F) := by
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
  refine Go.elect (pc := 859) (W := W) (v := 0) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluNo (pc := 860) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 861) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wbar (pc := 862) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := ((709, 0) :: (708, 4294967295) :: (704, (adr t.1 56)) :: (700, 11840) :: (698, 4160) :: (697, P) :: (694, 7) :: (14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (422, (pre k G)) :: (424, G) :: (425, it) :: (507, (128 * (it % 2))) :: (508, (adr t.1 (8 * (it % 2) + 213184))) :: (509, (8 * a + 4)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 863) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 864) (W := W) (v := 0) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluNo (pc := 865) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 866) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 867) (ns := [0, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 868) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.wbar (pc := 896) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.alu (pc := 897) (ns := [4294967295]) (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 898) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 899) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 900) (W := W) (v := 0) h rfl he rfl (by first | rfl | omega) rfl rfl hW ?_
  refine Go.aluNo (pc := 901) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 902) (ns := [W]) (w := W) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 903) (ns := [0, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 904) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 908) (ns := [(8 * a + 4), 52]) (w := 1) (h.text t) rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.taken (pc := 909) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.wbar (pc := 920) h rfl rfl (by first | rfl | omega) rfl rfl ?_
  refine Go.sel (b' := ((697, P) :: (694, 7) :: (14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (422, (pre k G)) :: (424, G) :: (425, it) :: (507, (128 * (it % 2))) :: (508, (adr t.1 (8 * (it % 2) + 213184))) :: (509, (8 * a + 4)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

end
end Lachesis.MoeGemm
