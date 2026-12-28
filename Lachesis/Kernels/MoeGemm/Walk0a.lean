import Kernels.MoeGemm.Walk

/-! # The copies of one half round of stages

Written by `scripts/walk0.py`. -/

namespace Lachesis.MoeGemm
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {n : Nat} {F : List Entry}

set_option maxHeartbeats 1000000 in
theorem w0_loop0_0 (h : Setup k d) {i G μ ρ X Y it a P : Nat} (hr : t.1.val % 2 = 0) (ha : a < 7) (hP : P = (7 * it + a) % 2) (hG : Here k i G) (hT : TileAt k i G μ ρ X Y) (hi : i = t.1.val + 148 * it)
    (cont : Go k d t n 495 6 4 ((299, (1024 * a + 896)) :: (298, (14 * G + 2 * a + 1)) :: (148, P) :: (147, 4) :: (0, 0) :: (5, (k.arg 1)) :: (14, 0) :: (127, t.1) :: (131, 4398048608256) :: (135, 4398048870400) :: (139, 4398048083968) :: (143, 4398048346112) :: (145, (pre k G)) :: (149, it) :: (154, G) :: (293, (128 * (ρ % (16 * μ) / 16))) :: (294, Y) :: (296, X) :: (297, (4096 * G + X)) :: cnts k) F) :
    Go k d t (n + 135) 360 6 4 ((0, 0) :: (5, (k.arg 1)) :: (14, 0) :: (127, t.1) :: (131, 4398048608256) :: (135, 4398048870400) :: (139, 4398048083968) :: (143, 4398048346112) :: (147, 0) :: (148, P) :: (145, (pre k G)) :: (149, it) :: (154, G) :: (293, (128 * (ρ % (16 * μ) / 16))) :: (294, Y) :: (296, X) :: (297, (4096 * G + X)) :: (298, (14 * G + 2 * a)) :: (299, (1024 * a + 384)) :: cnts k) (step0 k t.1 (56 * it + 8 * a + 0) ++ (step0 k t.1 (56 * it + 8 * a + 1) ++ (step0 k t.1 (56 * it + 8 * a + 2) ++ (step0 k t.1 (56 * it + 8 * a + 3) ++ F)))) := by
  have hG1 := hG.lt; have hG2 := hT.low; have hG3 := hT.yb; have hG4 := roomM h; have hG5 := hT.eY; have hG6 := h.host.room
  have e0 : (56 * it + 8 * a + 0) % 8 = 0 := by omega
  have e1 : (56 * it + 8 * a + 0) / 8 = 7 * it + a := by omega
  have e2 : (((56 * it + 8 * a + 0) % 4 = 0) = True) := eq_true (by omega)
  have e3 : (56 * it + 8 * a + 1) % 8 = 1 := by omega
  have e4 : (56 * it + 8 * a + 1) / 8 = 7 * it + a := by omega
  have e5 : (((56 * it + 8 * a + 1) % 4 = 0) = False) := eq_false (by omega)
  have e6 : (56 * it + 8 * a + 2) % 8 = 2 := by omega
  have e7 : (56 * it + 8 * a + 2) / 8 = 7 * it + a := by omega
  have e8 : (((56 * it + 8 * a + 2) % 4 = 0) = False) := eq_false (by omega)
  have e9 : (56 * it + 8 * a + 3) % 8 = 3 := by omega
  have e10 : (56 * it + 8 * a + 3) / 8 = 7 * it + a := by omega
  have e11 : (((56 * it + 8 * a + 3) % 4 = 0) = False) := eq_false (by omega)
  simp only [step0, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, List.cons_append, List.nil_append, List.append_assoc, ↓reduceIte]
  refine Go.alu (pc := 360) (ns := [P, 1]) (w := (1 - P)) (h.text t) rfl rfl rfl rfl rfl ((a_flip (by omega) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 361) (ns := [0, 3]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 362) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 363) (ns := [(adr t.1 0), 0]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 364) (ns := [(adr t.1 0), 213120]) (w := (adr t.1 213120)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 365) (ns := [10000000]) (w := 10000000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 366) (o := 213120) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.alu (pc := 367) (ns := [(adr t.1 0), 212992]) (w := (adr t.1 212992)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.wait (pc := 368) (o := 212992) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.fence (pc := 369) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 370) (ns := [(1024 * a + 384), 4294966912]) (w := (1024 * a)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 371) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 372) (ns := [0, 6]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 373) (ns := [Y, 0]) (w := Y) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.fence (pc := 374) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 375) (ns := [(adr t.1 0), 213056]) (w := (adr t.1 213056)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 376) (ns := [0, 504, (adr t.1 0)]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl (sMad (by omega) (by omega)) ?_
  refine Go.alu (pc := 377) (ns := [(adr t.1 0), 204800]) (w := (adr t.1 204800)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 378) (ns := [1152921504606846976]) (w := 1152921504606846976) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.policy (pc := 379) h rfl rfl rfl (by decide) ?_
  refine Go.load (pc := 380) (a := .tokenScales) (o := 204800) (o' := 213056) (c := t.1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (by decide) (Within.cast (within_sfa h hG hT (j := (2 * a)) (by omega)) (by omega) (by omega)) rfl (src_sfa hG hT hi (by omega) (by omega) (by omega)) (by decide) rfl (fun _ => rfl) rfl (by constructor <;> (change _ ; first | decide | omega)) (by unfold smBytes; omega) ?_
  refine Go.alu (pc := 381) (ns := [(adr t.1 0), 208896]) (w := (adr t.1 208896)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.policy (pc := 382) h rfl rfl rfl (by decide) ?_
  refine Go.load (pc := 383) (a := .weightScales) (o := 208896) (o' := 213056) (c := t.1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (by decide) (Within.cast (within_sfb hG hT (j := (2 * a)) (by omega)) (by omega) (by omega)) rfl (src_sfb hG hT hi (by omega) (by omega) (by omega)) (by decide) rfl (fun _ => rfl) rfl (by constructor <;> (change _ ; first | decide | omega)) (by unfold smBytes; omega) ?_
  refine Go.sel (b' := ((316, 1152921504606846976) :: (314, (adr t.1 0)) :: (313, (adr t.1 213056)) :: (312, Y) :: (309, (1024 * a)) :: (307, (adr t.1 212992)) :: (305, 10000000) :: (302, (adr t.1 0)) :: (0, 0) :: (5, (k.arg 1)) :: (14, 0) :: (127, t.1) :: (131, 4398048608256) :: (135, 4398048870400) :: (139, 4398048083968) :: (143, 4398048346112) :: (147, 0) :: (148, P) :: (145, (pre k G)) :: (149, it) :: (154, G) :: (293, (128 * (ρ % (16 * μ) / 16))) :: (294, Y) :: (296, X) :: (297, (4096 * G + X)) :: (298, (14 * G + 2 * a)) :: (299, (1024 * a + 384)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 384) (ns := [1024]) (w := 1024) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.arrive (pc := 385) (c := t.1) (o := 213056) (tx := 1024) h rfl rfl (by first | rfl | omega) (.inl ⟨rfl, rfl⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v319 => ?_
  refine Go.alu (pc := 386) (ns := [0, 7680, (adr t.1 0)]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl (sMad (by omega) (by omega)) ?_
  refine Go.alu (pc := 387) (ns := [(adr t.1 0), 8192]) (w := (adr t.1 8192)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.policy (pc := 388) h rfl rfl rfl (by decide) ?_
  refine Go.load (pc := 389) (a := .tokens) (o := 8192) (o' := 212992) (c := t.1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (by decide) (Within.cast (within_tokens h hG hT (j := (8 * a)) (c := 0) (by omega) (by decide)) (by omega) (by omega)) rfl (src_tokens hG hT hi (by omega) (by omega) (by omega)) (by decide) rfl (fun _ => rfl) rfl (by constructor <;> (change _ ; first | decide | omega)) (by unfold smBytes; omega) ?_
  refine Go.alu (pc := 390) (ns := [0, 13]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 391) (ns := [(adr t.1 0), 0]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 392) (ns := [(adr t.1 0), 73728]) (w := (adr t.1 73728)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.policy (pc := 393) h rfl rfl rfl (by decide) ?_
  refine Go.load (pc := 394) (a := .weights) (o := 73728) (o' := 212992) (c := t.1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (by decide) (Within.cast (within_weights hG hT (j := (8 * a)) (by omega)) (by omega) (by omega)) rfl (src_weights hG hT hi (by omega) (by omega) (by omega)) (by decide) rfl (fun _ => rfl) rfl (by constructor <;> (change _ ; first | decide | omega)) (by unfold smBytes; omega) ?_
  refine Go.alu (pc := 395) (ns := [24576]) (w := 24576) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.arrive (pc := 396) (c := t.1) (o := 212992) (tx := 24576) h rfl rfl (by first | rfl | omega) (.inl ⟨rfl, rfl⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v326 => ?_
  refine Go.alu (pc := 397) (ns := [0, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 398) (ns := [0, 1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 399) (ns := [0, 1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 400) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 401) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 402) (ns := [P, 0]) (w := P) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.alu (pc := 403) (ns := [P, 1]) (w := (1 - P)) (h.text t) rfl rfl rfl rfl rfl ((a_flip (by omega) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 404) (ns := [1, 3]) (w := 8) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 405) (ns := [(adr t.1 0), 8]) (w := (adr t.1 8)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 406) (ns := [(adr t.1 8), 213120]) (w := (adr t.1 213128)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.wait (pc := 407) (o := 213128) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.sel (b' := ((335, (adr t.1 8)) :: (333, (1 - P)) :: (332, P) :: (329, 1) :: (325, 24576) :: (316, 1152921504606846976) :: (305, 10000000) :: (302, (adr t.1 0)) :: (0, 0) :: (5, (k.arg 1)) :: (14, 0) :: (127, t.1) :: (131, 4398048608256) :: (135, 4398048870400) :: (139, 4398048083968) :: (143, 4398048346112) :: (145, (pre k G)) :: (149, it) :: (154, G) :: (293, (128 * (ρ % (16 * μ) / 16))) :: (294, Y) :: (296, X) :: (297, (4096 * G + X)) :: (298, (14 * G + 2 * a)) :: (299, (1024 * a + 384)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 408) (ns := [(adr t.1 8), 212992]) (w := (adr t.1 213000)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.wait (pc := 409) (o := 213000) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.fence (pc := 410) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 411) (ns := [(1024 * a + 384), 4294967040]) (w := (1024 * a + 128)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 412) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 413) (ns := [0, 6]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 414) (ns := [Y, 0]) (w := Y) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 415) (ns := [(adr t.1 8), 213056]) (w := (adr t.1 213064)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 416) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.arrive (pc := 417) (c := t.1) (o := 213064) (tx := 0) h rfl rfl (by first | rfl | omega) (.inl ⟨rfl, rfl⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v346 => ?_
  refine Go.alu (pc := 418) (ns := [1, 8184, (adr t.1 8)]) (w := (adr t.1 8192)) (h.text t) rfl rfl rfl rfl rfl (sMad (by omega) (by omega)) ?_
  refine Go.alu (pc := 419) (ns := [(adr t.1 8192), 8192]) (w := (adr t.1 16384)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.policy (pc := 420) h rfl rfl rfl (by decide) ?_
  refine Go.load (pc := 421) (a := .tokens) (o := 16384) (o' := 213000) (c := t.1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (by decide) (Within.cast (within_tokens h hG hT (j := (8 * a + 1)) (c := 0) (by omega) (by decide)) (by omega) (by omega)) rfl (src_tokens hG hT hi (by omega) (by omega) (by omega)) (by decide) rfl (fun _ => rfl) rfl (by constructor <;> (change _ ; first | decide | omega)) (by unfold smBytes; omega) ?_
  refine Go.alu (pc := 422) (ns := [1, 13]) (w := 8192) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 423) (ns := [(adr t.1 8192), 8192]) (w := (adr t.1 16384)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 424) (ns := [(adr t.1 16384), 73728]) (w := (adr t.1 90112)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.policy (pc := 425) h rfl rfl rfl (by decide) ?_
  refine Go.load (pc := 426) (a := .weights) (o := 90112) (o' := 213000) (c := t.1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (by decide) (Within.cast (within_weights hG hT (j := (8 * a + 1)) (by omega)) (by omega) (by omega)) rfl (src_weights hG hT hi (by omega) (by omega) (by omega)) (by decide) rfl (fun _ => rfl) rfl (by constructor <;> (change _ ; first | decide | omega)) (by unfold smBytes; omega) ?_
  refine Go.arrive (pc := 427) (c := t.1) (o := 213000) (tx := 24576) h rfl rfl (by first | rfl | omega) (.inl ⟨rfl, rfl⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v352 => ?_
  refine Go.alu (pc := 428) (ns := [1, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 429) (ns := [1, 1]) (w := 2) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 430) (ns := [0, 2, 0]) (w := 2) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 431) (ns := [2, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := ((356, 0) :: (355, 2) :: (345, 0) :: (332, P) :: (325, 24576) :: (316, 1152921504606846976) :: (305, 10000000) :: (302, (adr t.1 0)) :: (0, 0) :: (5, (k.arg 1)) :: (14, 0) :: (127, t.1) :: (131, 4398048608256) :: (135, 4398048870400) :: (139, 4398048083968) :: (143, 4398048346112) :: (145, (pre k G)) :: (149, it) :: (154, G) :: (293, (128 * (ρ % (16 * μ) / 16))) :: (294, Y) :: (296, X) :: (297, (4096 * G + X)) :: (298, (14 * G + 2 * a)) :: (299, (1024 * a + 384)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 432) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 433) (ns := [P, 0]) (w := P) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.alu (pc := 434) (ns := [P, 1]) (w := (1 - P)) (h.text t) rfl rfl rfl rfl rfl ((a_flip (by omega) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 435) (ns := [2, 3]) (w := 16) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 436) (ns := [(adr t.1 0), 16]) (w := (adr t.1 16)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 437) (ns := [(adr t.1 16), 213120]) (w := (adr t.1 213136)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.wait (pc := 438) (o := 213136) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.alu (pc := 439) (ns := [(adr t.1 16), 212992]) (w := (adr t.1 213008)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.wait (pc := 440) (o := 213008) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.fence (pc := 441) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 442) (ns := [(1024 * a + 384), 4294967168]) (w := (1024 * a + 256)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 443) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 444) (ns := [0, 6]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 445) (ns := [Y, 0]) (w := Y) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 446) (ns := [(adr t.1 16), 213056]) (w := (adr t.1 213072)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.arrive (pc := 447) (c := t.1) (o := 213072) (tx := 0) h rfl rfl (by first | rfl | omega) (.inl ⟨rfl, rfl⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v371 => ?_
  refine Go.alu (pc := 448) (ns := [2, 8184, (adr t.1 16)]) (w := (adr t.1 16384)) (h.text t) rfl rfl rfl rfl rfl (sMad (by omega) (by omega)) ?_
  refine Go.alu (pc := 449) (ns := [(adr t.1 16384), 8192]) (w := (adr t.1 24576)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.policy (pc := 450) h rfl rfl rfl (by decide) ?_
  refine Go.load (pc := 451) (a := .tokens) (o := 24576) (o' := 213008) (c := t.1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (by decide) (Within.cast (within_tokens h hG hT (j := (8 * a + 2)) (c := 0) (by omega) (by decide)) (by omega) (by omega)) rfl (src_tokens hG hT hi (by omega) (by omega) (by omega)) (by decide) rfl (fun _ => rfl) rfl (by constructor <;> (change _ ; first | decide | omega)) (by unfold smBytes; omega) ?_
  refine Go.alu (pc := 452) (ns := [2, 13]) (w := 16384) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 453) (ns := [(adr t.1 16384), 16384]) (w := (adr t.1 32768)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 454) (ns := [(adr t.1 32768), 73728]) (w := (adr t.1 106496)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.policy (pc := 455) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := ((376, (adr t.1 106496)) :: (366, (1024 * a + 256)) :: (364, (adr t.1 213008)) :: (358, P) :: (355, 2) :: (345, 0) :: (325, 24576) :: (316, 1152921504606846976) :: (305, 10000000) :: (302, (adr t.1 0)) :: (0, 0) :: (5, (k.arg 1)) :: (14, 0) :: (127, t.1) :: (131, 4398048608256) :: (135, 4398048870400) :: (139, 4398048083968) :: (143, 4398048346112) :: (145, (pre k G)) :: (149, it) :: (154, G) :: (293, (128 * (ρ % (16 * μ) / 16))) :: (294, Y) :: (296, X) :: (297, (4096 * G + X)) :: (298, (14 * G + 2 * a)) :: (299, (1024 * a + 384)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.load (pc := 456) (a := .weights) (o := 106496) (o' := 213008) (c := t.1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (by decide) (Within.cast (within_weights hG hT (j := (8 * a + 2)) (by omega)) (by omega) (by omega)) rfl (src_weights hG hT hi (by omega) (by omega) (by omega)) (by decide) rfl (fun _ => rfl) rfl (by constructor <;> (change _ ; first | decide | omega)) (by unfold smBytes; omega) ?_
  refine Go.arrive (pc := 457) (c := t.1) (o := 213008) (tx := 24576) h rfl rfl (by first | rfl | omega) (.inl ⟨rfl, rfl⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v377 => ?_
  refine Go.alu (pc := 458) (ns := [2, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 459) (ns := [2, 1]) (w := 3) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 460) (ns := [0, 3, 0]) (w := 3) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 461) (ns := [3, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 462) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 463) (ns := [P, 0]) (w := P) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.alu (pc := 464) (ns := [P, 1]) (w := (1 - P)) (h.text t) rfl rfl rfl rfl rfl ((a_flip (by omega) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 465) (ns := [3, 3]) (w := 24) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 466) (ns := [(adr t.1 0), 24]) (w := (adr t.1 24)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 467) (ns := [(adr t.1 24), 213120]) (w := (adr t.1 213144)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.wait (pc := 468) (o := 213144) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.alu (pc := 469) (ns := [(adr t.1 24), 212992]) (w := (adr t.1 213016)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.wait (pc := 470) (o := 213016) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.fence (pc := 471) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 472) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 473) (ns := [0, 6]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 474) (ns := [Y, 0]) (w := Y) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 475) (ns := [(adr t.1 24), 213056]) (w := (adr t.1 213080)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.arrive (pc := 476) (c := t.1) (o := 213080) (tx := 0) h rfl rfl (by first | rfl | omega) (.inl ⟨rfl, rfl⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v395 => ?_
  refine Go.alu (pc := 477) (ns := [3, 8184, (adr t.1 24)]) (w := (adr t.1 24576)) (h.text t) rfl rfl rfl rfl rfl (sMad (by omega) (by omega)) ?_
  refine Go.alu (pc := 478) (ns := [(adr t.1 24576), 8192]) (w := (adr t.1 32768)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.policy (pc := 479) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := ((397, (adr t.1 32768)) :: (396, (adr t.1 24576)) :: (393, Y) :: (389, (adr t.1 213016)) :: (383, P) :: (380, 3) :: (325, 24576) :: (316, 1152921504606846976) :: (0, 0) :: (5, (k.arg 1)) :: (14, 0) :: (127, t.1) :: (131, 4398048608256) :: (135, 4398048870400) :: (139, 4398048083968) :: (143, 4398048346112) :: (145, (pre k G)) :: (149, it) :: (154, G) :: (293, (128 * (ρ % (16 * μ) / 16))) :: (294, Y) :: (296, X) :: (297, (4096 * G + X)) :: (298, (14 * G + 2 * a)) :: (299, (1024 * a + 384)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.load (pc := 480) (a := .tokens) (o := 32768) (o' := 213016) (c := t.1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (by decide) (Within.cast (within_tokens h hG hT (j := (8 * a + 3)) (c := 0) (by omega) (by decide)) (by omega) (by omega)) rfl (src_tokens hG hT hi (by omega) (by omega) (by omega)) (by decide) rfl (fun _ => rfl) rfl (by constructor <;> (change _ ; first | decide | omega)) (by unfold smBytes; omega) ?_
  refine Go.alu (pc := 481) (ns := [3, 13]) (w := 24576) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 482) (ns := [(adr t.1 24576), 24576]) (w := (adr t.1 49152)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 483) (ns := [(adr t.1 49152), 73728]) (w := (adr t.1 122880)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.policy (pc := 484) h rfl rfl rfl (by decide) ?_
  refine Go.load (pc := 485) (a := .weights) (o := 122880) (o' := 213016) (c := t.1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (by decide) (Within.cast (within_weights hG hT (j := (8 * a + 3)) (by omega)) (by omega) (by omega)) rfl (src_weights hG hT hi (by omega) (by omega) (by omega)) (by decide) rfl (fun _ => rfl) rfl (by constructor <;> (change _ ; first | decide | omega)) (by unfold smBytes; omega) ?_
  refine Go.arrive (pc := 486) (c := t.1) (o := 213016) (tx := 24576) h rfl rfl (by first | rfl | omega) (.inl ⟨rfl, rfl⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v401 => ?_
  refine Go.alu (pc := 487) (ns := [3, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 488) (ns := [3, 1]) (w := 4) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 489) (ns := [0, 4, 0]) (w := 4) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 490) (ns := [4, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 491) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 492) (ns := [P, 0]) (w := P) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.alu (pc := 493) (ns := [(14 * G + 2 * a), 1]) (w := (14 * G + 2 * a + 1)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 494) (ns := [(1024 * a + 384), 512]) (w := (1024 * a + 896)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.sel (b' := ((299, (1024 * a + 896)) :: (298, (14 * G + 2 * a + 1)) :: (148, P) :: (147, 4) :: (0, 0) :: (5, (k.arg 1)) :: (14, 0) :: (127, t.1) :: (131, 4398048608256) :: (135, 4398048870400) :: (139, 4398048083968) :: (143, 4398048346112) :: (145, (pre k G)) :: (149, it) :: (154, G) :: (293, (128 * (ρ % (16 * μ) / 16))) :: (294, Y) :: (296, X) :: (297, (4096 * G + X)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

set_option maxHeartbeats 1000000 in
theorem w0_loop0_1 (h : Setup k d) {i G μ ρ X Y it a P : Nat} (hr : t.1.val % 2 = 1) (ha : a < 7) (hP : P = (7 * it + a) % 2) (hG : Here k i G) (hT : TileAt k i G μ ρ X Y) (hi : i = t.1.val + 148 * it)
    (cont : Go k d t n 495 6 4 ((299, (1024 * a + 896)) :: (298, (14 * G + 2 * a + 1)) :: (148, P) :: (147, 4) :: (0, 1) :: (5, (k.arg 1)) :: (14, 0) :: (127, t.1) :: (131, 4398048608256) :: (135, 4398048870400) :: (139, 4398048083968) :: (143, 4398048346112) :: (145, (pre k G)) :: (149, it) :: (154, G) :: (293, (128 * (ρ % (16 * μ) / 16))) :: (294, Y) :: (296, X) :: (297, (4096 * G + X)) :: cnts k) F) :
    Go k d t (n + 135) 360 6 4 ((0, 1) :: (5, (k.arg 1)) :: (14, 0) :: (127, t.1) :: (131, 4398048608256) :: (135, 4398048870400) :: (139, 4398048083968) :: (143, 4398048346112) :: (147, 0) :: (148, P) :: (145, (pre k G)) :: (149, it) :: (154, G) :: (293, (128 * (ρ % (16 * μ) / 16))) :: (294, Y) :: (296, X) :: (297, (4096 * G + X)) :: (298, (14 * G + 2 * a)) :: (299, (1024 * a + 384)) :: cnts k) (step0 k t.1 (56 * it + 8 * a + 0) ++ (step0 k t.1 (56 * it + 8 * a + 1) ++ (step0 k t.1 (56 * it + 8 * a + 2) ++ (step0 k t.1 (56 * it + 8 * a + 3) ++ F)))) := by
  have hG1 := hG.lt; have hG2 := hT.low; have hG3 := hT.yb; have hG4 := roomM h; have hG5 := hT.eY; have hG6 := h.host.room
  have e0 : (56 * it + 8 * a + 0) % 8 = 0 := by omega
  have e1 : (56 * it + 8 * a + 0) / 8 = 7 * it + a := by omega
  have e2 : (((56 * it + 8 * a + 0) % 4 = 0) = True) := eq_true (by omega)
  have e3 : (56 * it + 8 * a + 1) % 8 = 1 := by omega
  have e4 : (56 * it + 8 * a + 1) / 8 = 7 * it + a := by omega
  have e5 : (((56 * it + 8 * a + 1) % 4 = 0) = False) := eq_false (by omega)
  have e6 : (56 * it + 8 * a + 2) % 8 = 2 := by omega
  have e7 : (56 * it + 8 * a + 2) / 8 = 7 * it + a := by omega
  have e8 : (((56 * it + 8 * a + 2) % 4 = 0) = False) := eq_false (by omega)
  have e9 : (56 * it + 8 * a + 3) % 8 = 3 := by omega
  have e10 : (56 * it + 8 * a + 3) / 8 = 7 * it + a := by omega
  have e11 : (((56 * it + 8 * a + 3) % 4 = 0) = False) := eq_false (by omega)
  simp only [step0, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, List.cons_append, List.nil_append, List.append_assoc, ↓reduceIte]
  refine Go.alu (pc := 360) (ns := [P, 1]) (w := (1 - P)) (h.text t) rfl rfl rfl rfl rfl ((a_flip (by omega) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 361) (ns := [0, 3]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 362) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 363) (ns := [(adr t.1 0), 0]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 364) (ns := [(adr t.1 0), 213120]) (w := (adr t.1 213120)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 365) (ns := [10000000]) (w := 10000000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 366) (o := 213120) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.alu (pc := 367) (ns := [(adr t.1 0), 212992]) (w := (adr t.1 212992)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.wait (pc := 368) (o := 212992) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.fence (pc := 369) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 370) (ns := [(1024 * a + 384), 4294966912]) (w := (1024 * a)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 371) (ns := [1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 372) (ns := [1, 6]) (w := 64) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 373) (ns := [Y, 64]) (w := (Y + 64)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.fence (pc := 374) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 375) (ns := [(adr t.1 0), 213056]) (w := (adr t.1 213056)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 376) (ns := [0, 504, (adr t.1 0)]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl (sMad (by omega) (by omega)) ?_
  refine Go.alu (pc := 377) (ns := [(adr t.1 0), 204800]) (w := (adr t.1 204800)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 378) (ns := [1152921504606846976]) (w := 1152921504606846976) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.policy (pc := 379) h rfl rfl rfl (by decide) ?_
  refine Go.load (pc := 380) (a := .tokenScales) (o := 204800) (o' := 213056) (c := t.1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (by decide) (Within.cast (within_sfa h hG hT (j := (2 * a)) (by omega)) (by omega) (by omega)) rfl (src_sfa hG hT hi (by omega) (by omega) (by omega)) (by decide) rfl (fun _ => rfl) rfl (by constructor <;> (change _ ; first | decide | omega)) (by unfold smBytes; omega) ?_
  refine Go.alu (pc := 381) (ns := [(adr t.1 0), 208896]) (w := (adr t.1 208896)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.policy (pc := 382) h rfl rfl rfl (by decide) ?_
  refine Go.load (pc := 383) (a := .weightScales) (o := 208896) (o' := 213056) (c := t.1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (by decide) (Within.cast (within_sfb hG hT (j := (2 * a)) (by omega)) (by omega) (by omega)) rfl (src_sfb hG hT hi (by omega) (by omega) (by omega)) (by decide) rfl (fun _ => rfl) rfl (by constructor <;> (change _ ; first | decide | omega)) (by unfold smBytes; omega) ?_
  refine Go.sel (b' := ((316, 1152921504606846976) :: (314, (adr t.1 0)) :: (313, (adr t.1 213056)) :: (312, (Y + 64)) :: (309, (1024 * a)) :: (307, (adr t.1 212992)) :: (305, 10000000) :: (302, (adr t.1 0)) :: (0, 1) :: (5, (k.arg 1)) :: (14, 0) :: (127, t.1) :: (131, 4398048608256) :: (135, 4398048870400) :: (139, 4398048083968) :: (143, 4398048346112) :: (147, 0) :: (148, P) :: (145, (pre k G)) :: (149, it) :: (154, G) :: (293, (128 * (ρ % (16 * μ) / 16))) :: (294, Y) :: (296, X) :: (297, (4096 * G + X)) :: (298, (14 * G + 2 * a)) :: (299, (1024 * a + 384)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 384) (ns := [1024]) (w := 1024) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.arrive (pc := 385) (c := t.1) (o := 213056) (tx := 1024) h rfl rfl (by first | rfl | omega) (.inl ⟨rfl, rfl⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v319 => ?_
  refine Go.alu (pc := 386) (ns := [0, 7680, (adr t.1 0)]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl (sMad (by omega) (by omega)) ?_
  refine Go.alu (pc := 387) (ns := [(adr t.1 0), 8192]) (w := (adr t.1 8192)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.policy (pc := 388) h rfl rfl rfl (by decide) ?_
  refine Go.load (pc := 389) (a := .tokens) (o := 8192) (o' := 212992) (c := t.1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (by decide) (Within.cast (within_tokens h hG hT (j := (8 * a)) (c := 1) (by omega) (by decide)) (by omega) (by omega)) rfl (src_tokens hG hT hi (by omega) (by omega) (by omega)) (by decide) rfl (fun _ => rfl) rfl (by constructor <;> (change _ ; first | decide | omega)) (by unfold smBytes; omega) ?_
  refine Go.alu (pc := 390) (ns := [0, 13]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 391) (ns := [(adr t.1 0), 0]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 392) (ns := [(adr t.1 0), 73728]) (w := (adr t.1 73728)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.policy (pc := 393) h rfl rfl rfl (by decide) ?_
  refine Go.load (pc := 394) (a := .weights) (o := 73728) (o' := 212992) (c := t.1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (by decide) (Within.cast (within_weights hG hT (j := (8 * a)) (by omega)) (by omega) (by omega)) rfl (src_weights hG hT hi (by omega) (by omega) (by omega)) (by decide) rfl (fun _ => rfl) rfl (by constructor <;> (change _ ; first | decide | omega)) (by unfold smBytes; omega) ?_
  refine Go.alu (pc := 395) (ns := [24576]) (w := 24576) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.arrive (pc := 396) (c := t.1) (o := 212992) (tx := 24576) h rfl rfl (by first | rfl | omega) (.inl ⟨rfl, rfl⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v326 => ?_
  refine Go.alu (pc := 397) (ns := [0, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 398) (ns := [0, 1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 399) (ns := [0, 1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 400) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 401) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 402) (ns := [P, 0]) (w := P) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.alu (pc := 403) (ns := [P, 1]) (w := (1 - P)) (h.text t) rfl rfl rfl rfl rfl ((a_flip (by omega) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 404) (ns := [1, 3]) (w := 8) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 405) (ns := [(adr t.1 0), 8]) (w := (adr t.1 8)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 406) (ns := [(adr t.1 8), 213120]) (w := (adr t.1 213128)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.wait (pc := 407) (o := 213128) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.sel (b' := ((335, (adr t.1 8)) :: (333, (1 - P)) :: (332, P) :: (329, 1) :: (325, 24576) :: (316, 1152921504606846976) :: (305, 10000000) :: (302, (adr t.1 0)) :: (0, 1) :: (5, (k.arg 1)) :: (14, 0) :: (127, t.1) :: (131, 4398048608256) :: (135, 4398048870400) :: (139, 4398048083968) :: (143, 4398048346112) :: (145, (pre k G)) :: (149, it) :: (154, G) :: (293, (128 * (ρ % (16 * μ) / 16))) :: (294, Y) :: (296, X) :: (297, (4096 * G + X)) :: (298, (14 * G + 2 * a)) :: (299, (1024 * a + 384)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 408) (ns := [(adr t.1 8), 212992]) (w := (adr t.1 213000)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.wait (pc := 409) (o := 213000) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.fence (pc := 410) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 411) (ns := [(1024 * a + 384), 4294967040]) (w := (1024 * a + 128)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 412) (ns := [1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 413) (ns := [1, 6]) (w := 64) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 414) (ns := [Y, 64]) (w := (Y + 64)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 415) (ns := [(adr t.1 8), 213056]) (w := (adr t.1 213064)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 416) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.arrive (pc := 417) (c := t.1) (o := 213064) (tx := 0) h rfl rfl (by first | rfl | omega) (.inl ⟨rfl, rfl⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v346 => ?_
  refine Go.alu (pc := 418) (ns := [1, 8184, (adr t.1 8)]) (w := (adr t.1 8192)) (h.text t) rfl rfl rfl rfl rfl (sMad (by omega) (by omega)) ?_
  refine Go.alu (pc := 419) (ns := [(adr t.1 8192), 8192]) (w := (adr t.1 16384)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.policy (pc := 420) h rfl rfl rfl (by decide) ?_
  refine Go.load (pc := 421) (a := .tokens) (o := 16384) (o' := 213000) (c := t.1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (by decide) (Within.cast (within_tokens h hG hT (j := (8 * a + 1)) (c := 1) (by omega) (by decide)) (by omega) (by omega)) rfl (src_tokens hG hT hi (by omega) (by omega) (by omega)) (by decide) rfl (fun _ => rfl) rfl (by constructor <;> (change _ ; first | decide | omega)) (by unfold smBytes; omega) ?_
  refine Go.alu (pc := 422) (ns := [1, 13]) (w := 8192) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 423) (ns := [(adr t.1 8192), 8192]) (w := (adr t.1 16384)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 424) (ns := [(adr t.1 16384), 73728]) (w := (adr t.1 90112)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.policy (pc := 425) h rfl rfl rfl (by decide) ?_
  refine Go.load (pc := 426) (a := .weights) (o := 90112) (o' := 213000) (c := t.1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (by decide) (Within.cast (within_weights hG hT (j := (8 * a + 1)) (by omega)) (by omega) (by omega)) rfl (src_weights hG hT hi (by omega) (by omega) (by omega)) (by decide) rfl (fun _ => rfl) rfl (by constructor <;> (change _ ; first | decide | omega)) (by unfold smBytes; omega) ?_
  refine Go.arrive (pc := 427) (c := t.1) (o := 213000) (tx := 24576) h rfl rfl (by first | rfl | omega) (.inl ⟨rfl, rfl⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v352 => ?_
  refine Go.alu (pc := 428) (ns := [1, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 429) (ns := [1, 1]) (w := 2) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 430) (ns := [0, 2, 0]) (w := 2) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 431) (ns := [2, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := ((356, 0) :: (355, 2) :: (345, 0) :: (332, P) :: (325, 24576) :: (316, 1152921504606846976) :: (305, 10000000) :: (302, (adr t.1 0)) :: (0, 1) :: (5, (k.arg 1)) :: (14, 0) :: (127, t.1) :: (131, 4398048608256) :: (135, 4398048870400) :: (139, 4398048083968) :: (143, 4398048346112) :: (145, (pre k G)) :: (149, it) :: (154, G) :: (293, (128 * (ρ % (16 * μ) / 16))) :: (294, Y) :: (296, X) :: (297, (4096 * G + X)) :: (298, (14 * G + 2 * a)) :: (299, (1024 * a + 384)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 432) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 433) (ns := [P, 0]) (w := P) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.alu (pc := 434) (ns := [P, 1]) (w := (1 - P)) (h.text t) rfl rfl rfl rfl rfl ((a_flip (by omega) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 435) (ns := [2, 3]) (w := 16) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 436) (ns := [(adr t.1 0), 16]) (w := (adr t.1 16)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 437) (ns := [(adr t.1 16), 213120]) (w := (adr t.1 213136)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.wait (pc := 438) (o := 213136) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.alu (pc := 439) (ns := [(adr t.1 16), 212992]) (w := (adr t.1 213008)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.wait (pc := 440) (o := 213008) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.fence (pc := 441) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 442) (ns := [(1024 * a + 384), 4294967168]) (w := (1024 * a + 256)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 443) (ns := [1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 444) (ns := [1, 6]) (w := 64) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 445) (ns := [Y, 64]) (w := (Y + 64)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 446) (ns := [(adr t.1 16), 213056]) (w := (adr t.1 213072)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.arrive (pc := 447) (c := t.1) (o := 213072) (tx := 0) h rfl rfl (by first | rfl | omega) (.inl ⟨rfl, rfl⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v371 => ?_
  refine Go.alu (pc := 448) (ns := [2, 8184, (adr t.1 16)]) (w := (adr t.1 16384)) (h.text t) rfl rfl rfl rfl rfl (sMad (by omega) (by omega)) ?_
  refine Go.alu (pc := 449) (ns := [(adr t.1 16384), 8192]) (w := (adr t.1 24576)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.policy (pc := 450) h rfl rfl rfl (by decide) ?_
  refine Go.load (pc := 451) (a := .tokens) (o := 24576) (o' := 213008) (c := t.1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (by decide) (Within.cast (within_tokens h hG hT (j := (8 * a + 2)) (c := 1) (by omega) (by decide)) (by omega) (by omega)) rfl (src_tokens hG hT hi (by omega) (by omega) (by omega)) (by decide) rfl (fun _ => rfl) rfl (by constructor <;> (change _ ; first | decide | omega)) (by unfold smBytes; omega) ?_
  refine Go.alu (pc := 452) (ns := [2, 13]) (w := 16384) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 453) (ns := [(adr t.1 16384), 16384]) (w := (adr t.1 32768)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 454) (ns := [(adr t.1 32768), 73728]) (w := (adr t.1 106496)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.policy (pc := 455) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := ((376, (adr t.1 106496)) :: (366, (1024 * a + 256)) :: (364, (adr t.1 213008)) :: (358, P) :: (355, 2) :: (345, 0) :: (325, 24576) :: (316, 1152921504606846976) :: (305, 10000000) :: (302, (adr t.1 0)) :: (0, 1) :: (5, (k.arg 1)) :: (14, 0) :: (127, t.1) :: (131, 4398048608256) :: (135, 4398048870400) :: (139, 4398048083968) :: (143, 4398048346112) :: (145, (pre k G)) :: (149, it) :: (154, G) :: (293, (128 * (ρ % (16 * μ) / 16))) :: (294, Y) :: (296, X) :: (297, (4096 * G + X)) :: (298, (14 * G + 2 * a)) :: (299, (1024 * a + 384)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.load (pc := 456) (a := .weights) (o := 106496) (o' := 213008) (c := t.1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (by decide) (Within.cast (within_weights hG hT (j := (8 * a + 2)) (by omega)) (by omega) (by omega)) rfl (src_weights hG hT hi (by omega) (by omega) (by omega)) (by decide) rfl (fun _ => rfl) rfl (by constructor <;> (change _ ; first | decide | omega)) (by unfold smBytes; omega) ?_
  refine Go.arrive (pc := 457) (c := t.1) (o := 213008) (tx := 24576) h rfl rfl (by first | rfl | omega) (.inl ⟨rfl, rfl⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v377 => ?_
  refine Go.alu (pc := 458) (ns := [2, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 459) (ns := [2, 1]) (w := 3) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 460) (ns := [0, 3, 0]) (w := 3) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 461) (ns := [3, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 462) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 463) (ns := [P, 0]) (w := P) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.alu (pc := 464) (ns := [P, 1]) (w := (1 - P)) (h.text t) rfl rfl rfl rfl rfl ((a_flip (by omega) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 465) (ns := [3, 3]) (w := 24) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 466) (ns := [(adr t.1 0), 24]) (w := (adr t.1 24)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 467) (ns := [(adr t.1 24), 213120]) (w := (adr t.1 213144)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.wait (pc := 468) (o := 213144) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.alu (pc := 469) (ns := [(adr t.1 24), 212992]) (w := (adr t.1 213016)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.wait (pc := 470) (o := 213016) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.fence (pc := 471) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 472) (ns := [1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 473) (ns := [1, 6]) (w := 64) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 474) (ns := [Y, 64]) (w := (Y + 64)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 475) (ns := [(adr t.1 24), 213056]) (w := (adr t.1 213080)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.arrive (pc := 476) (c := t.1) (o := 213080) (tx := 0) h rfl rfl (by first | rfl | omega) (.inl ⟨rfl, rfl⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v395 => ?_
  refine Go.alu (pc := 477) (ns := [3, 8184, (adr t.1 24)]) (w := (adr t.1 24576)) (h.text t) rfl rfl rfl rfl rfl (sMad (by omega) (by omega)) ?_
  refine Go.alu (pc := 478) (ns := [(adr t.1 24576), 8192]) (w := (adr t.1 32768)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.policy (pc := 479) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := ((397, (adr t.1 32768)) :: (396, (adr t.1 24576)) :: (393, (Y + 64)) :: (389, (adr t.1 213016)) :: (383, P) :: (380, 3) :: (325, 24576) :: (316, 1152921504606846976) :: (0, 1) :: (5, (k.arg 1)) :: (14, 0) :: (127, t.1) :: (131, 4398048608256) :: (135, 4398048870400) :: (139, 4398048083968) :: (143, 4398048346112) :: (145, (pre k G)) :: (149, it) :: (154, G) :: (293, (128 * (ρ % (16 * μ) / 16))) :: (294, Y) :: (296, X) :: (297, (4096 * G + X)) :: (298, (14 * G + 2 * a)) :: (299, (1024 * a + 384)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.load (pc := 480) (a := .tokens) (o := 32768) (o' := 213016) (c := t.1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (by decide) (Within.cast (within_tokens h hG hT (j := (8 * a + 3)) (c := 1) (by omega) (by decide)) (by omega) (by omega)) rfl (src_tokens hG hT hi (by omega) (by omega) (by omega)) (by decide) rfl (fun _ => rfl) rfl (by constructor <;> (change _ ; first | decide | omega)) (by unfold smBytes; omega) ?_
  refine Go.alu (pc := 481) (ns := [3, 13]) (w := 24576) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 482) (ns := [(adr t.1 24576), 24576]) (w := (adr t.1 49152)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 483) (ns := [(adr t.1 49152), 73728]) (w := (adr t.1 122880)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.policy (pc := 484) h rfl rfl rfl (by decide) ?_
  refine Go.load (pc := 485) (a := .weights) (o := 122880) (o' := 213016) (c := t.1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (by decide) (Within.cast (within_weights hG hT (j := (8 * a + 3)) (by omega)) (by omega) (by omega)) rfl (src_weights hG hT hi (by omega) (by omega) (by omega)) (by decide) rfl (fun _ => rfl) rfl (by constructor <;> (change _ ; first | decide | omega)) (by unfold smBytes; omega) ?_
  refine Go.arrive (pc := 486) (c := t.1) (o := 213016) (tx := 24576) h rfl rfl (by first | rfl | omega) (.inl ⟨rfl, rfl⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v401 => ?_
  refine Go.alu (pc := 487) (ns := [3, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 488) (ns := [3, 1]) (w := 4) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 489) (ns := [0, 4, 0]) (w := 4) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 490) (ns := [4, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 491) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 492) (ns := [P, 0]) (w := P) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.alu (pc := 493) (ns := [(14 * G + 2 * a), 1]) (w := (14 * G + 2 * a + 1)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 494) (ns := [(1024 * a + 384), 512]) (w := (1024 * a + 896)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.sel (b' := ((299, (1024 * a + 896)) :: (298, (14 * G + 2 * a + 1)) :: (148, P) :: (147, 4) :: (0, 1) :: (5, (k.arg 1)) :: (14, 0) :: (127, t.1) :: (131, 4398048608256) :: (135, 4398048870400) :: (139, 4398048083968) :: (143, 4398048346112) :: (145, (pre k G)) :: (149, it) :: (154, G) :: (293, (128 * (ρ % (16 * μ) / 16))) :: (294, Y) :: (296, X) :: (297, (4096 * G + X)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

set_option maxHeartbeats 1000000 in
theorem w0_loop4_0 (h : Setup k d) {i G μ ρ X Y it a P : Nat} (hr : t.1.val % 2 = 0) (ha : a < 7) (hP : P = (7 * it + a) % 2) (hG : Here k i G) (hT : TileAt k i G μ ρ X Y) (hi : i = t.1.val + 148 * it)
    (cont : Go k d t n 495 6 4 ((299, (1024 * a + 1408)) :: (298, (14 * G + 2 * a + 2)) :: (148, (1 - P)) :: (147, 0) :: (0, 0) :: (5, (k.arg 1)) :: (14, 0) :: (127, t.1) :: (131, 4398048608256) :: (135, 4398048870400) :: (139, 4398048083968) :: (143, 4398048346112) :: (145, (pre k G)) :: (149, it) :: (154, G) :: (293, (128 * (ρ % (16 * μ) / 16))) :: (294, Y) :: (296, X) :: (297, (4096 * G + X)) :: cnts k) F) :
    Go k d t (n + 135) 360 6 4 ((0, 0) :: (5, (k.arg 1)) :: (14, 0) :: (127, t.1) :: (131, 4398048608256) :: (135, 4398048870400) :: (139, 4398048083968) :: (143, 4398048346112) :: (147, 4) :: (148, P) :: (145, (pre k G)) :: (149, it) :: (154, G) :: (293, (128 * (ρ % (16 * μ) / 16))) :: (294, Y) :: (296, X) :: (297, (4096 * G + X)) :: (298, (14 * G + 2 * a + 1)) :: (299, (1024 * a + 896)) :: cnts k) (step0 k t.1 (56 * it + 8 * a + 4) ++ (step0 k t.1 (56 * it + 8 * a + 5) ++ (step0 k t.1 (56 * it + 8 * a + 6) ++ (step0 k t.1 (56 * it + 8 * a + 7) ++ F)))) := by
  have hG1 := hG.lt; have hG2 := hT.low; have hG3 := hT.yb; have hG4 := roomM h; have hG5 := hT.eY; have hG6 := h.host.room
  have e0 : (56 * it + 8 * a + 4) % 8 = 4 := by omega
  have e1 : (56 * it + 8 * a + 4) / 8 = 7 * it + a := by omega
  have e2 : (((56 * it + 8 * a + 4) % 4 = 0) = True) := eq_true (by omega)
  have e3 : (56 * it + 8 * a + 5) % 8 = 5 := by omega
  have e4 : (56 * it + 8 * a + 5) / 8 = 7 * it + a := by omega
  have e5 : (((56 * it + 8 * a + 5) % 4 = 0) = False) := eq_false (by omega)
  have e6 : (56 * it + 8 * a + 6) % 8 = 6 := by omega
  have e7 : (56 * it + 8 * a + 6) / 8 = 7 * it + a := by omega
  have e8 : (((56 * it + 8 * a + 6) % 4 = 0) = False) := eq_false (by omega)
  have e9 : (56 * it + 8 * a + 7) % 8 = 7 := by omega
  have e10 : (56 * it + 8 * a + 7) / 8 = 7 * it + a := by omega
  have e11 : (((56 * it + 8 * a + 7) % 4 = 0) = False) := eq_false (by omega)
  simp only [step0, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, List.cons_append, List.nil_append, List.append_assoc, ↓reduceIte]
  refine Go.alu (pc := 360) (ns := [P, 1]) (w := (1 - P)) (h.text t) rfl rfl rfl rfl rfl ((a_flip (by omega) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 361) (ns := [4, 3]) (w := 32) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 362) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 363) (ns := [(adr t.1 0), 32]) (w := (adr t.1 32)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 364) (ns := [(adr t.1 32), 213120]) (w := (adr t.1 213152)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 365) (ns := [10000000]) (w := 10000000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 366) (o := 213152) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.alu (pc := 367) (ns := [(adr t.1 32), 212992]) (w := (adr t.1 213024)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.wait (pc := 368) (o := 213024) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.fence (pc := 369) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 370) (ns := [(1024 * a + 896), 4294966912]) (w := (1024 * a + 512)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 371) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 372) (ns := [0, 6]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 373) (ns := [Y, 0]) (w := Y) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.fence (pc := 374) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 375) (ns := [(adr t.1 32), 213056]) (w := (adr t.1 213088)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 376) (ns := [4, 504, (adr t.1 32)]) (w := (adr t.1 2048)) (h.text t) rfl rfl rfl rfl rfl (sMad (by omega) (by omega)) ?_
  refine Go.alu (pc := 377) (ns := [(adr t.1 2048), 204800]) (w := (adr t.1 206848)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 378) (ns := [1152921504606846976]) (w := 1152921504606846976) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.policy (pc := 379) h rfl rfl rfl (by decide) ?_
  refine Go.load (pc := 380) (a := .tokenScales) (o := 206848) (o' := 213088) (c := t.1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (by decide) (Within.cast (within_sfa h hG hT (j := (2 * a + 1)) (by omega)) (by omega) (by omega)) rfl (src_sfa hG hT hi (by omega) (by omega) (by omega)) (by decide) rfl (fun _ => rfl) rfl (by constructor <;> (change _ ; first | decide | omega)) (by unfold smBytes; omega) ?_
  refine Go.alu (pc := 381) (ns := [(adr t.1 2048), 208896]) (w := (adr t.1 210944)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.policy (pc := 382) h rfl rfl rfl (by decide) ?_
  refine Go.load (pc := 383) (a := .weightScales) (o := 210944) (o' := 213088) (c := t.1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (by decide) (Within.cast (within_sfb hG hT (j := (2 * a + 1)) (by omega)) (by omega) (by omega)) rfl (src_sfb hG hT hi (by omega) (by omega) (by omega)) (by decide) rfl (fun _ => rfl) rfl (by constructor <;> (change _ ; first | decide | omega)) (by unfold smBytes; omega) ?_
  refine Go.sel (b' := ((316, 1152921504606846976) :: (314, (adr t.1 2048)) :: (313, (adr t.1 213088)) :: (312, Y) :: (309, (1024 * a + 512)) :: (307, (adr t.1 213024)) :: (305, 10000000) :: (302, (adr t.1 0)) :: (0, 0) :: (5, (k.arg 1)) :: (14, 0) :: (127, t.1) :: (131, 4398048608256) :: (135, 4398048870400) :: (139, 4398048083968) :: (143, 4398048346112) :: (147, 4) :: (148, P) :: (145, (pre k G)) :: (149, it) :: (154, G) :: (293, (128 * (ρ % (16 * μ) / 16))) :: (294, Y) :: (296, X) :: (297, (4096 * G + X)) :: (298, (14 * G + 2 * a + 1)) :: (299, (1024 * a + 896)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 384) (ns := [1024]) (w := 1024) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.arrive (pc := 385) (c := t.1) (o := 213088) (tx := 1024) h rfl rfl (by first | rfl | omega) (.inl ⟨rfl, rfl⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v319 => ?_
  refine Go.alu (pc := 386) (ns := [4, 7680, (adr t.1 2048)]) (w := (adr t.1 32768)) (h.text t) rfl rfl rfl rfl rfl (sMad (by omega) (by omega)) ?_
  refine Go.alu (pc := 387) (ns := [(adr t.1 32768), 8192]) (w := (adr t.1 40960)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.policy (pc := 388) h rfl rfl rfl (by decide) ?_
  refine Go.load (pc := 389) (a := .tokens) (o := 40960) (o' := 213024) (c := t.1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (by decide) (Within.cast (within_tokens h hG hT (j := (8 * a + 4)) (c := 0) (by omega) (by decide)) (by omega) (by omega)) rfl (src_tokens hG hT hi (by omega) (by omega) (by omega)) (by decide) rfl (fun _ => rfl) rfl (by constructor <;> (change _ ; first | decide | omega)) (by unfold smBytes; omega) ?_
  refine Go.alu (pc := 390) (ns := [4, 13]) (w := 32768) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 391) (ns := [(adr t.1 32768), 32768]) (w := (adr t.1 65536)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 392) (ns := [(adr t.1 65536), 73728]) (w := (adr t.1 139264)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.policy (pc := 393) h rfl rfl rfl (by decide) ?_
  refine Go.load (pc := 394) (a := .weights) (o := 139264) (o' := 213024) (c := t.1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (by decide) (Within.cast (within_weights hG hT (j := (8 * a + 4)) (by omega)) (by omega) (by omega)) rfl (src_weights hG hT hi (by omega) (by omega) (by omega)) (by decide) rfl (fun _ => rfl) rfl (by constructor <;> (change _ ; first | decide | omega)) (by unfold smBytes; omega) ?_
  refine Go.alu (pc := 395) (ns := [24576]) (w := 24576) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.arrive (pc := 396) (c := t.1) (o := 213024) (tx := 24576) h rfl rfl (by first | rfl | omega) (.inl ⟨rfl, rfl⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v326 => ?_
  refine Go.alu (pc := 397) (ns := [4, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 398) (ns := [4, 1]) (w := 5) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 399) (ns := [0, 5, 0]) (w := 5) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 400) (ns := [5, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 401) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 402) (ns := [P, 0]) (w := P) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.alu (pc := 403) (ns := [P, 1]) (w := (1 - P)) (h.text t) rfl rfl rfl rfl rfl ((a_flip (by omega) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 404) (ns := [5, 3]) (w := 40) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 405) (ns := [(adr t.1 0), 40]) (w := (adr t.1 40)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 406) (ns := [(adr t.1 40), 213120]) (w := (adr t.1 213160)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.wait (pc := 407) (o := 213160) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.sel (b' := ((335, (adr t.1 40)) :: (333, (1 - P)) :: (332, P) :: (329, 5) :: (325, 24576) :: (316, 1152921504606846976) :: (305, 10000000) :: (302, (adr t.1 0)) :: (0, 0) :: (5, (k.arg 1)) :: (14, 0) :: (127, t.1) :: (131, 4398048608256) :: (135, 4398048870400) :: (139, 4398048083968) :: (143, 4398048346112) :: (145, (pre k G)) :: (149, it) :: (154, G) :: (293, (128 * (ρ % (16 * μ) / 16))) :: (294, Y) :: (296, X) :: (297, (4096 * G + X)) :: (298, (14 * G + 2 * a + 1)) :: (299, (1024 * a + 896)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 408) (ns := [(adr t.1 40), 212992]) (w := (adr t.1 213032)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.wait (pc := 409) (o := 213032) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.fence (pc := 410) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 411) (ns := [(1024 * a + 896), 4294967040]) (w := (1024 * a + 640)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 412) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 413) (ns := [0, 6]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 414) (ns := [Y, 0]) (w := Y) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 415) (ns := [(adr t.1 40), 213056]) (w := (adr t.1 213096)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 416) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.arrive (pc := 417) (c := t.1) (o := 213096) (tx := 0) h rfl rfl (by first | rfl | omega) (.inl ⟨rfl, rfl⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v346 => ?_
  refine Go.alu (pc := 418) (ns := [5, 8184, (adr t.1 40)]) (w := (adr t.1 40960)) (h.text t) rfl rfl rfl rfl rfl (sMad (by omega) (by omega)) ?_
  refine Go.alu (pc := 419) (ns := [(adr t.1 40960), 8192]) (w := (adr t.1 49152)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.policy (pc := 420) h rfl rfl rfl (by decide) ?_
  refine Go.load (pc := 421) (a := .tokens) (o := 49152) (o' := 213032) (c := t.1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (by decide) (Within.cast (within_tokens h hG hT (j := (8 * a + 5)) (c := 0) (by omega) (by decide)) (by omega) (by omega)) rfl (src_tokens hG hT hi (by omega) (by omega) (by omega)) (by decide) rfl (fun _ => rfl) rfl (by constructor <;> (change _ ; first | decide | omega)) (by unfold smBytes; omega) ?_
  refine Go.alu (pc := 422) (ns := [5, 13]) (w := 40960) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 423) (ns := [(adr t.1 40960), 40960]) (w := (adr t.1 81920)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 424) (ns := [(adr t.1 81920), 73728]) (w := (adr t.1 155648)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.policy (pc := 425) h rfl rfl rfl (by decide) ?_
  refine Go.load (pc := 426) (a := .weights) (o := 155648) (o' := 213032) (c := t.1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (by decide) (Within.cast (within_weights hG hT (j := (8 * a + 5)) (by omega)) (by omega) (by omega)) rfl (src_weights hG hT hi (by omega) (by omega) (by omega)) (by decide) rfl (fun _ => rfl) rfl (by constructor <;> (change _ ; first | decide | omega)) (by unfold smBytes; omega) ?_
  refine Go.arrive (pc := 427) (c := t.1) (o := 213032) (tx := 24576) h rfl rfl (by first | rfl | omega) (.inl ⟨rfl, rfl⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v352 => ?_
  refine Go.alu (pc := 428) (ns := [5, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 429) (ns := [5, 1]) (w := 6) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 430) (ns := [0, 6, 0]) (w := 6) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 431) (ns := [6, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := ((356, 0) :: (355, 6) :: (345, 0) :: (332, P) :: (325, 24576) :: (316, 1152921504606846976) :: (305, 10000000) :: (302, (adr t.1 0)) :: (0, 0) :: (5, (k.arg 1)) :: (14, 0) :: (127, t.1) :: (131, 4398048608256) :: (135, 4398048870400) :: (139, 4398048083968) :: (143, 4398048346112) :: (145, (pre k G)) :: (149, it) :: (154, G) :: (293, (128 * (ρ % (16 * μ) / 16))) :: (294, Y) :: (296, X) :: (297, (4096 * G + X)) :: (298, (14 * G + 2 * a + 1)) :: (299, (1024 * a + 896)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 432) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 433) (ns := [P, 0]) (w := P) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.alu (pc := 434) (ns := [P, 1]) (w := (1 - P)) (h.text t) rfl rfl rfl rfl rfl ((a_flip (by omega) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 435) (ns := [6, 3]) (w := 48) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 436) (ns := [(adr t.1 0), 48]) (w := (adr t.1 48)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 437) (ns := [(adr t.1 48), 213120]) (w := (adr t.1 213168)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.wait (pc := 438) (o := 213168) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.alu (pc := 439) (ns := [(adr t.1 48), 212992]) (w := (adr t.1 213040)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.wait (pc := 440) (o := 213040) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.fence (pc := 441) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 442) (ns := [(1024 * a + 896), 4294967168]) (w := (1024 * a + 768)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 443) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 444) (ns := [0, 6]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 445) (ns := [Y, 0]) (w := Y) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 446) (ns := [(adr t.1 48), 213056]) (w := (adr t.1 213104)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.arrive (pc := 447) (c := t.1) (o := 213104) (tx := 0) h rfl rfl (by first | rfl | omega) (.inl ⟨rfl, rfl⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v371 => ?_
  refine Go.alu (pc := 448) (ns := [6, 8184, (adr t.1 48)]) (w := (adr t.1 49152)) (h.text t) rfl rfl rfl rfl rfl (sMad (by omega) (by omega)) ?_
  refine Go.alu (pc := 449) (ns := [(adr t.1 49152), 8192]) (w := (adr t.1 57344)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.policy (pc := 450) h rfl rfl rfl (by decide) ?_
  refine Go.load (pc := 451) (a := .tokens) (o := 57344) (o' := 213040) (c := t.1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (by decide) (Within.cast (within_tokens h hG hT (j := (8 * a + 6)) (c := 0) (by omega) (by decide)) (by omega) (by omega)) rfl (src_tokens hG hT hi (by omega) (by omega) (by omega)) (by decide) rfl (fun _ => rfl) rfl (by constructor <;> (change _ ; first | decide | omega)) (by unfold smBytes; omega) ?_
  refine Go.alu (pc := 452) (ns := [6, 13]) (w := 49152) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 453) (ns := [(adr t.1 49152), 49152]) (w := (adr t.1 98304)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 454) (ns := [(adr t.1 98304), 73728]) (w := (adr t.1 172032)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.policy (pc := 455) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := ((376, (adr t.1 172032)) :: (366, (1024 * a + 768)) :: (364, (adr t.1 213040)) :: (358, P) :: (355, 6) :: (345, 0) :: (325, 24576) :: (316, 1152921504606846976) :: (305, 10000000) :: (302, (adr t.1 0)) :: (0, 0) :: (5, (k.arg 1)) :: (14, 0) :: (127, t.1) :: (131, 4398048608256) :: (135, 4398048870400) :: (139, 4398048083968) :: (143, 4398048346112) :: (145, (pre k G)) :: (149, it) :: (154, G) :: (293, (128 * (ρ % (16 * μ) / 16))) :: (294, Y) :: (296, X) :: (297, (4096 * G + X)) :: (298, (14 * G + 2 * a + 1)) :: (299, (1024 * a + 896)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.load (pc := 456) (a := .weights) (o := 172032) (o' := 213040) (c := t.1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (by decide) (Within.cast (within_weights hG hT (j := (8 * a + 6)) (by omega)) (by omega) (by omega)) rfl (src_weights hG hT hi (by omega) (by omega) (by omega)) (by decide) rfl (fun _ => rfl) rfl (by constructor <;> (change _ ; first | decide | omega)) (by unfold smBytes; omega) ?_
  refine Go.arrive (pc := 457) (c := t.1) (o := 213040) (tx := 24576) h rfl rfl (by first | rfl | omega) (.inl ⟨rfl, rfl⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v377 => ?_
  refine Go.alu (pc := 458) (ns := [6, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 459) (ns := [6, 1]) (w := 7) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 460) (ns := [0, 7, 0]) (w := 7) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 461) (ns := [7, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 462) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 463) (ns := [P, 0]) (w := P) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.alu (pc := 464) (ns := [P, 1]) (w := (1 - P)) (h.text t) rfl rfl rfl rfl rfl ((a_flip (by omega) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 465) (ns := [7, 3]) (w := 56) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 466) (ns := [(adr t.1 0), 56]) (w := (adr t.1 56)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 467) (ns := [(adr t.1 56), 213120]) (w := (adr t.1 213176)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.wait (pc := 468) (o := 213176) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.alu (pc := 469) (ns := [(adr t.1 56), 212992]) (w := (adr t.1 213048)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.wait (pc := 470) (o := 213048) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.fence (pc := 471) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 472) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 473) (ns := [0, 6]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 474) (ns := [Y, 0]) (w := Y) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 475) (ns := [(adr t.1 56), 213056]) (w := (adr t.1 213112)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.arrive (pc := 476) (c := t.1) (o := 213112) (tx := 0) h rfl rfl (by first | rfl | omega) (.inl ⟨rfl, rfl⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v395 => ?_
  refine Go.alu (pc := 477) (ns := [7, 8184, (adr t.1 56)]) (w := (adr t.1 57344)) (h.text t) rfl rfl rfl rfl rfl (sMad (by omega) (by omega)) ?_
  refine Go.alu (pc := 478) (ns := [(adr t.1 57344), 8192]) (w := (adr t.1 65536)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.policy (pc := 479) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := ((397, (adr t.1 65536)) :: (396, (adr t.1 57344)) :: (393, Y) :: (389, (adr t.1 213048)) :: (383, P) :: (380, 7) :: (325, 24576) :: (316, 1152921504606846976) :: (0, 0) :: (5, (k.arg 1)) :: (14, 0) :: (127, t.1) :: (131, 4398048608256) :: (135, 4398048870400) :: (139, 4398048083968) :: (143, 4398048346112) :: (145, (pre k G)) :: (149, it) :: (154, G) :: (293, (128 * (ρ % (16 * μ) / 16))) :: (294, Y) :: (296, X) :: (297, (4096 * G + X)) :: (298, (14 * G + 2 * a + 1)) :: (299, (1024 * a + 896)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.load (pc := 480) (a := .tokens) (o := 65536) (o' := 213048) (c := t.1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (by decide) (Within.cast (within_tokens h hG hT (j := (8 * a + 7)) (c := 0) (by omega) (by decide)) (by omega) (by omega)) rfl (src_tokens hG hT hi (by omega) (by omega) (by omega)) (by decide) rfl (fun _ => rfl) rfl (by constructor <;> (change _ ; first | decide | omega)) (by unfold smBytes; omega) ?_
  refine Go.alu (pc := 481) (ns := [7, 13]) (w := 57344) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 482) (ns := [(adr t.1 57344), 57344]) (w := (adr t.1 114688)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 483) (ns := [(adr t.1 114688), 73728]) (w := (adr t.1 188416)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.policy (pc := 484) h rfl rfl rfl (by decide) ?_
  refine Go.load (pc := 485) (a := .weights) (o := 188416) (o' := 213048) (c := t.1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (by decide) (Within.cast (within_weights hG hT (j := (8 * a + 7)) (by omega)) (by omega) (by omega)) rfl (src_weights hG hT hi (by omega) (by omega) (by omega)) (by decide) rfl (fun _ => rfl) rfl (by constructor <;> (change _ ; first | decide | omega)) (by unfold smBytes; omega) ?_
  refine Go.arrive (pc := 486) (c := t.1) (o := 213048) (tx := 24576) h rfl rfl (by first | rfl | omega) (.inl ⟨rfl, rfl⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v401 => ?_
  refine Go.alu (pc := 487) (ns := [7, 7]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 488) (ns := [7, 1]) (w := 8) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 489) (ns := [0, 8, 1]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 490) (ns := [0, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 491) (ns := [1, 0, 1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 492) (ns := [P, 1]) (w := (1 - P)) (h.text t) rfl rfl rfl rfl rfl ((a_flip (by omega) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 493) (ns := [(14 * G + 2 * a + 1), 1]) (w := (14 * G + 2 * a + 2)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 494) (ns := [(1024 * a + 896), 512]) (w := (1024 * a + 1408)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.sel (b' := ((299, (1024 * a + 1408)) :: (298, (14 * G + 2 * a + 2)) :: (148, (1 - P)) :: (147, 0) :: (0, 0) :: (5, (k.arg 1)) :: (14, 0) :: (127, t.1) :: (131, 4398048608256) :: (135, 4398048870400) :: (139, 4398048083968) :: (143, 4398048346112) :: (145, (pre k G)) :: (149, it) :: (154, G) :: (293, (128 * (ρ % (16 * μ) / 16))) :: (294, Y) :: (296, X) :: (297, (4096 * G + X)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

set_option maxHeartbeats 1000000 in
theorem w0_loop4_1 (h : Setup k d) {i G μ ρ X Y it a P : Nat} (hr : t.1.val % 2 = 1) (ha : a < 7) (hP : P = (7 * it + a) % 2) (hG : Here k i G) (hT : TileAt k i G μ ρ X Y) (hi : i = t.1.val + 148 * it)
    (cont : Go k d t n 495 6 4 ((299, (1024 * a + 1408)) :: (298, (14 * G + 2 * a + 2)) :: (148, (1 - P)) :: (147, 0) :: (0, 1) :: (5, (k.arg 1)) :: (14, 0) :: (127, t.1) :: (131, 4398048608256) :: (135, 4398048870400) :: (139, 4398048083968) :: (143, 4398048346112) :: (145, (pre k G)) :: (149, it) :: (154, G) :: (293, (128 * (ρ % (16 * μ) / 16))) :: (294, Y) :: (296, X) :: (297, (4096 * G + X)) :: cnts k) F) :
    Go k d t (n + 135) 360 6 4 ((0, 1) :: (5, (k.arg 1)) :: (14, 0) :: (127, t.1) :: (131, 4398048608256) :: (135, 4398048870400) :: (139, 4398048083968) :: (143, 4398048346112) :: (147, 4) :: (148, P) :: (145, (pre k G)) :: (149, it) :: (154, G) :: (293, (128 * (ρ % (16 * μ) / 16))) :: (294, Y) :: (296, X) :: (297, (4096 * G + X)) :: (298, (14 * G + 2 * a + 1)) :: (299, (1024 * a + 896)) :: cnts k) (step0 k t.1 (56 * it + 8 * a + 4) ++ (step0 k t.1 (56 * it + 8 * a + 5) ++ (step0 k t.1 (56 * it + 8 * a + 6) ++ (step0 k t.1 (56 * it + 8 * a + 7) ++ F)))) := by
  have hG1 := hG.lt; have hG2 := hT.low; have hG3 := hT.yb; have hG4 := roomM h; have hG5 := hT.eY; have hG6 := h.host.room
  have e0 : (56 * it + 8 * a + 4) % 8 = 4 := by omega
  have e1 : (56 * it + 8 * a + 4) / 8 = 7 * it + a := by omega
  have e2 : (((56 * it + 8 * a + 4) % 4 = 0) = True) := eq_true (by omega)
  have e3 : (56 * it + 8 * a + 5) % 8 = 5 := by omega
  have e4 : (56 * it + 8 * a + 5) / 8 = 7 * it + a := by omega
  have e5 : (((56 * it + 8 * a + 5) % 4 = 0) = False) := eq_false (by omega)
  have e6 : (56 * it + 8 * a + 6) % 8 = 6 := by omega
  have e7 : (56 * it + 8 * a + 6) / 8 = 7 * it + a := by omega
  have e8 : (((56 * it + 8 * a + 6) % 4 = 0) = False) := eq_false (by omega)
  have e9 : (56 * it + 8 * a + 7) % 8 = 7 := by omega
  have e10 : (56 * it + 8 * a + 7) / 8 = 7 * it + a := by omega
  have e11 : (((56 * it + 8 * a + 7) % 4 = 0) = False) := eq_false (by omega)
  simp only [step0, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, List.cons_append, List.nil_append, List.append_assoc, ↓reduceIte]
  refine Go.alu (pc := 360) (ns := [P, 1]) (w := (1 - P)) (h.text t) rfl rfl rfl rfl rfl ((a_flip (by omega) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 361) (ns := [4, 3]) (w := 32) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 362) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 363) (ns := [(adr t.1 0), 32]) (w := (adr t.1 32)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 364) (ns := [(adr t.1 32), 213120]) (w := (adr t.1 213152)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 365) (ns := [10000000]) (w := 10000000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 366) (o := 213152) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.alu (pc := 367) (ns := [(adr t.1 32), 212992]) (w := (adr t.1 213024)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.wait (pc := 368) (o := 213024) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.fence (pc := 369) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 370) (ns := [(1024 * a + 896), 4294966912]) (w := (1024 * a + 512)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 371) (ns := [1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 372) (ns := [1, 6]) (w := 64) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 373) (ns := [Y, 64]) (w := (Y + 64)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.fence (pc := 374) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 375) (ns := [(adr t.1 32), 213056]) (w := (adr t.1 213088)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 376) (ns := [4, 504, (adr t.1 32)]) (w := (adr t.1 2048)) (h.text t) rfl rfl rfl rfl rfl (sMad (by omega) (by omega)) ?_
  refine Go.alu (pc := 377) (ns := [(adr t.1 2048), 204800]) (w := (adr t.1 206848)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 378) (ns := [1152921504606846976]) (w := 1152921504606846976) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.policy (pc := 379) h rfl rfl rfl (by decide) ?_
  refine Go.load (pc := 380) (a := .tokenScales) (o := 206848) (o' := 213088) (c := t.1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (by decide) (Within.cast (within_sfa h hG hT (j := (2 * a + 1)) (by omega)) (by omega) (by omega)) rfl (src_sfa hG hT hi (by omega) (by omega) (by omega)) (by decide) rfl (fun _ => rfl) rfl (by constructor <;> (change _ ; first | decide | omega)) (by unfold smBytes; omega) ?_
  refine Go.alu (pc := 381) (ns := [(adr t.1 2048), 208896]) (w := (adr t.1 210944)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.policy (pc := 382) h rfl rfl rfl (by decide) ?_
  refine Go.load (pc := 383) (a := .weightScales) (o := 210944) (o' := 213088) (c := t.1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (by decide) (Within.cast (within_sfb hG hT (j := (2 * a + 1)) (by omega)) (by omega) (by omega)) rfl (src_sfb hG hT hi (by omega) (by omega) (by omega)) (by decide) rfl (fun _ => rfl) rfl (by constructor <;> (change _ ; first | decide | omega)) (by unfold smBytes; omega) ?_
  refine Go.sel (b' := ((316, 1152921504606846976) :: (314, (adr t.1 2048)) :: (313, (adr t.1 213088)) :: (312, (Y + 64)) :: (309, (1024 * a + 512)) :: (307, (adr t.1 213024)) :: (305, 10000000) :: (302, (adr t.1 0)) :: (0, 1) :: (5, (k.arg 1)) :: (14, 0) :: (127, t.1) :: (131, 4398048608256) :: (135, 4398048870400) :: (139, 4398048083968) :: (143, 4398048346112) :: (147, 4) :: (148, P) :: (145, (pre k G)) :: (149, it) :: (154, G) :: (293, (128 * (ρ % (16 * μ) / 16))) :: (294, Y) :: (296, X) :: (297, (4096 * G + X)) :: (298, (14 * G + 2 * a + 1)) :: (299, (1024 * a + 896)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 384) (ns := [1024]) (w := 1024) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.arrive (pc := 385) (c := t.1) (o := 213088) (tx := 1024) h rfl rfl (by first | rfl | omega) (.inl ⟨rfl, rfl⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v319 => ?_
  refine Go.alu (pc := 386) (ns := [4, 7680, (adr t.1 2048)]) (w := (adr t.1 32768)) (h.text t) rfl rfl rfl rfl rfl (sMad (by omega) (by omega)) ?_
  refine Go.alu (pc := 387) (ns := [(adr t.1 32768), 8192]) (w := (adr t.1 40960)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.policy (pc := 388) h rfl rfl rfl (by decide) ?_
  refine Go.load (pc := 389) (a := .tokens) (o := 40960) (o' := 213024) (c := t.1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (by decide) (Within.cast (within_tokens h hG hT (j := (8 * a + 4)) (c := 1) (by omega) (by decide)) (by omega) (by omega)) rfl (src_tokens hG hT hi (by omega) (by omega) (by omega)) (by decide) rfl (fun _ => rfl) rfl (by constructor <;> (change _ ; first | decide | omega)) (by unfold smBytes; omega) ?_
  refine Go.alu (pc := 390) (ns := [4, 13]) (w := 32768) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 391) (ns := [(adr t.1 32768), 32768]) (w := (adr t.1 65536)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 392) (ns := [(adr t.1 65536), 73728]) (w := (adr t.1 139264)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.policy (pc := 393) h rfl rfl rfl (by decide) ?_
  refine Go.load (pc := 394) (a := .weights) (o := 139264) (o' := 213024) (c := t.1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (by decide) (Within.cast (within_weights hG hT (j := (8 * a + 4)) (by omega)) (by omega) (by omega)) rfl (src_weights hG hT hi (by omega) (by omega) (by omega)) (by decide) rfl (fun _ => rfl) rfl (by constructor <;> (change _ ; first | decide | omega)) (by unfold smBytes; omega) ?_
  refine Go.alu (pc := 395) (ns := [24576]) (w := 24576) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.arrive (pc := 396) (c := t.1) (o := 213024) (tx := 24576) h rfl rfl (by first | rfl | omega) (.inl ⟨rfl, rfl⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v326 => ?_
  refine Go.alu (pc := 397) (ns := [4, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 398) (ns := [4, 1]) (w := 5) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 399) (ns := [0, 5, 0]) (w := 5) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 400) (ns := [5, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 401) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 402) (ns := [P, 0]) (w := P) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.alu (pc := 403) (ns := [P, 1]) (w := (1 - P)) (h.text t) rfl rfl rfl rfl rfl ((a_flip (by omega) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 404) (ns := [5, 3]) (w := 40) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 405) (ns := [(adr t.1 0), 40]) (w := (adr t.1 40)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 406) (ns := [(adr t.1 40), 213120]) (w := (adr t.1 213160)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.wait (pc := 407) (o := 213160) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.sel (b' := ((335, (adr t.1 40)) :: (333, (1 - P)) :: (332, P) :: (329, 5) :: (325, 24576) :: (316, 1152921504606846976) :: (305, 10000000) :: (302, (adr t.1 0)) :: (0, 1) :: (5, (k.arg 1)) :: (14, 0) :: (127, t.1) :: (131, 4398048608256) :: (135, 4398048870400) :: (139, 4398048083968) :: (143, 4398048346112) :: (145, (pre k G)) :: (149, it) :: (154, G) :: (293, (128 * (ρ % (16 * μ) / 16))) :: (294, Y) :: (296, X) :: (297, (4096 * G + X)) :: (298, (14 * G + 2 * a + 1)) :: (299, (1024 * a + 896)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 408) (ns := [(adr t.1 40), 212992]) (w := (adr t.1 213032)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.wait (pc := 409) (o := 213032) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.fence (pc := 410) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 411) (ns := [(1024 * a + 896), 4294967040]) (w := (1024 * a + 640)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 412) (ns := [1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 413) (ns := [1, 6]) (w := 64) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 414) (ns := [Y, 64]) (w := (Y + 64)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 415) (ns := [(adr t.1 40), 213056]) (w := (adr t.1 213096)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 416) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.arrive (pc := 417) (c := t.1) (o := 213096) (tx := 0) h rfl rfl (by first | rfl | omega) (.inl ⟨rfl, rfl⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v346 => ?_
  refine Go.alu (pc := 418) (ns := [5, 8184, (adr t.1 40)]) (w := (adr t.1 40960)) (h.text t) rfl rfl rfl rfl rfl (sMad (by omega) (by omega)) ?_
  refine Go.alu (pc := 419) (ns := [(adr t.1 40960), 8192]) (w := (adr t.1 49152)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.policy (pc := 420) h rfl rfl rfl (by decide) ?_
  refine Go.load (pc := 421) (a := .tokens) (o := 49152) (o' := 213032) (c := t.1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (by decide) (Within.cast (within_tokens h hG hT (j := (8 * a + 5)) (c := 1) (by omega) (by decide)) (by omega) (by omega)) rfl (src_tokens hG hT hi (by omega) (by omega) (by omega)) (by decide) rfl (fun _ => rfl) rfl (by constructor <;> (change _ ; first | decide | omega)) (by unfold smBytes; omega) ?_
  refine Go.alu (pc := 422) (ns := [5, 13]) (w := 40960) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 423) (ns := [(adr t.1 40960), 40960]) (w := (adr t.1 81920)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 424) (ns := [(adr t.1 81920), 73728]) (w := (adr t.1 155648)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.policy (pc := 425) h rfl rfl rfl (by decide) ?_
  refine Go.load (pc := 426) (a := .weights) (o := 155648) (o' := 213032) (c := t.1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (by decide) (Within.cast (within_weights hG hT (j := (8 * a + 5)) (by omega)) (by omega) (by omega)) rfl (src_weights hG hT hi (by omega) (by omega) (by omega)) (by decide) rfl (fun _ => rfl) rfl (by constructor <;> (change _ ; first | decide | omega)) (by unfold smBytes; omega) ?_
  refine Go.arrive (pc := 427) (c := t.1) (o := 213032) (tx := 24576) h rfl rfl (by first | rfl | omega) (.inl ⟨rfl, rfl⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v352 => ?_
  refine Go.alu (pc := 428) (ns := [5, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 429) (ns := [5, 1]) (w := 6) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 430) (ns := [0, 6, 0]) (w := 6) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 431) (ns := [6, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := ((356, 0) :: (355, 6) :: (345, 0) :: (332, P) :: (325, 24576) :: (316, 1152921504606846976) :: (305, 10000000) :: (302, (adr t.1 0)) :: (0, 1) :: (5, (k.arg 1)) :: (14, 0) :: (127, t.1) :: (131, 4398048608256) :: (135, 4398048870400) :: (139, 4398048083968) :: (143, 4398048346112) :: (145, (pre k G)) :: (149, it) :: (154, G) :: (293, (128 * (ρ % (16 * μ) / 16))) :: (294, Y) :: (296, X) :: (297, (4096 * G + X)) :: (298, (14 * G + 2 * a + 1)) :: (299, (1024 * a + 896)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.alu (pc := 432) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 433) (ns := [P, 0]) (w := P) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.alu (pc := 434) (ns := [P, 1]) (w := (1 - P)) (h.text t) rfl rfl rfl rfl rfl ((a_flip (by omega) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 435) (ns := [6, 3]) (w := 48) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 436) (ns := [(adr t.1 0), 48]) (w := (adr t.1 48)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 437) (ns := [(adr t.1 48), 213120]) (w := (adr t.1 213168)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.wait (pc := 438) (o := 213168) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.alu (pc := 439) (ns := [(adr t.1 48), 212992]) (w := (adr t.1 213040)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.wait (pc := 440) (o := 213040) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.fence (pc := 441) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 442) (ns := [(1024 * a + 896), 4294967168]) (w := (1024 * a + 768)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 443) (ns := [1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 444) (ns := [1, 6]) (w := 64) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 445) (ns := [Y, 64]) (w := (Y + 64)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 446) (ns := [(adr t.1 48), 213056]) (w := (adr t.1 213104)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.arrive (pc := 447) (c := t.1) (o := 213104) (tx := 0) h rfl rfl (by first | rfl | omega) (.inl ⟨rfl, rfl⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v371 => ?_
  refine Go.alu (pc := 448) (ns := [6, 8184, (adr t.1 48)]) (w := (adr t.1 49152)) (h.text t) rfl rfl rfl rfl rfl (sMad (by omega) (by omega)) ?_
  refine Go.alu (pc := 449) (ns := [(adr t.1 49152), 8192]) (w := (adr t.1 57344)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.policy (pc := 450) h rfl rfl rfl (by decide) ?_
  refine Go.load (pc := 451) (a := .tokens) (o := 57344) (o' := 213040) (c := t.1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (by decide) (Within.cast (within_tokens h hG hT (j := (8 * a + 6)) (c := 1) (by omega) (by decide)) (by omega) (by omega)) rfl (src_tokens hG hT hi (by omega) (by omega) (by omega)) (by decide) rfl (fun _ => rfl) rfl (by constructor <;> (change _ ; first | decide | omega)) (by unfold smBytes; omega) ?_
  refine Go.alu (pc := 452) (ns := [6, 13]) (w := 49152) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 453) (ns := [(adr t.1 49152), 49152]) (w := (adr t.1 98304)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 454) (ns := [(adr t.1 98304), 73728]) (w := (adr t.1 172032)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.policy (pc := 455) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := ((376, (adr t.1 172032)) :: (366, (1024 * a + 768)) :: (364, (adr t.1 213040)) :: (358, P) :: (355, 6) :: (345, 0) :: (325, 24576) :: (316, 1152921504606846976) :: (305, 10000000) :: (302, (adr t.1 0)) :: (0, 1) :: (5, (k.arg 1)) :: (14, 0) :: (127, t.1) :: (131, 4398048608256) :: (135, 4398048870400) :: (139, 4398048083968) :: (143, 4398048346112) :: (145, (pre k G)) :: (149, it) :: (154, G) :: (293, (128 * (ρ % (16 * μ) / 16))) :: (294, Y) :: (296, X) :: (297, (4096 * G + X)) :: (298, (14 * G + 2 * a + 1)) :: (299, (1024 * a + 896)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.load (pc := 456) (a := .weights) (o := 172032) (o' := 213040) (c := t.1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (by decide) (Within.cast (within_weights hG hT (j := (8 * a + 6)) (by omega)) (by omega) (by omega)) rfl (src_weights hG hT hi (by omega) (by omega) (by omega)) (by decide) rfl (fun _ => rfl) rfl (by constructor <;> (change _ ; first | decide | omega)) (by unfold smBytes; omega) ?_
  refine Go.arrive (pc := 457) (c := t.1) (o := 213040) (tx := 24576) h rfl rfl (by first | rfl | omega) (.inl ⟨rfl, rfl⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v377 => ?_
  refine Go.alu (pc := 458) (ns := [6, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 459) (ns := [6, 1]) (w := 7) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 460) (ns := [0, 7, 0]) (w := 7) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 461) (ns := [7, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 462) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 463) (ns := [P, 0]) (w := P) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.alu (pc := 464) (ns := [P, 1]) (w := (1 - P)) (h.text t) rfl rfl rfl rfl rfl ((a_flip (by omega) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 465) (ns := [7, 3]) (w := 56) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 466) (ns := [(adr t.1 0), 56]) (w := (adr t.1 56)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 467) (ns := [(adr t.1 56), 213120]) (w := (adr t.1 213176)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.wait (pc := 468) (o := 213176) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.alu (pc := 469) (ns := [(adr t.1 56), 212992]) (w := (adr t.1 213048)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.wait (pc := 470) (o := 213048) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.fence (pc := 471) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 472) (ns := [1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 473) (ns := [1, 6]) (w := 64) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 474) (ns := [Y, 64]) (w := (Y + 64)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 475) (ns := [(adr t.1 56), 213056]) (w := (adr t.1 213112)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.arrive (pc := 476) (c := t.1) (o := 213112) (tx := 0) h rfl rfl (by first | rfl | omega) (.inl ⟨rfl, rfl⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v395 => ?_
  refine Go.alu (pc := 477) (ns := [7, 8184, (adr t.1 56)]) (w := (adr t.1 57344)) (h.text t) rfl rfl rfl rfl rfl (sMad (by omega) (by omega)) ?_
  refine Go.alu (pc := 478) (ns := [(adr t.1 57344), 8192]) (w := (adr t.1 65536)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.policy (pc := 479) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := ((397, (adr t.1 65536)) :: (396, (adr t.1 57344)) :: (393, (Y + 64)) :: (389, (adr t.1 213048)) :: (383, P) :: (380, 7) :: (325, 24576) :: (316, 1152921504606846976) :: (0, 1) :: (5, (k.arg 1)) :: (14, 0) :: (127, t.1) :: (131, 4398048608256) :: (135, 4398048870400) :: (139, 4398048083968) :: (143, 4398048346112) :: (145, (pre k G)) :: (149, it) :: (154, G) :: (293, (128 * (ρ % (16 * μ) / 16))) :: (294, Y) :: (296, X) :: (297, (4096 * G + X)) :: (298, (14 * G + 2 * a + 1)) :: (299, (1024 * a + 896)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  refine Go.load (pc := 480) (a := .tokens) (o := 65536) (o' := 213048) (c := t.1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (by decide) (Within.cast (within_tokens h hG hT (j := (8 * a + 7)) (c := 1) (by omega) (by decide)) (by omega) (by omega)) rfl (src_tokens hG hT hi (by omega) (by omega) (by omega)) (by decide) rfl (fun _ => rfl) rfl (by constructor <;> (change _ ; first | decide | omega)) (by unfold smBytes; omega) ?_
  refine Go.alu (pc := 481) (ns := [7, 13]) (w := 57344) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 482) (ns := [(adr t.1 57344), 57344]) (w := (adr t.1 114688)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 483) (ns := [(adr t.1 114688), 73728]) (w := (adr t.1 188416)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.policy (pc := 484) h rfl rfl rfl (by decide) ?_
  refine Go.load (pc := 485) (a := .weights) (o := 188416) (o' := 213048) (c := t.1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (by decide) (Within.cast (within_weights hG hT (j := (8 * a + 7)) (by omega)) (by omega) (by omega)) rfl (src_weights hG hT hi (by omega) (by omega) (by omega)) (by decide) rfl (fun _ => rfl) rfl (by constructor <;> (change _ ; first | decide | omega)) (by unfold smBytes; omega) ?_
  refine Go.arrive (pc := 486) (c := t.1) (o := 213048) (tx := 24576) h rfl rfl (by first | rfl | omega) (.inl ⟨rfl, rfl⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v401 => ?_
  refine Go.alu (pc := 487) (ns := [7, 7]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 488) (ns := [7, 1]) (w := 8) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 489) (ns := [0, 8, 1]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 490) (ns := [0, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 491) (ns := [1, 0, 1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 492) (ns := [P, 1]) (w := (1 - P)) (h.text t) rfl rfl rfl rfl rfl ((a_flip (by omega) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 493) (ns := [(14 * G + 2 * a + 1), 1]) (w := (14 * G + 2 * a + 2)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 494) (ns := [(1024 * a + 896), 512]) (w := (1024 * a + 1408)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.sel (b' := ((299, (1024 * a + 1408)) :: (298, (14 * G + 2 * a + 2)) :: (148, (1 - P)) :: (147, 0) :: (0, 1) :: (5, (k.arg 1)) :: (14, 0) :: (127, t.1) :: (131, 4398048608256) :: (135, 4398048870400) :: (139, 4398048083968) :: (143, 4398048346112) :: (145, (pre k G)) :: (149, it) :: (154, G) :: (293, (128 * (ρ % (16 * μ) / 16))) :: (294, Y) :: (296, X) :: (297, (4096 * G + X)) :: cnts k)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cnts_kept rfl rfl⟩ ?_
  exact cont

end
end Lachesis.MoeGemm
