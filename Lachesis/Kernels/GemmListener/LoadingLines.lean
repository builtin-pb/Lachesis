import Kernels.GemmListener.LoadingBase

/-! # The loading warp: a stage filled

Written by `scripts/loading.py`. -/

namespace Lachesis.GemmListener
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {a : Nat → Nat} {n m : Nat} {q : St} {F : List Entry}

/-- The mask of the blocks of like parity, as the text has it. -/
theorem like_lt {r : Nat} : 5 * 2 ^ (r % 2) < 16 := by rcases Nat.mod_two_eq_zero_or_one r with e | e <;> rw [e] <;> decide
theorem like_mask {r : Nat} : [r % 2, r % 2 + 2] = (List.range 4).filter (5 * 2 ^ (r % 2)).testBit := by rcases Nat.mod_two_eq_zero_or_one r with e | e <;> rw [e] <;> rfl

theorem load1_a1 (h : Setup k d) {x10 x23 x193 x194 x195 x218 x219 x278 x303 x304 x305 x310 x311 x313 x320 x321 x322 x326 x328 x330 x332 x334 x335 x353 x355 x357 x358 : Nat} {v j g : Nat} 
    (cont : ∀ u446 z446 : Nat, Go k d t a n 447 (m + 1) 2 { q with fl := u446 != 0 } [(10, x10), (23, x23), (193, x193), (194, x194), (195, x195), (218, x218), (219, x219), (278, x278), (303, x303), (304, x304), (305, x305), (310, x310), (311, x311), (313, x313), (320, x320), (321, x321), (322, x322), (326, x326), (328, x328), (329, (1 - (g + 1) / 8 % 2)), (330, x330), (331, 0), (332, x332), (333, ((g + 1) % 8)), (334, x334), (335, x335), (353, x353), (355, x355), (357, x357), (358, x358), (359, (g % 8)), (362, (adr (rk k t.1) (8 * (g % 8)))), (373, 0), (374, z446), (375, u446)] F) :
    Go k d t a (n + 19) 428 m 2 q [(10, x10), (23, x23), (193, x193), (194, x194), (195, x195), (218, x218), (219, x219), (278, x278), (303, x303), (304, x304), (305, x305), (310, x310), (311, x311), (313, x313), (320, x320), (321, x321), (322, x322), (326, x326), (328, x328), (329, (1 - g / 8 % 2)), (330, x330), (331, 0), (332, x332), (334, x334), (335, x335), (353, x353), (355, x355), (357, x357), (358, x358), (359, (g % 8))] (⟨(v + 1), (j + 1), 433, m, .wait (emptyAt (g % 8)) (odd (g / 8)) .relaxed .cluster, false⟩ :: ⟨(v + 1), (j + 1), 434, m, .fence (.restricted (.sharedCluster false)), false⟩ :: ⟨(v + 1), (j + 1), 437, m, .arrive (rk k t.1) (fullAt (g % 8)) 24576 .relaxed .cluster, false⟩ :: ⟨(v + 1), (j + 1), 446, m, .elect, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.alu (pc := 428) (ns := [(g % 8), 3]) (w := (8 * (g % 8))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 429) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 430) (ns := [(adr (rk k t.1) 0), (8 * (g % 8))]) (w := (adr (rk k t.1) (8 * (g % 8)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 431) (ns := [(adr (rk k t.1) (8 * (g % 8))), 64]) (w := (adr (rk k t.1) (8 * (g % 8) + 64))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 432) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 433) (r := (rk k t.1)) (o := (8 * (g % 8) + 64)) (u := (1 - g / 8 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.fence (pc := 434) h rfl rfl rfl (by omega) nofun ?_
  refine Go.past (pc := 435) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 436) (ns := [24576]) (w := 24576) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.arrive (pc := 437) (r := (rk k t.1)) (o := (8 * (g % 8))) (tx := 24576) h rfl rfl rfl (by omega) (.inl ⟨rfl, rfl⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v367 =>  ?_
  refine Go.alu (pc := 438) (ns := [(g % 8), 1]) (w := ((g % 8) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 439) (ns := [((g % 8) + 1), 8]) (w := (ind (g % 8 = 7))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 440) (ns := [0, ((g % 8) + 1), (ind (g % 8 = 7))]) (w := ((g + 1) % 8)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 441) (ns := [1, 0, (ind (g % 8 = 7))]) (w := (ind (g % 8 = 7))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 442) (ns := [(1 - g / 8 % 2), (ind (g % 8 = 7))]) (w := (1 - (g + 1) / 8 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 443) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 444) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 445) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 446) h rfl rfl rfl (by omega) rfl fun u446 z446 =>  ?_
  refine Go.sel (b' := [(10, x10), (23, x23), (193, x193), (194, x194), (195, x195), (218, x218), (219, x219), (278, x278), (303, x303), (304, x304), (305, x305), (310, x310), (311, x311), (313, x313), (320, x320), (321, x321), (322, x322), (326, x326), (328, x328), (329, (1 - (g + 1) / 8 % 2)), (330, x330), (331, 0), (332, x332), (333, ((g + 1) % 8)), (334, x334), (335, x335), (353, x353), (355, x355), (357, x357), (358, x358), (359, (g % 8)), (362, (adr (rk k t.1) (8 * (g % 8)))), (373, 0), (374, z446), (375, u446)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont u446 z446

theorem load1_a0 (h : Setup k d) {x10 x23 x193 x194 x195 x218 x219 x278 x303 x304 x305 x310 x311 x313 x320 x321 x322 x326 x328 x330 x332 x334 x335 x353 x355 x357 x358 : Nat} {v j g : Nat} 
    (cont : ∀ u446 z446 : Nat, Go k d t a n 447 (m + 1) 2 { q with fl := u446 != 0 } [(10, x10), (23, x23), (193, x193), (194, x194), (195, x195), (218, x218), (219, x219), (278, x278), (303, x303), (304, x304), (305, x305), (310, x310), (311, x311), (313, x313), (320, x320), (321, x321), (322, x322), (326, x326), (328, x328), (329, (1 - (g + 1) / 8 % 2)), (330, x330), (331, 1), (332, x332), (333, ((g + 1) % 8)), (334, x334), (335, x335), (353, x353), (355, x355), (357, x357), (358, x358), (359, (g % 8)), (362, (adr (rk k t.1) (8 * (g % 8)))), (373, 0), (374, z446), (375, u446)] F) :
    Go k d t a (n + 17) 428 m 2 q [(10, x10), (23, x23), (193, x193), (194, x194), (195, x195), (218, x218), (219, x219), (278, x278), (303, x303), (304, x304), (305, x305), (310, x310), (311, x311), (313, x313), (320, x320), (321, x321), (322, x322), (326, x326), (328, x328), (329, (1 - g / 8 % 2)), (330, x330), (331, 1), (332, x332), (334, x334), (335, x335), (353, x353), (355, x355), (357, x357), (358, x358), (359, (g % 8))] (⟨(v + 1), (j + 1), 433, m, .wait (emptyAt (g % 8)) (odd (g / 8)) .relaxed .cluster, false⟩ :: ⟨(v + 1), (j + 1), 434, m, .fence (.restricted (.sharedCluster false)), false⟩ :: ⟨(v + 1), (j + 1), 446, m, .elect, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.alu (pc := 428) (ns := [(g % 8), 3]) (w := (8 * (g % 8))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 429) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 430) (ns := [(adr (rk k t.1) 0), (8 * (g % 8))]) (w := (adr (rk k t.1) (8 * (g % 8)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 431) (ns := [(adr (rk k t.1) (8 * (g % 8))), 64]) (w := (adr (rk k t.1) (8 * (g % 8) + 64))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 432) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 433) (r := (rk k t.1)) (o := (8 * (g % 8) + 64)) (u := (1 - g / 8 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.fence (pc := 434) h rfl rfl rfl (by omega) nofun ?_
  refine Go.taken (pc := 435) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 438) (ns := [(g % 8), 1]) (w := ((g % 8) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 439) (ns := [((g % 8) + 1), 8]) (w := (ind (g % 8 = 7))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 440) (ns := [0, ((g % 8) + 1), (ind (g % 8 = 7))]) (w := ((g + 1) % 8)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 441) (ns := [1, 0, (ind (g % 8 = 7))]) (w := (ind (g % 8 = 7))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 442) (ns := [(1 - g / 8 % 2), (ind (g % 8 = 7))]) (w := (1 - (g + 1) / 8 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 443) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 444) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 445) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 446) h rfl rfl rfl (by omega) rfl fun u446 z446 =>  ?_
  refine Go.sel (b' := [(10, x10), (23, x23), (193, x193), (194, x194), (195, x195), (218, x218), (219, x219), (278, x278), (303, x303), (304, x304), (305, x305), (310, x310), (311, x311), (313, x313), (320, x320), (321, x321), (322, x322), (326, x326), (328, x328), (329, (1 - (g + 1) / 8 % 2)), (330, x330), (331, 1), (332, x332), (333, ((g + 1) % 8)), (334, x334), (335, x335), (353, x353), (355, x355), (357, x357), (358, x358), (359, (g % 8)), (362, (adr (rk k t.1) (8 * (g % 8)))), (373, 0), (374, z446), (375, u446)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont u446 z446

theorem load1_b1 (h : Setup k d) {x10 x23 x194 x195 x219 x278 x303 x304 x305 x320 x321 x322 x326 x328 x329 x330 x331 x334 x335 : Nat} {v j g u z : Nat} (hj : j < steps k) (hs : slice k t.1 a v < 2 ^ 31) (hf : u ≠ 0) (hq : q.fl = true)
    (cont : Go k d t a n 463 m 2 q [(10, x10), (23, x23), (193, ((5 * 2 ^ (rk k t.1 % 2)))), (194, x194), (195, x195), (218, (slice k t.1 a v)), (219, x219), (278, x278), (303, x303), (304, x304), (305, x305), (310, 4398046773376), (311, 4398046773632), (313, (adr (rk k t.1) (8192 * (rk k t.1 / 2)))), (320, x320), (321, x321), (322, x322), (326, x326), (328, x328), (329, x329), (330, x330), (331, x331), (332, (v / 2 % 2)), (333, ((g + 1) % 8)), (334, x334), (335, x335), (353, ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (355, ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2))), (357, (128 * j)), (358, ((4294967297 - min (steps k) 8 + j) % 4294967296))] F) :
    Go k d t a (n + 16) 447 m 2 q [(10, x10), (23, x23), (193, ((5 * 2 ^ (rk k t.1 % 2)))), (194, x194), (195, x195), (218, (slice k t.1 a v)), (219, x219), (278, x278), (303, x303), (304, x304), (305, x305), (310, 4398046773376), (311, 4398046773632), (313, (adr (rk k t.1) (8192 * (rk k t.1 / 2)))), (320, x320), (321, x321), (322, x322), (326, x326), (328, x328), (329, x329), (330, x330), (331, x331), (332, (v / 2 % 2)), (333, ((g + 1) % 8)), (334, x334), (335, x335), (353, ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (355, ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2))), (357, (128 * j)), (358, ((4294967297 - min (steps k) 8 + j) % 4294967296)), (359, (g % 8)), (362, (adr (rk k t.1) (8 * (g % 8)))), (373, 0), (374, z), (375, u)] (⟨(v + 1), (j + 1), 456, m, .load [rk k t.1 % 2, rk k t.1 % 2 + 2] (rowsAt (g % 8) + 8192 * (rk k t.1 / 2)) (fullAt (g % 8)) .tokens (128 * j) ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2)) (slice k t.1 a v), true⟩ :: ⟨(v + 1), (j + 1), 462, m, .load [(rk k t.1)] (colsAt (g % 8)) (fullAt (g % 8)) .weight (128 * j) ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2)) (slice k t.1 a v), true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  have hfr : firstRow k t.1 a v % 256 = 0 ∧ firstRow k t.1 a v < 4294967296 := first_row
  have hfc : firstCol k t.1 a v % 128 = 0 ∧ firstCol k t.1 a v < 4294967296 := first_col
  refine Go.aluYes (pc := 447) (ns := [1]) (v := 1) h rfl rfl rfl rfl rfl rfl rfl hf ?_
  refine Go.alu (pc := 448) (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 449) (ns := [1, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 450) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 451) (ns := [(g % 8), 14]) (w := (16384 * (g % 8))) h rfl rfl rfl rfl rfl ((a_shl (P := 16384) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 452) (ns := [(adr (rk k t.1) (8192 * (rk k t.1 / 2))), (16384 * (g % 8))]) (w := (adr (rk k t.1) (8192 * (rk k t.1 / 2) + 16384 * (g % 8)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 453) (ns := [(adr (rk k t.1) (8192 * (rk k t.1 / 2) + 16384 * (g % 8))), 33792]) (w := (adr (rk k t.1) (8192 * (rk k t.1 / 2) + 16384 * (g % 8) + 33792))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 454) (ns := [1152921504606846976]) (w := 1152921504606846976) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.policy (pc := 455) h rfl rfl rfl (by decide) ?_
  refine Go.loadTo (u := ((5 * 2 ^ (rk k t.1 % 2)))) (pc := 456) (ds := [rk k t.1 % 2, rk k t.1 % 2 + 2]) (o := (8192 * (rk k t.1 / 2) + 16384 * (g % 8) + 33792)) (o' := (8 * (g % 8))) (x := (128 * j)) (y := ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))) (z := (slice k t.1 a v)) (p := 128) h rfl rfl (by omega) hq (dA rfl (by omega) (by omega) (by decide) rfl) rfl (.inl ⟨rfl, rfl⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by omega) (by omega) (by omega) rfl like_lt like_mask (List.cons_ne_nil _ _) (by unfold smBytes; omega) (by unfold smBytes; omega) (by simp only [rowsAt, colsAt] <;> omega) (by simp only [fullAt] <;> omega) (by omega) ?_
  refine Go.alu (pc := 457) (ns := [(g % 8), 13]) (w := (8192 * (g % 8))) h rfl rfl rfl rfl rfl ((a_shl (P := 8192) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 458) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 459) (ns := [(adr (rk k t.1) 0), (8192 * (g % 8))]) (w := (adr (rk k t.1) (8192 * (g % 8)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 460) (ns := [(adr (rk k t.1) (8192 * (g % 8))), 164864]) (w := (adr (rk k t.1) (8192 * (g % 8) + 164864))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.policy (pc := 461) h rfl rfl rfl (by decide) ?_
  refine Go.loadMate (pc := 462) (ds := [(rk k t.1)]) (o := (8192 * (g % 8) + 164864)) (o' := (8 * (g % 8))) (x := (128 * j)) (y := ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2))) (z := (slice k t.1 a v)) (p := 384) h rfl rfl (by omega) hq (dA rfl (by omega) (by omega) (by decide) rfl) rfl (.inr ⟨rfl, rfl⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by omega) (by omega) (by omega) rfl (by unfold smBytes; omega) (by unfold smBytes; omega) (by simp only [rowsAt, colsAt] <;> omega) (by simp only [fullAt] <;> omega) (by omega) ?_
  refine Go.sel (b' := [(10, x10), (23, x23), (193, ((5 * 2 ^ (rk k t.1 % 2)))), (194, x194), (195, x195), (218, (slice k t.1 a v)), (219, x219), (278, x278), (303, x303), (304, x304), (305, x305), (310, 4398046773376), (311, 4398046773632), (313, (adr (rk k t.1) (8192 * (rk k t.1 / 2)))), (320, x320), (321, x321), (322, x322), (326, x326), (328, x328), (329, x329), (330, x330), (331, x331), (332, (v / 2 % 2)), (333, ((g + 1) % 8)), (334, x334), (335, x335), (353, ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (355, ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2))), (357, (128 * j)), (358, ((4294967297 - min (steps k) 8 + j) % 4294967296))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem load1_b0 (h : Setup k d) {x10 x23 x194 x195 x219 x278 x303 x304 x305 x320 x321 x322 x326 x328 x329 x330 x331 x334 x335 : Nat} {v j g u z : Nat} (hj : j < steps k) (hs : slice k t.1 a v < 2 ^ 31) (hf : u = 0) (hq : q.fl = false)
    (cont : Go k d t a n 463 m 2 q [(10, x10), (23, x23), (193, ((5 * 2 ^ (rk k t.1 % 2)))), (194, x194), (195, x195), (218, (slice k t.1 a v)), (219, x219), (278, x278), (303, x303), (304, x304), (305, x305), (310, 4398046773376), (311, 4398046773632), (313, (adr (rk k t.1) (8192 * (rk k t.1 / 2)))), (320, x320), (321, x321), (322, x322), (326, x326), (328, x328), (329, x329), (330, x330), (331, x331), (332, (v / 2 % 2)), (333, ((g + 1) % 8)), (334, x334), (335, x335), (353, ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (355, ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2))), (357, (128 * j)), (358, ((4294967297 - min (steps k) 8 + j) % 4294967296))] F) :
    Go k d t a (n + 6) 447 m 2 q [(10, x10), (23, x23), (193, ((5 * 2 ^ (rk k t.1 % 2)))), (194, x194), (195, x195), (218, (slice k t.1 a v)), (219, x219), (278, x278), (303, x303), (304, x304), (305, x305), (310, 4398046773376), (311, 4398046773632), (313, (adr (rk k t.1) (8192 * (rk k t.1 / 2)))), (320, x320), (321, x321), (322, x322), (326, x326), (328, x328), (329, x329), (330, x330), (331, x331), (332, (v / 2 % 2)), (333, ((g + 1) % 8)), (334, x334), (335, x335), (353, ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (355, ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2))), (357, (128 * j)), (358, ((4294967297 - min (steps k) 8 + j) % 4294967296)), (359, (g % 8)), (362, (adr (rk k t.1) (8 * (g % 8)))), (373, 0), (374, z), (375, u)] (⟨(v + 1), (j + 1), 456, m, .load [rk k t.1 % 2, rk k t.1 % 2 + 2] (rowsAt (g % 8) + 8192 * (rk k t.1 / 2)) (fullAt (g % 8)) .tokens (128 * j) ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2)) (slice k t.1 a v), true⟩ :: ⟨(v + 1), (j + 1), 462, m, .load [(rk k t.1)] (colsAt (g % 8)) (fullAt (g % 8)) .weight (128 * j) ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2)) (slice k t.1 a v), true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  have hfr : firstRow k t.1 a v % 256 = 0 ∧ firstRow k t.1 a v < 4294967296 := first_row
  have hfc : firstCol k t.1 a v % 128 = 0 ∧ firstCol k t.1 a v < 4294967296 := first_col
  refine Go.leave rfl hq ?_
  refine Go.leave rfl hq ?_
  refine Go.past (pc := 447) h rfl rfl rfl hf ?_
  refine Go.alu (pc := 448) (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 449) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 450) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(10, x10), (23, x23), (193, ((5 * 2 ^ (rk k t.1 % 2)))), (194, x194), (195, x195), (218, (slice k t.1 a v)), (219, x219), (278, x278), (303, x303), (304, x304), (305, x305), (310, 4398046773376), (311, 4398046773632), (313, (adr (rk k t.1) (8192 * (rk k t.1 / 2)))), (320, x320), (321, x321), (322, x322), (326, x326), (328, x328), (329, x329), (330, x330), (331, x331), (332, (v / 2 % 2)), (333, ((g + 1) % 8)), (334, x334), (335, x335), (353, ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (355, ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2))), (357, (128 * j)), (358, ((4294967297 - min (steps k) 8 + j) % 4294967296))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem load2_a1 (h : Setup k d) {x10 x23 x193 x194 x195 x218 x219 x278 x303 x304 x305 x310 x311 x313 x320 x321 x322 x326 x328 x330 x332 x334 x335 x353 x355 x356 x387 : Nat} {v j g : Nat} 
    (cont : ∀ u491 z491 : Nat, Go k d t a n 492 (m + 1) 2 { q with fl := u491 != 0 } [(10, x10), (23, x23), (193, x193), (194, x194), (195, x195), (218, x218), (219, x219), (278, x278), (303, x303), (304, x304), (305, x305), (310, x310), (311, x311), (313, x313), (320, x320), (321, x321), (322, x322), (326, x326), (328, x328), (329, (1 - (g + 1) / 8 % 2)), (330, x330), (331, 0), (332, x332), (333, ((g + 1) % 8)), (334, x334), (335, x335), (353, x353), (355, x355), (356, x356), (387, x387), (388, (g % 8)), (391, (adr (rk k t.1) (8 * (g % 8)))), (402, 0), (403, z491), (404, u491)] F) :
    Go k d t a (n + 19) 473 m 2 q [(10, x10), (23, x23), (193, x193), (194, x194), (195, x195), (218, x218), (219, x219), (278, x278), (303, x303), (304, x304), (305, x305), (310, x310), (311, x311), (313, x313), (320, x320), (321, x321), (322, x322), (326, x326), (328, x328), (329, (1 - g / 8 % 2)), (330, x330), (331, 0), (332, x332), (334, x334), (335, x335), (353, x353), (355, x355), (356, x356), (387, x387), (388, (g % 8))] (⟨(v + 1), (j + 1), 478, m, .wait (emptyAt (g % 8)) (odd (g / 8)) .relaxed .cluster, false⟩ :: ⟨(v + 1), (j + 1), 479, m, .fence (.restricted (.sharedCluster false)), false⟩ :: ⟨(v + 1), (j + 1), 482, m, .arrive (rk k t.1) (fullAt (g % 8)) 24576 .relaxed .cluster, false⟩ :: ⟨(v + 1), (j + 1), 491, m, .elect, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.alu (pc := 473) (ns := [(g % 8), 3]) (w := (8 * (g % 8))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 474) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 475) (ns := [(adr (rk k t.1) 0), (8 * (g % 8))]) (w := (adr (rk k t.1) (8 * (g % 8)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 476) (ns := [(adr (rk k t.1) (8 * (g % 8))), 64]) (w := (adr (rk k t.1) (8 * (g % 8) + 64))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 477) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 478) (r := (rk k t.1)) (o := (8 * (g % 8) + 64)) (u := (1 - g / 8 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.fence (pc := 479) h rfl rfl rfl (by omega) nofun ?_
  refine Go.past (pc := 480) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 481) (ns := [24576]) (w := 24576) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.arrive (pc := 482) (r := (rk k t.1)) (o := (8 * (g % 8))) (tx := 24576) h rfl rfl rfl (by omega) (.inl ⟨rfl, rfl⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v396 =>  ?_
  refine Go.alu (pc := 483) (ns := [(g % 8), 1]) (w := ((g % 8) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 484) (ns := [((g % 8) + 1), 8]) (w := (ind (g % 8 = 7))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 485) (ns := [0, ((g % 8) + 1), (ind (g % 8 = 7))]) (w := ((g + 1) % 8)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 486) (ns := [1, 0, (ind (g % 8 = 7))]) (w := (ind (g % 8 = 7))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 487) (ns := [(1 - g / 8 % 2), (ind (g % 8 = 7))]) (w := (1 - (g + 1) / 8 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 488) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 489) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 490) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 491) h rfl rfl rfl (by omega) rfl fun u491 z491 =>  ?_
  refine Go.sel (b' := [(10, x10), (23, x23), (193, x193), (194, x194), (195, x195), (218, x218), (219, x219), (278, x278), (303, x303), (304, x304), (305, x305), (310, x310), (311, x311), (313, x313), (320, x320), (321, x321), (322, x322), (326, x326), (328, x328), (329, (1 - (g + 1) / 8 % 2)), (330, x330), (331, 0), (332, x332), (333, ((g + 1) % 8)), (334, x334), (335, x335), (353, x353), (355, x355), (356, x356), (387, x387), (388, (g % 8)), (391, (adr (rk k t.1) (8 * (g % 8)))), (402, 0), (403, z491), (404, u491)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont u491 z491

theorem load2_a0 (h : Setup k d) {x10 x23 x193 x194 x195 x218 x219 x278 x303 x304 x305 x310 x311 x313 x320 x321 x322 x326 x328 x330 x332 x334 x335 x353 x355 x356 x387 : Nat} {v j g : Nat} 
    (cont : ∀ u491 z491 : Nat, Go k d t a n 492 (m + 1) 2 { q with fl := u491 != 0 } [(10, x10), (23, x23), (193, x193), (194, x194), (195, x195), (218, x218), (219, x219), (278, x278), (303, x303), (304, x304), (305, x305), (310, x310), (311, x311), (313, x313), (320, x320), (321, x321), (322, x322), (326, x326), (328, x328), (329, (1 - (g + 1) / 8 % 2)), (330, x330), (331, 1), (332, x332), (333, ((g + 1) % 8)), (334, x334), (335, x335), (353, x353), (355, x355), (356, x356), (387, x387), (388, (g % 8)), (391, (adr (rk k t.1) (8 * (g % 8)))), (402, 0), (403, z491), (404, u491)] F) :
    Go k d t a (n + 17) 473 m 2 q [(10, x10), (23, x23), (193, x193), (194, x194), (195, x195), (218, x218), (219, x219), (278, x278), (303, x303), (304, x304), (305, x305), (310, x310), (311, x311), (313, x313), (320, x320), (321, x321), (322, x322), (326, x326), (328, x328), (329, (1 - g / 8 % 2)), (330, x330), (331, 1), (332, x332), (334, x334), (335, x335), (353, x353), (355, x355), (356, x356), (387, x387), (388, (g % 8))] (⟨(v + 1), (j + 1), 478, m, .wait (emptyAt (g % 8)) (odd (g / 8)) .relaxed .cluster, false⟩ :: ⟨(v + 1), (j + 1), 479, m, .fence (.restricted (.sharedCluster false)), false⟩ :: ⟨(v + 1), (j + 1), 491, m, .elect, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.alu (pc := 473) (ns := [(g % 8), 3]) (w := (8 * (g % 8))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 474) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 475) (ns := [(adr (rk k t.1) 0), (8 * (g % 8))]) (w := (adr (rk k t.1) (8 * (g % 8)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 476) (ns := [(adr (rk k t.1) (8 * (g % 8))), 64]) (w := (adr (rk k t.1) (8 * (g % 8) + 64))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 477) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 478) (r := (rk k t.1)) (o := (8 * (g % 8) + 64)) (u := (1 - g / 8 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.fence (pc := 479) h rfl rfl rfl (by omega) nofun ?_
  refine Go.taken (pc := 480) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 483) (ns := [(g % 8), 1]) (w := ((g % 8) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 484) (ns := [((g % 8) + 1), 8]) (w := (ind (g % 8 = 7))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 485) (ns := [0, ((g % 8) + 1), (ind (g % 8 = 7))]) (w := ((g + 1) % 8)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 486) (ns := [1, 0, (ind (g % 8 = 7))]) (w := (ind (g % 8 = 7))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 487) (ns := [(1 - g / 8 % 2), (ind (g % 8 = 7))]) (w := (1 - (g + 1) / 8 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 488) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 489) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 490) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 491) h rfl rfl rfl (by omega) rfl fun u491 z491 =>  ?_
  refine Go.sel (b' := [(10, x10), (23, x23), (193, x193), (194, x194), (195, x195), (218, x218), (219, x219), (278, x278), (303, x303), (304, x304), (305, x305), (310, x310), (311, x311), (313, x313), (320, x320), (321, x321), (322, x322), (326, x326), (328, x328), (329, (1 - (g + 1) / 8 % 2)), (330, x330), (331, 1), (332, x332), (333, ((g + 1) % 8)), (334, x334), (335, x335), (353, x353), (355, x355), (356, x356), (387, x387), (388, (g % 8)), (391, (adr (rk k t.1) (8 * (g % 8)))), (402, 0), (403, z491), (404, u491)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont u491 z491

theorem load2_b1 (h : Setup k d) {x10 x23 x194 x195 x219 x278 x303 x304 x305 x320 x321 x322 x326 x328 x329 x330 x331 x334 x335 : Nat} {v j g u z : Nat} (hj : j < steps k) (hs : slice k t.1 a v < 2 ^ 31) (hf : u ≠ 0) (hq : q.fl = true)
    (cont : Go k d t a n 509 m 2 q [(10, x10), (23, x23), (193, ((5 * 2 ^ (rk k t.1 % 2)))), (194, x194), (195, x195), (218, (slice k t.1 a v)), (219, x219), (278, x278), (303, x303), (304, x304), (305, x305), (310, 4398046773376), (311, 4398046773632), (313, (adr (rk k t.1) (8192 * (rk k t.1 / 2)))), (320, x320), (321, x321), (322, x322), (326, x326), (328, x328), (329, x329), (330, x330), (331, x331), (332, (v / 2 % 2)), (333, ((g + 1) % 8)), (334, x334), (335, x335), (353, ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (355, ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2))), (356, j), (387, (steps k))] F) :
    Go k d t a (n + 17) 492 m 2 q [(10, x10), (23, x23), (193, ((5 * 2 ^ (rk k t.1 % 2)))), (194, x194), (195, x195), (218, (slice k t.1 a v)), (219, x219), (278, x278), (303, x303), (304, x304), (305, x305), (310, 4398046773376), (311, 4398046773632), (313, (adr (rk k t.1) (8192 * (rk k t.1 / 2)))), (320, x320), (321, x321), (322, x322), (326, x326), (328, x328), (329, x329), (330, x330), (331, x331), (332, (v / 2 % 2)), (333, ((g + 1) % 8)), (334, x334), (335, x335), (353, ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (355, ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2))), (356, j), (387, (steps k)), (388, (g % 8)), (391, (adr (rk k t.1) (8 * (g % 8)))), (402, 0), (403, z), (404, u)] (⟨(v + 1), (j + 1), 502, m, .load [rk k t.1 % 2, rk k t.1 % 2 + 2] (rowsAt (g % 8) + 8192 * (rk k t.1 / 2)) (fullAt (g % 8)) .tokens (128 * j) ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2)) (slice k t.1 a v), true⟩ :: ⟨(v + 1), (j + 1), 508, m, .load [(rk k t.1)] (colsAt (g % 8)) (fullAt (g % 8)) .weight (128 * j) ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2)) (slice k t.1 a v), true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  have hfr : firstRow k t.1 a v % 256 = 0 ∧ firstRow k t.1 a v < 4294967296 := first_row
  have hfc : firstCol k t.1 a v % 128 = 0 ∧ firstCol k t.1 a v < 4294967296 := first_col
  refine Go.aluYes (pc := 492) (ns := [1]) (v := 1) h rfl rfl rfl rfl rfl rfl rfl hf ?_
  refine Go.alu (pc := 493) (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 494) (ns := [1, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 495) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 496) (ns := [j, 7]) (w := (128 * j)) h rfl rfl rfl rfl rfl ((a_shl (P := 128) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 497) (ns := [(g % 8), 14]) (w := (16384 * (g % 8))) h rfl rfl rfl rfl rfl ((a_shl (P := 16384) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 498) (ns := [(adr (rk k t.1) (8192 * (rk k t.1 / 2))), (16384 * (g % 8))]) (w := (adr (rk k t.1) (8192 * (rk k t.1 / 2) + 16384 * (g % 8)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 499) (ns := [(adr (rk k t.1) (8192 * (rk k t.1 / 2) + 16384 * (g % 8))), 33792]) (w := (adr (rk k t.1) (8192 * (rk k t.1 / 2) + 16384 * (g % 8) + 33792))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 500) (ns := [1152921504606846976]) (w := 1152921504606846976) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.policy (pc := 501) h rfl rfl rfl (by decide) ?_
  refine Go.loadTo (u := ((5 * 2 ^ (rk k t.1 % 2)))) (pc := 502) (ds := [rk k t.1 % 2, rk k t.1 % 2 + 2]) (o := (8192 * (rk k t.1 / 2) + 16384 * (g % 8) + 33792)) (o' := (8 * (g % 8))) (x := (128 * j)) (y := ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))) (z := (slice k t.1 a v)) (p := 128) h rfl rfl (by omega) hq (dA rfl (by omega) (by omega) (by decide) rfl) rfl (.inl ⟨rfl, rfl⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by omega) (by omega) (by omega) rfl like_lt like_mask (List.cons_ne_nil _ _) (by unfold smBytes; omega) (by unfold smBytes; omega) (by simp only [rowsAt, colsAt] <;> omega) (by simp only [fullAt] <;> omega) (by omega) ?_
  refine Go.alu (pc := 503) (ns := [(g % 8), 13]) (w := (8192 * (g % 8))) h rfl rfl rfl rfl rfl ((a_shl (P := 8192) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 504) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 505) (ns := [(adr (rk k t.1) 0), (8192 * (g % 8))]) (w := (adr (rk k t.1) (8192 * (g % 8)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 506) (ns := [(adr (rk k t.1) (8192 * (g % 8))), 164864]) (w := (adr (rk k t.1) (8192 * (g % 8) + 164864))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.policy (pc := 507) h rfl rfl rfl (by decide) ?_
  refine Go.loadMate (pc := 508) (ds := [(rk k t.1)]) (o := (8192 * (g % 8) + 164864)) (o' := (8 * (g % 8))) (x := (128 * j)) (y := ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2))) (z := (slice k t.1 a v)) (p := 384) h rfl rfl (by omega) hq (dA rfl (by omega) (by omega) (by decide) rfl) rfl (.inr ⟨rfl, rfl⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by omega) (by omega) (by omega) rfl (by unfold smBytes; omega) (by unfold smBytes; omega) (by simp only [rowsAt, colsAt] <;> omega) (by simp only [fullAt] <;> omega) (by omega) ?_
  refine Go.sel (b' := [(10, x10), (23, x23), (193, ((5 * 2 ^ (rk k t.1 % 2)))), (194, x194), (195, x195), (218, (slice k t.1 a v)), (219, x219), (278, x278), (303, x303), (304, x304), (305, x305), (310, 4398046773376), (311, 4398046773632), (313, (adr (rk k t.1) (8192 * (rk k t.1 / 2)))), (320, x320), (321, x321), (322, x322), (326, x326), (328, x328), (329, x329), (330, x330), (331, x331), (332, (v / 2 % 2)), (333, ((g + 1) % 8)), (334, x334), (335, x335), (353, ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (355, ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2))), (356, j), (387, (steps k))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem load2_b0 (h : Setup k d) {x10 x23 x194 x195 x219 x278 x303 x304 x305 x320 x321 x322 x326 x328 x329 x330 x331 x334 x335 : Nat} {v j g u z : Nat} (hj : j < steps k) (hs : slice k t.1 a v < 2 ^ 31) (hf : u = 0) (hq : q.fl = false)
    (cont : Go k d t a n 509 m 2 q [(10, x10), (23, x23), (193, ((5 * 2 ^ (rk k t.1 % 2)))), (194, x194), (195, x195), (218, (slice k t.1 a v)), (219, x219), (278, x278), (303, x303), (304, x304), (305, x305), (310, 4398046773376), (311, 4398046773632), (313, (adr (rk k t.1) (8192 * (rk k t.1 / 2)))), (320, x320), (321, x321), (322, x322), (326, x326), (328, x328), (329, x329), (330, x330), (331, x331), (332, (v / 2 % 2)), (333, ((g + 1) % 8)), (334, x334), (335, x335), (353, ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (355, ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2))), (356, j), (387, (steps k))] F) :
    Go k d t a (n + 6) 492 m 2 q [(10, x10), (23, x23), (193, ((5 * 2 ^ (rk k t.1 % 2)))), (194, x194), (195, x195), (218, (slice k t.1 a v)), (219, x219), (278, x278), (303, x303), (304, x304), (305, x305), (310, 4398046773376), (311, 4398046773632), (313, (adr (rk k t.1) (8192 * (rk k t.1 / 2)))), (320, x320), (321, x321), (322, x322), (326, x326), (328, x328), (329, x329), (330, x330), (331, x331), (332, (v / 2 % 2)), (333, ((g + 1) % 8)), (334, x334), (335, x335), (353, ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (355, ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2))), (356, j), (387, (steps k)), (388, (g % 8)), (391, (adr (rk k t.1) (8 * (g % 8)))), (402, 0), (403, z), (404, u)] (⟨(v + 1), (j + 1), 502, m, .load [rk k t.1 % 2, rk k t.1 % 2 + 2] (rowsAt (g % 8) + 8192 * (rk k t.1 / 2)) (fullAt (g % 8)) .tokens (128 * j) ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2)) (slice k t.1 a v), true⟩ :: ⟨(v + 1), (j + 1), 508, m, .load [(rk k t.1)] (colsAt (g % 8)) (fullAt (g % 8)) .weight (128 * j) ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2)) (slice k t.1 a v), true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  have hfr : firstRow k t.1 a v % 256 = 0 ∧ firstRow k t.1 a v < 4294967296 := first_row
  have hfc : firstCol k t.1 a v % 128 = 0 ∧ firstCol k t.1 a v < 4294967296 := first_col
  refine Go.leave rfl hq ?_
  refine Go.leave rfl hq ?_
  refine Go.past (pc := 492) h rfl rfl rfl hf ?_
  refine Go.alu (pc := 493) (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 494) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 495) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(10, x10), (23, x23), (193, ((5 * 2 ^ (rk k t.1 % 2)))), (194, x194), (195, x195), (218, (slice k t.1 a v)), (219, x219), (278, x278), (303, x303), (304, x304), (305, x305), (310, 4398046773376), (311, 4398046773632), (313, (adr (rk k t.1) (8192 * (rk k t.1 / 2)))), (320, x320), (321, x321), (322, x322), (326, x326), (328, x328), (329, x329), (330, x330), (331, x331), (332, (v / 2 % 2)), (333, ((g + 1) % 8)), (334, x334), (335, x335), (353, ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (355, ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2))), (356, j), (387, (steps k))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

end
end Lachesis.GemmListener
