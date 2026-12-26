import Kernels.GemmSgl.LoadingBase

/-! # The loading warp: a stage filled

Written by `scripts/loading.py`. -/

namespace Lachesis.GemmSgl
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {a : Nat → Nat} {n m : Nat} {q : St} {F : List Entry}

/-- The mask of the blocks of like parity, as the text has it. -/
theorem like_lt {r : Nat} : 5 * 2 ^ (r % 2) < 16 := by rcases Nat.mod_two_eq_zero_or_one r with e | e <;> rw [e] <;> decide
theorem like_mask {r : Nat} : [r % 2, r % 2 + 2] = (List.range 4).filter (5 * 2 ^ (r % 2)).testBit := by rcases Nat.mod_two_eq_zero_or_one r with e | e <;> rw [e] <;> rfl

theorem load1_a1 (h : Setup k d) {x10 x23 x189 x191 x192 x193 x209 x210 x265 x288 x289 x290 x295 x296 x303 x304 x305 x309 x311 x315 x316 x317 x318 x336 x338 x340 x341 : Nat} {v j g : Nat} 
    (cont : ∀ u428 z428 : Nat, Go k d t a n 429 (m + 1) 2 { q with fl := u428 != 0 } [(10, x10), (23, x23), (189, x189), (191, x191), (192, x192), (193, x193), (209, x209), (210, x210), (265, x265), (288, x288), (289, x289), (290, x290), (295, x295), (296, x296), (303, x303), (304, x304), (305, x305), (309, x309), (311, x311), (312, (1 - (g + 1) / 8 % 2)), (313, ((g + 1) % 8)), (314, 0), (315, x315), (316, x316), (317, x317), (318, x318), (336, x336), (338, x338), (340, x340), (341, x341), (342, (g % 8)), (345, (adr (rk k t.1) (8 * (g % 8)))), (356, 0), (357, z428), (358, u428)] F) :
    Go k d t a (n + 19) 410 m 2 q [(10, x10), (23, x23), (189, x189), (191, x191), (192, x192), (193, x193), (209, x209), (210, x210), (265, x265), (288, x288), (289, x289), (290, x290), (295, x295), (296, x296), (303, x303), (304, x304), (305, x305), (309, x309), (311, x311), (312, (1 - g / 8 % 2)), (314, 0), (315, x315), (316, x316), (317, x317), (318, x318), (336, x336), (338, x338), (340, x340), (341, x341), (342, (g % 8))] (⟨(v + 1), (j + 1), 415, m, .wait (emptyAt (g % 8)) (odd (g / 8)) .relaxed .cluster, false⟩ :: ⟨(v + 1), (j + 1), 416, m, .fence (.restricted (.sharedCluster false)), false⟩ :: ⟨(v + 1), (j + 1), 419, m, .arrive (rk k t.1) (fullAt (g % 8)) 24576 .relaxed .cluster, false⟩ :: ⟨(v + 1), (j + 1), 428, m, .elect, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.alu (pc := 410) (ns := [(g % 8), 3]) (w := (8 * (g % 8))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 411) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 412) (ns := [(adr (rk k t.1) 0), (8 * (g % 8))]) (w := (adr (rk k t.1) (8 * (g % 8)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 413) (ns := [(adr (rk k t.1) (8 * (g % 8))), 64]) (w := (adr (rk k t.1) (8 * (g % 8) + 64))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 414) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 415) (r := (rk k t.1)) (o := (8 * (g % 8) + 64)) (u := (1 - g / 8 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.fence (pc := 416) h rfl rfl rfl (by omega) nofun ?_
  refine Go.past (pc := 417) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 418) (ns := [24576]) (w := 24576) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.arrive (pc := 419) (r := (rk k t.1)) (o := (8 * (g % 8))) (tx := 24576) h rfl rfl rfl (by omega) (.inl ⟨rfl, rfl⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v350 =>  ?_
  refine Go.alu (pc := 420) (ns := [(g % 8), 1]) (w := ((g % 8) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 421) (ns := [((g % 8) + 1), 8]) (w := (ind (g % 8 = 7))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 422) (ns := [0, ((g % 8) + 1), (ind (g % 8 = 7))]) (w := ((g + 1) % 8)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 423) (ns := [1, 0, (ind (g % 8 = 7))]) (w := (ind (g % 8 = 7))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 424) (ns := [(1 - g / 8 % 2), (ind (g % 8 = 7))]) (w := (1 - (g + 1) / 8 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 425) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 426) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 427) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 428) h rfl rfl rfl (by omega) rfl fun u428 z428 =>  ?_
  refine Go.sel (b' := [(10, x10), (23, x23), (189, x189), (191, x191), (192, x192), (193, x193), (209, x209), (210, x210), (265, x265), (288, x288), (289, x289), (290, x290), (295, x295), (296, x296), (303, x303), (304, x304), (305, x305), (309, x309), (311, x311), (312, (1 - (g + 1) / 8 % 2)), (313, ((g + 1) % 8)), (314, 0), (315, x315), (316, x316), (317, x317), (318, x318), (336, x336), (338, x338), (340, x340), (341, x341), (342, (g % 8)), (345, (adr (rk k t.1) (8 * (g % 8)))), (356, 0), (357, z428), (358, u428)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont u428 z428

theorem load1_a0 (h : Setup k d) {x10 x23 x189 x191 x192 x193 x209 x210 x265 x288 x289 x290 x295 x296 x303 x304 x305 x309 x311 x315 x316 x317 x318 x336 x338 x340 x341 : Nat} {v j g : Nat} 
    (cont : ∀ u428 z428 : Nat, Go k d t a n 429 (m + 1) 2 { q with fl := u428 != 0 } [(10, x10), (23, x23), (189, x189), (191, x191), (192, x192), (193, x193), (209, x209), (210, x210), (265, x265), (288, x288), (289, x289), (290, x290), (295, x295), (296, x296), (303, x303), (304, x304), (305, x305), (309, x309), (311, x311), (312, (1 - (g + 1) / 8 % 2)), (313, ((g + 1) % 8)), (314, 1), (315, x315), (316, x316), (317, x317), (318, x318), (336, x336), (338, x338), (340, x340), (341, x341), (342, (g % 8)), (345, (adr (rk k t.1) (8 * (g % 8)))), (356, 0), (357, z428), (358, u428)] F) :
    Go k d t a (n + 17) 410 m 2 q [(10, x10), (23, x23), (189, x189), (191, x191), (192, x192), (193, x193), (209, x209), (210, x210), (265, x265), (288, x288), (289, x289), (290, x290), (295, x295), (296, x296), (303, x303), (304, x304), (305, x305), (309, x309), (311, x311), (312, (1 - g / 8 % 2)), (314, 1), (315, x315), (316, x316), (317, x317), (318, x318), (336, x336), (338, x338), (340, x340), (341, x341), (342, (g % 8))] (⟨(v + 1), (j + 1), 415, m, .wait (emptyAt (g % 8)) (odd (g / 8)) .relaxed .cluster, false⟩ :: ⟨(v + 1), (j + 1), 416, m, .fence (.restricted (.sharedCluster false)), false⟩ :: ⟨(v + 1), (j + 1), 428, m, .elect, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.alu (pc := 410) (ns := [(g % 8), 3]) (w := (8 * (g % 8))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 411) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 412) (ns := [(adr (rk k t.1) 0), (8 * (g % 8))]) (w := (adr (rk k t.1) (8 * (g % 8)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 413) (ns := [(adr (rk k t.1) (8 * (g % 8))), 64]) (w := (adr (rk k t.1) (8 * (g % 8) + 64))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 414) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 415) (r := (rk k t.1)) (o := (8 * (g % 8) + 64)) (u := (1 - g / 8 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.fence (pc := 416) h rfl rfl rfl (by omega) nofun ?_
  refine Go.taken (pc := 417) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 420) (ns := [(g % 8), 1]) (w := ((g % 8) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 421) (ns := [((g % 8) + 1), 8]) (w := (ind (g % 8 = 7))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 422) (ns := [0, ((g % 8) + 1), (ind (g % 8 = 7))]) (w := ((g + 1) % 8)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 423) (ns := [1, 0, (ind (g % 8 = 7))]) (w := (ind (g % 8 = 7))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 424) (ns := [(1 - g / 8 % 2), (ind (g % 8 = 7))]) (w := (1 - (g + 1) / 8 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 425) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 426) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 427) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 428) h rfl rfl rfl (by omega) rfl fun u428 z428 =>  ?_
  refine Go.sel (b' := [(10, x10), (23, x23), (189, x189), (191, x191), (192, x192), (193, x193), (209, x209), (210, x210), (265, x265), (288, x288), (289, x289), (290, x290), (295, x295), (296, x296), (303, x303), (304, x304), (305, x305), (309, x309), (311, x311), (312, (1 - (g + 1) / 8 % 2)), (313, ((g + 1) % 8)), (314, 1), (315, x315), (316, x316), (317, x317), (318, x318), (336, x336), (338, x338), (340, x340), (341, x341), (342, (g % 8)), (345, (adr (rk k t.1) (8 * (g % 8)))), (356, 0), (357, z428), (358, u428)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont u428 z428

theorem load1_b1 (h : Setup k d) {x10 x23 x192 x193 x210 x265 x288 x289 x290 x303 x304 x305 x309 x311 x312 x314 x315 x316 x317 x318 : Nat} {v j g u z : Nat} (hj : j < steps k) (hs : slice k t.1 a v < 2 ^ 31) (hf : u ≠ 0) (hq : q.fl = true)
    (cont : Go k d t a n 446 m 2 q [(10, x10), (23, x23), (189, (8192 * (rk k t.1 / 2))), (191, ((5 * 2 ^ (rk k t.1 % 2)))), (192, x192), (193, x193), (209, (slice k t.1 a v)), (210, x210), (265, x265), (288, x288), (289, x289), (290, x290), (295, 4398046773376), (296, 4398046773632), (303, x303), (304, x304), (305, x305), (309, x309), (311, x311), (312, x312), (313, ((g + 1) % 8)), (314, x314), (315, x315), (316, x316), (317, x317), (318, x318), (336, ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (338, ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2))), (340, (128 * j)), (341, ((4294967297 - min (steps k) 8 + j) % 4294967296))] F) :
    Go k d t a (n + 17) 429 m 2 q [(10, x10), (23, x23), (189, (8192 * (rk k t.1 / 2))), (191, ((5 * 2 ^ (rk k t.1 % 2)))), (192, x192), (193, x193), (209, (slice k t.1 a v)), (210, x210), (265, x265), (288, x288), (289, x289), (290, x290), (295, 4398046773376), (296, 4398046773632), (303, x303), (304, x304), (305, x305), (309, x309), (311, x311), (312, x312), (313, ((g + 1) % 8)), (314, x314), (315, x315), (316, x316), (317, x317), (318, x318), (336, ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (338, ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2))), (340, (128 * j)), (341, ((4294967297 - min (steps k) 8 + j) % 4294967296)), (342, (g % 8)), (345, (adr (rk k t.1) (8 * (g % 8)))), (356, 0), (357, z), (358, u)] (⟨(v + 1), (j + 1), 440, m, .load [rk k t.1 % 2, rk k t.1 % 2 + 2] (rowsAt (g % 8) + 8192 * (rk k t.1 / 2)) (fullAt (g % 8)) .tokens (128 * j) ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2)) (slice k t.1 a v), true⟩ :: ⟨(v + 1), (j + 1), 445, m, .load [(rk k t.1)] (colsAt (g % 8)) (fullAt (g % 8)) .weight (128 * j) ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2)) (slice k t.1 a v), true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  have hfr : firstRow k t.1 a v % 256 = 0 ∧ firstRow k t.1 a v < 4294967296 := first_row
  have hfc : firstCol k t.1 a v % 128 = 0 ∧ firstCol k t.1 a v < 4294967296 := first_col
  refine Go.aluYes (pc := 429) (ns := [1]) (v := 1) h rfl rfl rfl rfl rfl rfl rfl hf ?_
  refine Go.alu (pc := 430) (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 431) (ns := [1, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 432) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 433) (ns := [(g % 8), 14]) (w := (16384 * (g % 8))) h rfl rfl rfl rfl rfl ((a_shl (P := 16384) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 434) (ns := [(16384 * (g % 8)), (8192 * (rk k t.1 / 2))]) (w := ((16384 * (g % 8) + 8192 * (rk k t.1 / 2)))) h rfl rfl rfl rfl rfl (below (j := 14) (by omega) (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 435) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 436) (ns := [(adr (rk k t.1) 0), ((16384 * (g % 8) + 8192 * (rk k t.1 / 2)))]) (w := (adr (rk k t.1) ((16384 * (g % 8) + 8192 * (rk k t.1 / 2))))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 437) (ns := [(adr (rk k t.1) ((16384 * (g % 8) + 8192 * (rk k t.1 / 2)))), 17408]) (w := (adr (rk k t.1) ((16384 * (g % 8) + 8192 * (rk k t.1 / 2)) + 17408))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 438) (ns := [1152921504606846976]) (w := 1152921504606846976) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.policy (pc := 439) h rfl rfl rfl (by decide) ?_
  refine Go.loadTo (u := ((5 * 2 ^ (rk k t.1 % 2)))) (pc := 440) (ds := [rk k t.1 % 2, rk k t.1 % 2 + 2]) (o := ((16384 * (g % 8) + 8192 * (rk k t.1 / 2)) + 17408)) (o' := (8 * (g % 8))) (x := (128 * j)) (y := ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))) (z := (slice k t.1 a v)) (p := 128) h rfl rfl (by omega) hq (dA rfl (by omega) (by omega) (by decide) rfl) rfl (.inl ⟨rfl, rfl⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by omega) (by omega) (by omega) rfl like_lt like_mask (List.cons_ne_nil _ _) (by unfold smBytes; omega) (by unfold smBytes; omega) (by simp only [rowsAt, colsAt] <;> omega) (by simp only [fullAt] <;> omega) (by omega) ?_
  refine Go.alu (pc := 441) (ns := [(g % 8), 13]) (w := (8192 * (g % 8))) h rfl rfl rfl rfl rfl ((a_shl (P := 8192) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 442) (ns := [(adr (rk k t.1) 0), (8192 * (g % 8))]) (w := (adr (rk k t.1) (8192 * (g % 8)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 443) (ns := [(adr (rk k t.1) (8192 * (g % 8))), 148480]) (w := (adr (rk k t.1) (8192 * (g % 8) + 148480))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.policy (pc := 444) h rfl rfl rfl (by decide) ?_
  refine Go.loadMate (pc := 445) (ds := [(rk k t.1)]) (o := (8192 * (g % 8) + 148480)) (o' := (8 * (g % 8))) (x := (128 * j)) (y := ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2))) (z := (slice k t.1 a v)) (p := 384) h rfl rfl (by omega) hq (dA rfl (by omega) (by omega) (by decide) rfl) rfl (.inr ⟨rfl, rfl⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by omega) (by omega) (by omega) rfl (by unfold smBytes; omega) (by unfold smBytes; omega) (by simp only [rowsAt, colsAt] <;> omega) (by simp only [fullAt] <;> omega) (by omega) ?_
  refine Go.sel (b' := [(10, x10), (23, x23), (189, (8192 * (rk k t.1 / 2))), (191, ((5 * 2 ^ (rk k t.1 % 2)))), (192, x192), (193, x193), (209, (slice k t.1 a v)), (210, x210), (265, x265), (288, x288), (289, x289), (290, x290), (295, 4398046773376), (296, 4398046773632), (303, x303), (304, x304), (305, x305), (309, x309), (311, x311), (312, x312), (313, ((g + 1) % 8)), (314, x314), (315, x315), (316, x316), (317, x317), (318, x318), (336, ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (338, ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2))), (340, (128 * j)), (341, ((4294967297 - min (steps k) 8 + j) % 4294967296))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem load1_b0 (h : Setup k d) {x10 x23 x192 x193 x210 x265 x288 x289 x290 x303 x304 x305 x309 x311 x312 x314 x315 x316 x317 x318 : Nat} {v j g u z : Nat} (hj : j < steps k) (hs : slice k t.1 a v < 2 ^ 31) (hf : u = 0) (hq : q.fl = false)
    (cont : Go k d t a n 446 m 2 q [(10, x10), (23, x23), (189, (8192 * (rk k t.1 / 2))), (191, ((5 * 2 ^ (rk k t.1 % 2)))), (192, x192), (193, x193), (209, (slice k t.1 a v)), (210, x210), (265, x265), (288, x288), (289, x289), (290, x290), (295, 4398046773376), (296, 4398046773632), (303, x303), (304, x304), (305, x305), (309, x309), (311, x311), (312, x312), (313, ((g + 1) % 8)), (314, x314), (315, x315), (316, x316), (317, x317), (318, x318), (336, ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (338, ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2))), (340, (128 * j)), (341, ((4294967297 - min (steps k) 8 + j) % 4294967296))] F) :
    Go k d t a (n + 6) 429 m 2 q [(10, x10), (23, x23), (189, (8192 * (rk k t.1 / 2))), (191, ((5 * 2 ^ (rk k t.1 % 2)))), (192, x192), (193, x193), (209, (slice k t.1 a v)), (210, x210), (265, x265), (288, x288), (289, x289), (290, x290), (295, 4398046773376), (296, 4398046773632), (303, x303), (304, x304), (305, x305), (309, x309), (311, x311), (312, x312), (313, ((g + 1) % 8)), (314, x314), (315, x315), (316, x316), (317, x317), (318, x318), (336, ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (338, ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2))), (340, (128 * j)), (341, ((4294967297 - min (steps k) 8 + j) % 4294967296)), (342, (g % 8)), (345, (adr (rk k t.1) (8 * (g % 8)))), (356, 0), (357, z), (358, u)] (⟨(v + 1), (j + 1), 440, m, .load [rk k t.1 % 2, rk k t.1 % 2 + 2] (rowsAt (g % 8) + 8192 * (rk k t.1 / 2)) (fullAt (g % 8)) .tokens (128 * j) ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2)) (slice k t.1 a v), true⟩ :: ⟨(v + 1), (j + 1), 445, m, .load [(rk k t.1)] (colsAt (g % 8)) (fullAt (g % 8)) .weight (128 * j) ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2)) (slice k t.1 a v), true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  have hfr : firstRow k t.1 a v % 256 = 0 ∧ firstRow k t.1 a v < 4294967296 := first_row
  have hfc : firstCol k t.1 a v % 128 = 0 ∧ firstCol k t.1 a v < 4294967296 := first_col
  refine Go.leave rfl hq ?_
  refine Go.leave rfl hq ?_
  refine Go.past (pc := 429) h rfl rfl rfl hf ?_
  refine Go.alu (pc := 430) (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 431) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 432) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(10, x10), (23, x23), (189, (8192 * (rk k t.1 / 2))), (191, ((5 * 2 ^ (rk k t.1 % 2)))), (192, x192), (193, x193), (209, (slice k t.1 a v)), (210, x210), (265, x265), (288, x288), (289, x289), (290, x290), (295, 4398046773376), (296, 4398046773632), (303, x303), (304, x304), (305, x305), (309, x309), (311, x311), (312, x312), (313, ((g + 1) % 8)), (314, x314), (315, x315), (316, x316), (317, x317), (318, x318), (336, ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (338, ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2))), (340, (128 * j)), (341, ((4294967297 - min (steps k) 8 + j) % 4294967296))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem load2_a1 (h : Setup k d) {x10 x23 x189 x191 x192 x193 x209 x210 x265 x288 x289 x290 x295 x296 x303 x304 x305 x309 x311 x315 x316 x317 x318 x336 x338 x339 x371 : Nat} {v j g : Nat} 
    (cont : ∀ u474 z474 : Nat, Go k d t a n 475 (m + 1) 2 { q with fl := u474 != 0 } [(10, x10), (23, x23), (189, x189), (191, x191), (192, x192), (193, x193), (209, x209), (210, x210), (265, x265), (288, x288), (289, x289), (290, x290), (295, x295), (296, x296), (303, x303), (304, x304), (305, x305), (309, x309), (311, x311), (312, (1 - (g + 1) / 8 % 2)), (313, ((g + 1) % 8)), (314, 0), (315, x315), (316, x316), (317, x317), (318, x318), (336, x336), (338, x338), (339, x339), (371, x371), (372, (g % 8)), (375, (adr (rk k t.1) (8 * (g % 8)))), (386, 0), (387, z474), (388, u474)] F) :
    Go k d t a (n + 19) 456 m 2 q [(10, x10), (23, x23), (189, x189), (191, x191), (192, x192), (193, x193), (209, x209), (210, x210), (265, x265), (288, x288), (289, x289), (290, x290), (295, x295), (296, x296), (303, x303), (304, x304), (305, x305), (309, x309), (311, x311), (312, (1 - g / 8 % 2)), (314, 0), (315, x315), (316, x316), (317, x317), (318, x318), (336, x336), (338, x338), (339, x339), (371, x371), (372, (g % 8))] (⟨(v + 1), (j + 1), 461, m, .wait (emptyAt (g % 8)) (odd (g / 8)) .relaxed .cluster, false⟩ :: ⟨(v + 1), (j + 1), 462, m, .fence (.restricted (.sharedCluster false)), false⟩ :: ⟨(v + 1), (j + 1), 465, m, .arrive (rk k t.1) (fullAt (g % 8)) 24576 .relaxed .cluster, false⟩ :: ⟨(v + 1), (j + 1), 474, m, .elect, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.alu (pc := 456) (ns := [(g % 8), 3]) (w := (8 * (g % 8))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 457) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 458) (ns := [(adr (rk k t.1) 0), (8 * (g % 8))]) (w := (adr (rk k t.1) (8 * (g % 8)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 459) (ns := [(adr (rk k t.1) (8 * (g % 8))), 64]) (w := (adr (rk k t.1) (8 * (g % 8) + 64))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 460) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 461) (r := (rk k t.1)) (o := (8 * (g % 8) + 64)) (u := (1 - g / 8 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.fence (pc := 462) h rfl rfl rfl (by omega) nofun ?_
  refine Go.past (pc := 463) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 464) (ns := [24576]) (w := 24576) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.arrive (pc := 465) (r := (rk k t.1)) (o := (8 * (g % 8))) (tx := 24576) h rfl rfl rfl (by omega) (.inl ⟨rfl, rfl⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v380 =>  ?_
  refine Go.alu (pc := 466) (ns := [(g % 8), 1]) (w := ((g % 8) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 467) (ns := [((g % 8) + 1), 8]) (w := (ind (g % 8 = 7))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 468) (ns := [0, ((g % 8) + 1), (ind (g % 8 = 7))]) (w := ((g + 1) % 8)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 469) (ns := [1, 0, (ind (g % 8 = 7))]) (w := (ind (g % 8 = 7))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 470) (ns := [(1 - g / 8 % 2), (ind (g % 8 = 7))]) (w := (1 - (g + 1) / 8 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 471) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 472) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 473) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 474) h rfl rfl rfl (by omega) rfl fun u474 z474 =>  ?_
  refine Go.sel (b' := [(10, x10), (23, x23), (189, x189), (191, x191), (192, x192), (193, x193), (209, x209), (210, x210), (265, x265), (288, x288), (289, x289), (290, x290), (295, x295), (296, x296), (303, x303), (304, x304), (305, x305), (309, x309), (311, x311), (312, (1 - (g + 1) / 8 % 2)), (313, ((g + 1) % 8)), (314, 0), (315, x315), (316, x316), (317, x317), (318, x318), (336, x336), (338, x338), (339, x339), (371, x371), (372, (g % 8)), (375, (adr (rk k t.1) (8 * (g % 8)))), (386, 0), (387, z474), (388, u474)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont u474 z474

theorem load2_a0 (h : Setup k d) {x10 x23 x189 x191 x192 x193 x209 x210 x265 x288 x289 x290 x295 x296 x303 x304 x305 x309 x311 x315 x316 x317 x318 x336 x338 x339 x371 : Nat} {v j g : Nat} 
    (cont : ∀ u474 z474 : Nat, Go k d t a n 475 (m + 1) 2 { q with fl := u474 != 0 } [(10, x10), (23, x23), (189, x189), (191, x191), (192, x192), (193, x193), (209, x209), (210, x210), (265, x265), (288, x288), (289, x289), (290, x290), (295, x295), (296, x296), (303, x303), (304, x304), (305, x305), (309, x309), (311, x311), (312, (1 - (g + 1) / 8 % 2)), (313, ((g + 1) % 8)), (314, 1), (315, x315), (316, x316), (317, x317), (318, x318), (336, x336), (338, x338), (339, x339), (371, x371), (372, (g % 8)), (375, (adr (rk k t.1) (8 * (g % 8)))), (386, 0), (387, z474), (388, u474)] F) :
    Go k d t a (n + 17) 456 m 2 q [(10, x10), (23, x23), (189, x189), (191, x191), (192, x192), (193, x193), (209, x209), (210, x210), (265, x265), (288, x288), (289, x289), (290, x290), (295, x295), (296, x296), (303, x303), (304, x304), (305, x305), (309, x309), (311, x311), (312, (1 - g / 8 % 2)), (314, 1), (315, x315), (316, x316), (317, x317), (318, x318), (336, x336), (338, x338), (339, x339), (371, x371), (372, (g % 8))] (⟨(v + 1), (j + 1), 461, m, .wait (emptyAt (g % 8)) (odd (g / 8)) .relaxed .cluster, false⟩ :: ⟨(v + 1), (j + 1), 462, m, .fence (.restricted (.sharedCluster false)), false⟩ :: ⟨(v + 1), (j + 1), 474, m, .elect, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.alu (pc := 456) (ns := [(g % 8), 3]) (w := (8 * (g % 8))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 457) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 458) (ns := [(adr (rk k t.1) 0), (8 * (g % 8))]) (w := (adr (rk k t.1) (8 * (g % 8)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 459) (ns := [(adr (rk k t.1) (8 * (g % 8))), 64]) (w := (adr (rk k t.1) (8 * (g % 8) + 64))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 460) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 461) (r := (rk k t.1)) (o := (8 * (g % 8) + 64)) (u := (1 - g / 8 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.fence (pc := 462) h rfl rfl rfl (by omega) nofun ?_
  refine Go.taken (pc := 463) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 466) (ns := [(g % 8), 1]) (w := ((g % 8) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 467) (ns := [((g % 8) + 1), 8]) (w := (ind (g % 8 = 7))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 468) (ns := [0, ((g % 8) + 1), (ind (g % 8 = 7))]) (w := ((g + 1) % 8)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 469) (ns := [1, 0, (ind (g % 8 = 7))]) (w := (ind (g % 8 = 7))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 470) (ns := [(1 - g / 8 % 2), (ind (g % 8 = 7))]) (w := (1 - (g + 1) / 8 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 471) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 472) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 473) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 474) h rfl rfl rfl (by omega) rfl fun u474 z474 =>  ?_
  refine Go.sel (b' := [(10, x10), (23, x23), (189, x189), (191, x191), (192, x192), (193, x193), (209, x209), (210, x210), (265, x265), (288, x288), (289, x289), (290, x290), (295, x295), (296, x296), (303, x303), (304, x304), (305, x305), (309, x309), (311, x311), (312, (1 - (g + 1) / 8 % 2)), (313, ((g + 1) % 8)), (314, 1), (315, x315), (316, x316), (317, x317), (318, x318), (336, x336), (338, x338), (339, x339), (371, x371), (372, (g % 8)), (375, (adr (rk k t.1) (8 * (g % 8)))), (386, 0), (387, z474), (388, u474)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont u474 z474

theorem load2_b1 (h : Setup k d) {x10 x23 x192 x193 x210 x265 x288 x289 x290 x303 x304 x305 x309 x311 x312 x314 x315 x316 x317 x318 : Nat} {v j g u z : Nat} (hj : j < steps k) (hs : slice k t.1 a v < 2 ^ 31) (hf : u ≠ 0) (hq : q.fl = true)
    (cont : Go k d t a n 493 m 2 q [(10, x10), (23, x23), (189, (8192 * (rk k t.1 / 2))), (191, ((5 * 2 ^ (rk k t.1 % 2)))), (192, x192), (193, x193), (209, (slice k t.1 a v)), (210, x210), (265, x265), (288, x288), (289, x289), (290, x290), (295, 4398046773376), (296, 4398046773632), (303, x303), (304, x304), (305, x305), (309, x309), (311, x311), (312, x312), (313, ((g + 1) % 8)), (314, x314), (315, x315), (316, x316), (317, x317), (318, x318), (336, ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (338, ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2))), (339, j), (371, (steps k))] F) :
    Go k d t a (n + 18) 475 m 2 q [(10, x10), (23, x23), (189, (8192 * (rk k t.1 / 2))), (191, ((5 * 2 ^ (rk k t.1 % 2)))), (192, x192), (193, x193), (209, (slice k t.1 a v)), (210, x210), (265, x265), (288, x288), (289, x289), (290, x290), (295, 4398046773376), (296, 4398046773632), (303, x303), (304, x304), (305, x305), (309, x309), (311, x311), (312, x312), (313, ((g + 1) % 8)), (314, x314), (315, x315), (316, x316), (317, x317), (318, x318), (336, ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (338, ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2))), (339, j), (371, (steps k)), (372, (g % 8)), (375, (adr (rk k t.1) (8 * (g % 8)))), (386, 0), (387, z), (388, u)] (⟨(v + 1), (j + 1), 487, m, .load [rk k t.1 % 2, rk k t.1 % 2 + 2] (rowsAt (g % 8) + 8192 * (rk k t.1 / 2)) (fullAt (g % 8)) .tokens (128 * j) ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2)) (slice k t.1 a v), true⟩ :: ⟨(v + 1), (j + 1), 492, m, .load [(rk k t.1)] (colsAt (g % 8)) (fullAt (g % 8)) .weight (128 * j) ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2)) (slice k t.1 a v), true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  have hfr : firstRow k t.1 a v % 256 = 0 ∧ firstRow k t.1 a v < 4294967296 := first_row
  have hfc : firstCol k t.1 a v % 128 = 0 ∧ firstCol k t.1 a v < 4294967296 := first_col
  refine Go.aluYes (pc := 475) (ns := [1]) (v := 1) h rfl rfl rfl rfl rfl rfl rfl hf ?_
  refine Go.alu (pc := 476) (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 477) (ns := [1, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 478) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 479) (ns := [j, 7]) (w := (128 * j)) h rfl rfl rfl rfl rfl ((a_shl (P := 128) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 480) (ns := [(g % 8), 14]) (w := (16384 * (g % 8))) h rfl rfl rfl rfl rfl ((a_shl (P := 16384) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 481) (ns := [(16384 * (g % 8)), (8192 * (rk k t.1 / 2))]) (w := ((16384 * (g % 8) + 8192 * (rk k t.1 / 2)))) h rfl rfl rfl rfl rfl (below (j := 14) (by omega) (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 482) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 483) (ns := [(adr (rk k t.1) 0), ((16384 * (g % 8) + 8192 * (rk k t.1 / 2)))]) (w := (adr (rk k t.1) ((16384 * (g % 8) + 8192 * (rk k t.1 / 2))))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 484) (ns := [(adr (rk k t.1) ((16384 * (g % 8) + 8192 * (rk k t.1 / 2)))), 17408]) (w := (adr (rk k t.1) ((16384 * (g % 8) + 8192 * (rk k t.1 / 2)) + 17408))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 485) (ns := [1152921504606846976]) (w := 1152921504606846976) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.policy (pc := 486) h rfl rfl rfl (by decide) ?_
  refine Go.loadTo (u := ((5 * 2 ^ (rk k t.1 % 2)))) (pc := 487) (ds := [rk k t.1 % 2, rk k t.1 % 2 + 2]) (o := ((16384 * (g % 8) + 8192 * (rk k t.1 / 2)) + 17408)) (o' := (8 * (g % 8))) (x := (128 * j)) (y := ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))) (z := (slice k t.1 a v)) (p := 128) h rfl rfl (by omega) hq (dA rfl (by omega) (by omega) (by decide) rfl) rfl (.inl ⟨rfl, rfl⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by omega) (by omega) (by omega) rfl like_lt like_mask (List.cons_ne_nil _ _) (by unfold smBytes; omega) (by unfold smBytes; omega) (by simp only [rowsAt, colsAt] <;> omega) (by simp only [fullAt] <;> omega) (by omega) ?_
  refine Go.alu (pc := 488) (ns := [(g % 8), 13]) (w := (8192 * (g % 8))) h rfl rfl rfl rfl rfl ((a_shl (P := 8192) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 489) (ns := [(adr (rk k t.1) 0), (8192 * (g % 8))]) (w := (adr (rk k t.1) (8192 * (g % 8)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 490) (ns := [(adr (rk k t.1) (8192 * (g % 8))), 148480]) (w := (adr (rk k t.1) (8192 * (g % 8) + 148480))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.policy (pc := 491) h rfl rfl rfl (by decide) ?_
  refine Go.loadMate (pc := 492) (ds := [(rk k t.1)]) (o := (8192 * (g % 8) + 148480)) (o' := (8 * (g % 8))) (x := (128 * j)) (y := ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2))) (z := (slice k t.1 a v)) (p := 384) h rfl rfl (by omega) hq (dA rfl (by omega) (by omega) (by decide) rfl) rfl (.inr ⟨rfl, rfl⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by omega) (by omega) (by omega) rfl (by unfold smBytes; omega) (by unfold smBytes; omega) (by simp only [rowsAt, colsAt] <;> omega) (by simp only [fullAt] <;> omega) (by omega) ?_
  refine Go.sel (b' := [(10, x10), (23, x23), (189, (8192 * (rk k t.1 / 2))), (191, ((5 * 2 ^ (rk k t.1 % 2)))), (192, x192), (193, x193), (209, (slice k t.1 a v)), (210, x210), (265, x265), (288, x288), (289, x289), (290, x290), (295, 4398046773376), (296, 4398046773632), (303, x303), (304, x304), (305, x305), (309, x309), (311, x311), (312, x312), (313, ((g + 1) % 8)), (314, x314), (315, x315), (316, x316), (317, x317), (318, x318), (336, ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (338, ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2))), (339, j), (371, (steps k))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem load2_b0 (h : Setup k d) {x10 x23 x192 x193 x210 x265 x288 x289 x290 x303 x304 x305 x309 x311 x312 x314 x315 x316 x317 x318 : Nat} {v j g u z : Nat} (hj : j < steps k) (hs : slice k t.1 a v < 2 ^ 31) (hf : u = 0) (hq : q.fl = false)
    (cont : Go k d t a n 493 m 2 q [(10, x10), (23, x23), (189, (8192 * (rk k t.1 / 2))), (191, ((5 * 2 ^ (rk k t.1 % 2)))), (192, x192), (193, x193), (209, (slice k t.1 a v)), (210, x210), (265, x265), (288, x288), (289, x289), (290, x290), (295, 4398046773376), (296, 4398046773632), (303, x303), (304, x304), (305, x305), (309, x309), (311, x311), (312, x312), (313, ((g + 1) % 8)), (314, x314), (315, x315), (316, x316), (317, x317), (318, x318), (336, ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (338, ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2))), (339, j), (371, (steps k))] F) :
    Go k d t a (n + 6) 475 m 2 q [(10, x10), (23, x23), (189, (8192 * (rk k t.1 / 2))), (191, ((5 * 2 ^ (rk k t.1 % 2)))), (192, x192), (193, x193), (209, (slice k t.1 a v)), (210, x210), (265, x265), (288, x288), (289, x289), (290, x290), (295, 4398046773376), (296, 4398046773632), (303, x303), (304, x304), (305, x305), (309, x309), (311, x311), (312, x312), (313, ((g + 1) % 8)), (314, x314), (315, x315), (316, x316), (317, x317), (318, x318), (336, ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (338, ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2))), (339, j), (371, (steps k)), (372, (g % 8)), (375, (adr (rk k t.1) (8 * (g % 8)))), (386, 0), (387, z), (388, u)] (⟨(v + 1), (j + 1), 487, m, .load [rk k t.1 % 2, rk k t.1 % 2 + 2] (rowsAt (g % 8) + 8192 * (rk k t.1 / 2)) (fullAt (g % 8)) .tokens (128 * j) ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2)) (slice k t.1 a v), true⟩ :: ⟨(v + 1), (j + 1), 492, m, .load [(rk k t.1)] (colsAt (g % 8)) (fullAt (g % 8)) .weight (128 * j) ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2)) (slice k t.1 a v), true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  have hfr : firstRow k t.1 a v % 256 = 0 ∧ firstRow k t.1 a v < 4294967296 := first_row
  have hfc : firstCol k t.1 a v % 128 = 0 ∧ firstCol k t.1 a v < 4294967296 := first_col
  refine Go.leave rfl hq ?_
  refine Go.leave rfl hq ?_
  refine Go.past (pc := 475) h rfl rfl rfl hf ?_
  refine Go.alu (pc := 476) (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 477) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 478) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(10, x10), (23, x23), (189, (8192 * (rk k t.1 / 2))), (191, ((5 * 2 ^ (rk k t.1 % 2)))), (192, x192), (193, x193), (209, (slice k t.1 a v)), (210, x210), (265, x265), (288, x288), (289, x289), (290, x290), (295, 4398046773376), (296, 4398046773632), (303, x303), (304, x304), (305, x305), (309, x309), (311, x311), (312, x312), (313, ((g + 1) % 8)), (314, x314), (315, x315), (316, x316), (317, x317), (318, x318), (336, ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (338, ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2))), (339, j), (371, (steps k))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

end
end Lachesis.GemmSgl
