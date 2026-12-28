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

theorem load1_a1 (h : Setup k d) {x10 x23 x196 x197 x198 x221 x222 x281 x306 x307 x308 x313 x314 x316 x323 x324 x325 x329 x331 x333 x335 x337 x338 x356 x358 x366 x367 : Nat} {v j g : Nat} 
    (cont : ∀ u461 z461 : Nat, Go k d t a n 462 (m + 1) 2 { q with fl := u461 != 0 } [(10, x10), (23, x23), (196, x196), (197, x197), (198, x198), (221, x221), (222, x222), (281, x281), (306, x306), (307, x307), (308, x308), (313, x313), (314, x314), (316, x316), (323, x323), (324, x324), (325, x325), (329, x329), (331, x331), (332, (1 - (g + 1) / 8 % 2)), (333, x333), (334, 0), (335, x335), (336, ((g + 1) % 8)), (337, x337), (338, x338), (356, x356), (358, x358), (366, x366), (367, x367), (368, (g % 8)), (371, (adr (rk k t.1) (8 * (g % 8)))), (388, 0), (389, z461), (390, u461)] F) :
    Go k d t a (n + 25) 437 m 2 q [(10, x10), (23, x23), (196, x196), (197, x197), (198, x198), (221, x221), (222, x222), (281, x281), (306, x306), (307, x307), (308, x308), (313, x313), (314, x314), (316, x316), (323, x323), (324, x324), (325, x325), (329, x329), (331, x331), (332, (1 - g / 8 % 2)), (333, x333), (334, 0), (335, x335), (337, x337), (338, x338), (356, x356), (358, x358), (366, x366), (367, x367), (368, (g % 8))] (⟨(v + 1), (j + 1), 442, m, .wait (emptyAt (g % 8)) (odd (g / 8)) .relaxed .cluster, false⟩ :: ⟨(v + 1), (j + 1), 443, m, .fence (.restricted (.sharedCluster false)), false⟩ :: ⟨(v + 1), (j + 1), 446, m, .arrive (rk k t.1) (fullAt (g % 8)) 24576 .relaxed .cluster, false⟩ :: ⟨(v + 1), (j + 1), 456, m, .query (emptyAt ((g + 1) % 8)) (odd ((g + 1) / 8)) .cta, false⟩ :: ⟨(v + 1), (j + 1), 461, m, .elect, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.alu (pc := 437) (ns := [(g % 8), 3]) (w := (8 * (g % 8))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 438) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 439) (ns := [(adr (rk k t.1) 0), (8 * (g % 8))]) (w := (adr (rk k t.1) (8 * (g % 8)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 440) (ns := [(adr (rk k t.1) (8 * (g % 8))), 64]) (w := (adr (rk k t.1) (8 * (g % 8) + 64))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 441) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 442) (r := (rk k t.1)) (o := (8 * (g % 8) + 64)) (u := (1 - g / 8 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.fence (pc := 443) h rfl rfl rfl (by omega) nofun ?_
  refine Go.past (pc := 444) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 445) (ns := [24576]) (w := 24576) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.arrive (pc := 446) (r := (rk k t.1)) (o := (8 * (g % 8))) (tx := 24576) h rfl rfl rfl (by omega) (.inl ⟨rfl, rfl⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v376 =>  ?_
  refine Go.alu (pc := 447) (ns := [(g % 8), 1]) (w := ((g % 8) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 448) (ns := [((g % 8) + 1), 8]) (w := (ind (g % 8 = 7))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 449) (ns := [0, ((g % 8) + 1), (ind (g % 8 = 7))]) (w := ((g + 1) % 8)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 450) (ns := [1, 0, (ind (g % 8 = 7))]) (w := (ind (g % 8 = 7))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 451) (ns := [(1 - g / 8 % 2), (ind (g % 8 = 7))]) (w := (1 - (g + 1) / 8 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 452) (ns := [((g + 1) % 8), 3]) (w := (8 * ((g + 1) % 8))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 453) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 454) (ns := [(adr (rk k t.1) 0), (8 * ((g + 1) % 8))]) (w := (adr (rk k t.1) (8 * ((g + 1) % 8)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 455) (ns := [(adr (rk k t.1) (8 * ((g + 1) % 8))), 64]) (w := (adr (rk k t.1) (8 * ((g + 1) % 8) + 64))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.query (pc := 456) (r := (rk k t.1)) (o := (8 * ((g + 1) % 8) + 64)) (u := (1 - (g + 1) / 8 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) fun v384 =>  ?_
  refine Go.any (pc := 457) (ns := [1, 0, v384]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v385 _ =>  ?_
  refine Go.alu (pc := 458) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 459) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 460) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(10, x10), (23, x23), (196, x196), (197, x197), (198, x198), (221, x221), (222, x222), (281, x281), (306, x306), (307, x307), (308, x308), (313, x313), (314, x314), (316, x316), (323, x323), (324, x324), (325, x325), (329, x329), (331, x331), (332, (1 - (g + 1) / 8 % 2)), (333, x333), (334, 0), (335, x335), (336, ((g + 1) % 8)), (337, x337), (338, x338), (356, x356), (358, x358), (366, x366), (367, x367), (368, (g % 8)), (371, (adr (rk k t.1) (8 * (g % 8)))), (386, 4294967295), (388, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.elect (pc := 461) h rfl rfl rfl (by omega) rfl fun u461 z461 =>  ?_
  refine Go.sel (b' := [(10, x10), (23, x23), (196, x196), (197, x197), (198, x198), (221, x221), (222, x222), (281, x281), (306, x306), (307, x307), (308, x308), (313, x313), (314, x314), (316, x316), (323, x323), (324, x324), (325, x325), (329, x329), (331, x331), (332, (1 - (g + 1) / 8 % 2)), (333, x333), (334, 0), (335, x335), (336, ((g + 1) % 8)), (337, x337), (338, x338), (356, x356), (358, x358), (366, x366), (367, x367), (368, (g % 8)), (371, (adr (rk k t.1) (8 * (g % 8)))), (388, 0), (389, z461), (390, u461)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont u461 z461

theorem load1_a0 (h : Setup k d) {x10 x23 x196 x197 x198 x221 x222 x281 x306 x307 x308 x313 x314 x316 x323 x324 x325 x329 x331 x333 x335 x337 x338 x356 x358 x366 x367 : Nat} {v j g : Nat} 
    (cont : ∀ u461 z461 : Nat, Go k d t a n 462 (m + 1) 2 { q with fl := u461 != 0 } [(10, x10), (23, x23), (196, x196), (197, x197), (198, x198), (221, x221), (222, x222), (281, x281), (306, x306), (307, x307), (308, x308), (313, x313), (314, x314), (316, x316), (323, x323), (324, x324), (325, x325), (329, x329), (331, x331), (332, (1 - (g + 1) / 8 % 2)), (333, x333), (334, 1), (335, x335), (336, ((g + 1) % 8)), (337, x337), (338, x338), (356, x356), (358, x358), (366, x366), (367, x367), (368, (g % 8)), (371, (adr (rk k t.1) (8 * (g % 8)))), (388, 0), (389, z461), (390, u461)] F) :
    Go k d t a (n + 23) 437 m 2 q [(10, x10), (23, x23), (196, x196), (197, x197), (198, x198), (221, x221), (222, x222), (281, x281), (306, x306), (307, x307), (308, x308), (313, x313), (314, x314), (316, x316), (323, x323), (324, x324), (325, x325), (329, x329), (331, x331), (332, (1 - g / 8 % 2)), (333, x333), (334, 1), (335, x335), (337, x337), (338, x338), (356, x356), (358, x358), (366, x366), (367, x367), (368, (g % 8))] (⟨(v + 1), (j + 1), 442, m, .wait (emptyAt (g % 8)) (odd (g / 8)) .relaxed .cluster, false⟩ :: ⟨(v + 1), (j + 1), 443, m, .fence (.restricted (.sharedCluster false)), false⟩ :: ⟨(v + 1), (j + 1), 456, m, .query (emptyAt ((g + 1) % 8)) (odd ((g + 1) / 8)) .cta, false⟩ :: ⟨(v + 1), (j + 1), 461, m, .elect, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.alu (pc := 437) (ns := [(g % 8), 3]) (w := (8 * (g % 8))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 438) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 439) (ns := [(adr (rk k t.1) 0), (8 * (g % 8))]) (w := (adr (rk k t.1) (8 * (g % 8)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 440) (ns := [(adr (rk k t.1) (8 * (g % 8))), 64]) (w := (adr (rk k t.1) (8 * (g % 8) + 64))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 441) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 442) (r := (rk k t.1)) (o := (8 * (g % 8) + 64)) (u := (1 - g / 8 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.fence (pc := 443) h rfl rfl rfl (by omega) nofun ?_
  refine Go.taken (pc := 444) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 447) (ns := [(g % 8), 1]) (w := ((g % 8) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 448) (ns := [((g % 8) + 1), 8]) (w := (ind (g % 8 = 7))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 449) (ns := [0, ((g % 8) + 1), (ind (g % 8 = 7))]) (w := ((g + 1) % 8)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 450) (ns := [1, 0, (ind (g % 8 = 7))]) (w := (ind (g % 8 = 7))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 451) (ns := [(1 - g / 8 % 2), (ind (g % 8 = 7))]) (w := (1 - (g + 1) / 8 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 452) (ns := [((g + 1) % 8), 3]) (w := (8 * ((g + 1) % 8))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 453) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 454) (ns := [(adr (rk k t.1) 0), (8 * ((g + 1) % 8))]) (w := (adr (rk k t.1) (8 * ((g + 1) % 8)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 455) (ns := [(adr (rk k t.1) (8 * ((g + 1) % 8))), 64]) (w := (adr (rk k t.1) (8 * ((g + 1) % 8) + 64))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.query (pc := 456) (r := (rk k t.1)) (o := (8 * ((g + 1) % 8) + 64)) (u := (1 - (g + 1) / 8 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) fun v384 =>  ?_
  refine Go.any (pc := 457) (ns := [1, 0, v384]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v385 _ =>  ?_
  refine Go.alu (pc := 458) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 459) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 460) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 461) h rfl rfl rfl (by omega) rfl fun u461 z461 =>  ?_
  refine Go.sel (b' := [(10, x10), (23, x23), (196, x196), (197, x197), (198, x198), (221, x221), (222, x222), (281, x281), (306, x306), (307, x307), (308, x308), (313, x313), (314, x314), (316, x316), (323, x323), (324, x324), (325, x325), (329, x329), (331, x331), (332, (1 - (g + 1) / 8 % 2)), (333, x333), (334, 1), (335, x335), (336, ((g + 1) % 8)), (337, x337), (338, x338), (356, x356), (358, x358), (366, x366), (367, x367), (368, (g % 8)), (371, (adr (rk k t.1) (8 * (g % 8)))), (388, 0), (389, z461), (390, u461)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont u461 z461

theorem load1_b1 (h : Setup k d) {x10 x23 x197 x198 x222 x281 x306 x307 x308 x323 x324 x325 x329 x331 x332 x333 x334 x337 x338 : Nat} {v j g u z : Nat} (hj : j < steps k) (hs : slice k t.1 a v < 2 ^ 31) (hf : u ≠ 0) (hq : q.fl = true)
    (cont : Go k d t a n 478 m 2 q [(10, x10), (23, x23), (196, ((5 * 2 ^ (rk k t.1 % 2)))), (197, x197), (198, x198), (221, (slice k t.1 a v)), (222, x222), (281, x281), (306, x306), (307, x307), (308, x308), (313, 4398046773376), (314, 4398046773632), (316, (adr (rk k t.1) (8192 * (rk k t.1 / 2)))), (323, x323), (324, x324), (325, x325), (329, x329), (331, x331), (332, x332), (333, x333), (334, x334), (335, (v / 2 % 2)), (336, ((g + 1) % 8)), (337, x337), (338, x338), (356, ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (358, ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2))), (366, (128 * j)), (367, ((4294967297 - min (steps k) 8 + j) % 4294967296))] F) :
    Go k d t a (n + 16) 462 m 2 q [(10, x10), (23, x23), (196, ((5 * 2 ^ (rk k t.1 % 2)))), (197, x197), (198, x198), (221, (slice k t.1 a v)), (222, x222), (281, x281), (306, x306), (307, x307), (308, x308), (313, 4398046773376), (314, 4398046773632), (316, (adr (rk k t.1) (8192 * (rk k t.1 / 2)))), (323, x323), (324, x324), (325, x325), (329, x329), (331, x331), (332, x332), (333, x333), (334, x334), (335, (v / 2 % 2)), (336, ((g + 1) % 8)), (337, x337), (338, x338), (356, ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (358, ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2))), (366, (128 * j)), (367, ((4294967297 - min (steps k) 8 + j) % 4294967296)), (368, (g % 8)), (371, (adr (rk k t.1) (8 * (g % 8)))), (388, 0), (389, z), (390, u)] (⟨(v + 1), (j + 1), 471, m, .load [rk k t.1 % 2, rk k t.1 % 2 + 2] (rowsAt (g % 8) + 8192 * (rk k t.1 / 2)) (fullAt (g % 8)) .tokens (128 * j) ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2)) (slice k t.1 a v), true⟩ :: ⟨(v + 1), (j + 1), 477, m, .load [(rk k t.1)] (colsAt (g % 8)) (fullAt (g % 8)) .weight (128 * j) ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2)) (slice k t.1 a v), true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  have hfr : firstRow k t.1 a v % 256 = 0 ∧ firstRow k t.1 a v < 4294967296 := first_row
  have hfc : firstCol k t.1 a v % 128 = 0 ∧ firstCol k t.1 a v < 4294967296 := first_col
  refine Go.aluYes (pc := 462) (ns := [1]) (v := 1) h rfl rfl rfl rfl rfl rfl rfl hf ?_
  refine Go.alu (pc := 463) (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 464) (ns := [1, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 465) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 466) (ns := [(g % 8), 14]) (w := (16384 * (g % 8))) h rfl rfl rfl rfl rfl ((a_shl (P := 16384) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 467) (ns := [(adr (rk k t.1) (8192 * (rk k t.1 / 2))), (16384 * (g % 8))]) (w := (adr (rk k t.1) (8192 * (rk k t.1 / 2) + 16384 * (g % 8)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 468) (ns := [(adr (rk k t.1) (8192 * (rk k t.1 / 2) + 16384 * (g % 8))), 33792]) (w := (adr (rk k t.1) (8192 * (rk k t.1 / 2) + 16384 * (g % 8) + 33792))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 469) (ns := [1152921504606846976]) (w := 1152921504606846976) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.policy (pc := 470) h rfl rfl rfl (by decide) ?_
  refine Go.loadTo (u := ((5 * 2 ^ (rk k t.1 % 2)))) (pc := 471) (ds := [rk k t.1 % 2, rk k t.1 % 2 + 2]) (o := (8192 * (rk k t.1 / 2) + 16384 * (g % 8) + 33792)) (o' := (8 * (g % 8))) (x := (128 * j)) (y := ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))) (z := (slice k t.1 a v)) (p := 128) h rfl rfl (by omega) hq (dA rfl (by omega) (by omega) (by decide) rfl) rfl (.inl ⟨rfl, rfl⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by omega) (by omega) (by omega) rfl like_lt like_mask (List.cons_ne_nil _ _) (by unfold smBytes; omega) (by unfold smBytes; omega) (by simp only [rowsAt, colsAt] <;> omega) (by simp only [fullAt] <;> omega) (by omega) ?_
  refine Go.alu (pc := 472) (ns := [(g % 8), 13]) (w := (8192 * (g % 8))) h rfl rfl rfl rfl rfl ((a_shl (P := 8192) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 473) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 474) (ns := [(adr (rk k t.1) 0), (8192 * (g % 8))]) (w := (adr (rk k t.1) (8192 * (g % 8)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 475) (ns := [(adr (rk k t.1) (8192 * (g % 8))), 164864]) (w := (adr (rk k t.1) (8192 * (g % 8) + 164864))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.policy (pc := 476) h rfl rfl rfl (by decide) ?_
  refine Go.loadMate (pc := 477) (ds := [(rk k t.1)]) (o := (8192 * (g % 8) + 164864)) (o' := (8 * (g % 8))) (x := (128 * j)) (y := ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2))) (z := (slice k t.1 a v)) (p := 384) h rfl rfl (by omega) hq (dA rfl (by omega) (by omega) (by decide) rfl) rfl (.inr ⟨rfl, rfl⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by omega) (by omega) (by omega) rfl (by unfold smBytes; omega) (by unfold smBytes; omega) (by simp only [rowsAt, colsAt] <;> omega) (by simp only [fullAt] <;> omega) (by omega) ?_
  refine Go.sel (b' := [(10, x10), (23, x23), (196, ((5 * 2 ^ (rk k t.1 % 2)))), (197, x197), (198, x198), (221, (slice k t.1 a v)), (222, x222), (281, x281), (306, x306), (307, x307), (308, x308), (313, 4398046773376), (314, 4398046773632), (316, (adr (rk k t.1) (8192 * (rk k t.1 / 2)))), (323, x323), (324, x324), (325, x325), (329, x329), (331, x331), (332, x332), (333, x333), (334, x334), (335, (v / 2 % 2)), (336, ((g + 1) % 8)), (337, x337), (338, x338), (356, ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (358, ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2))), (366, (128 * j)), (367, ((4294967297 - min (steps k) 8 + j) % 4294967296))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem load1_b0 (h : Setup k d) {x10 x23 x197 x198 x222 x281 x306 x307 x308 x323 x324 x325 x329 x331 x332 x333 x334 x337 x338 : Nat} {v j g u z : Nat} (hj : j < steps k) (hs : slice k t.1 a v < 2 ^ 31) (hf : u = 0) (hq : q.fl = false)
    (cont : Go k d t a n 478 m 2 q [(10, x10), (23, x23), (196, ((5 * 2 ^ (rk k t.1 % 2)))), (197, x197), (198, x198), (221, (slice k t.1 a v)), (222, x222), (281, x281), (306, x306), (307, x307), (308, x308), (313, 4398046773376), (314, 4398046773632), (316, (adr (rk k t.1) (8192 * (rk k t.1 / 2)))), (323, x323), (324, x324), (325, x325), (329, x329), (331, x331), (332, x332), (333, x333), (334, x334), (335, (v / 2 % 2)), (336, ((g + 1) % 8)), (337, x337), (338, x338), (356, ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (358, ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2))), (366, (128 * j)), (367, ((4294967297 - min (steps k) 8 + j) % 4294967296))] F) :
    Go k d t a (n + 6) 462 m 2 q [(10, x10), (23, x23), (196, ((5 * 2 ^ (rk k t.1 % 2)))), (197, x197), (198, x198), (221, (slice k t.1 a v)), (222, x222), (281, x281), (306, x306), (307, x307), (308, x308), (313, 4398046773376), (314, 4398046773632), (316, (adr (rk k t.1) (8192 * (rk k t.1 / 2)))), (323, x323), (324, x324), (325, x325), (329, x329), (331, x331), (332, x332), (333, x333), (334, x334), (335, (v / 2 % 2)), (336, ((g + 1) % 8)), (337, x337), (338, x338), (356, ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (358, ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2))), (366, (128 * j)), (367, ((4294967297 - min (steps k) 8 + j) % 4294967296)), (368, (g % 8)), (371, (adr (rk k t.1) (8 * (g % 8)))), (388, 0), (389, z), (390, u)] (⟨(v + 1), (j + 1), 471, m, .load [rk k t.1 % 2, rk k t.1 % 2 + 2] (rowsAt (g % 8) + 8192 * (rk k t.1 / 2)) (fullAt (g % 8)) .tokens (128 * j) ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2)) (slice k t.1 a v), true⟩ :: ⟨(v + 1), (j + 1), 477, m, .load [(rk k t.1)] (colsAt (g % 8)) (fullAt (g % 8)) .weight (128 * j) ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2)) (slice k t.1 a v), true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  have hfr : firstRow k t.1 a v % 256 = 0 ∧ firstRow k t.1 a v < 4294967296 := first_row
  have hfc : firstCol k t.1 a v % 128 = 0 ∧ firstCol k t.1 a v < 4294967296 := first_col
  refine Go.leave rfl hq ?_
  refine Go.leave rfl hq ?_
  refine Go.past (pc := 462) h rfl rfl rfl hf ?_
  refine Go.alu (pc := 463) (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 464) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 465) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(10, x10), (23, x23), (196, ((5 * 2 ^ (rk k t.1 % 2)))), (197, x197), (198, x198), (221, (slice k t.1 a v)), (222, x222), (281, x281), (306, x306), (307, x307), (308, x308), (313, 4398046773376), (314, 4398046773632), (316, (adr (rk k t.1) (8192 * (rk k t.1 / 2)))), (323, x323), (324, x324), (325, x325), (329, x329), (331, x331), (332, x332), (333, x333), (334, x334), (335, (v / 2 % 2)), (336, ((g + 1) % 8)), (337, x337), (338, x338), (356, ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (358, ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2))), (366, (128 * j)), (367, ((4294967297 - min (steps k) 8 + j) % 4294967296))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem load2_a1 (h : Setup k d) {x10 x23 x196 x197 x198 x221 x222 x281 x306 x307 x308 x313 x314 x316 x323 x324 x325 x329 x331 x333 x335 x337 x338 x356 x358 x365 x408 : Nat} {v j g : Nat} 
    (cont : ∀ u518 z518 : Nat, Go k d t a n 519 (m + 1) 2 { q with fl := u518 != 0 } [(10, x10), (23, x23), (196, x196), (197, x197), (198, x198), (221, x221), (222, x222), (281, x281), (306, x306), (307, x307), (308, x308), (313, x313), (314, x314), (316, x316), (323, x323), (324, x324), (325, x325), (329, x329), (331, x331), (332, (1 - (g + 1) / 8 % 2)), (333, x333), (334, 0), (335, x335), (336, ((g + 1) % 8)), (337, x337), (338, x338), (356, x356), (358, x358), (365, x365), (408, x408), (409, (g % 8)), (412, (adr (rk k t.1) (8 * (g % 8)))), (428, 0), (430, z518), (431, u518)] F) :
    Go k d t a (n + 25) 494 m 2 q [(10, x10), (23, x23), (196, x196), (197, x197), (198, x198), (221, x221), (222, x222), (281, x281), (306, x306), (307, x307), (308, x308), (313, x313), (314, x314), (316, x316), (323, x323), (324, x324), (325, x325), (329, x329), (331, x331), (332, (1 - g / 8 % 2)), (333, x333), (334, 0), (335, x335), (337, x337), (338, x338), (356, x356), (358, x358), (365, x365), (408, x408), (409, (g % 8))] (⟨(v + 1), (j + 1), 499, m, .wait (emptyAt (g % 8)) (odd (g / 8)) .relaxed .cluster, false⟩ :: ⟨(v + 1), (j + 1), 500, m, .fence (.restricted (.sharedCluster false)), false⟩ :: ⟨(v + 1), (j + 1), 503, m, .arrive (rk k t.1) (fullAt (g % 8)) 24576 .relaxed .cluster, false⟩ :: ⟨(v + 1), (j + 1), 513, m, .query (emptyAt ((g + 1) % 8)) (odd ((g + 1) / 8)) .cta, false⟩ :: ⟨(v + 1), (j + 1), 518, m, .elect, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.alu (pc := 494) (ns := [(g % 8), 3]) (w := (8 * (g % 8))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 495) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 496) (ns := [(adr (rk k t.1) 0), (8 * (g % 8))]) (w := (adr (rk k t.1) (8 * (g % 8)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 497) (ns := [(adr (rk k t.1) (8 * (g % 8))), 64]) (w := (adr (rk k t.1) (8 * (g % 8) + 64))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 498) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 499) (r := (rk k t.1)) (o := (8 * (g % 8) + 64)) (u := (1 - g / 8 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.fence (pc := 500) h rfl rfl rfl (by omega) nofun ?_
  refine Go.past (pc := 501) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 502) (ns := [24576]) (w := 24576) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.arrive (pc := 503) (r := (rk k t.1)) (o := (8 * (g % 8))) (tx := 24576) h rfl rfl rfl (by omega) (.inl ⟨rfl, rfl⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v417 =>  ?_
  refine Go.alu (pc := 504) (ns := [(g % 8), 1]) (w := ((g % 8) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 505) (ns := [((g % 8) + 1), 8]) (w := (ind (g % 8 = 7))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 506) (ns := [0, ((g % 8) + 1), (ind (g % 8 = 7))]) (w := ((g + 1) % 8)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 507) (ns := [1, 0, (ind (g % 8 = 7))]) (w := (ind (g % 8 = 7))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 508) (ns := [(1 - g / 8 % 2), (ind (g % 8 = 7))]) (w := (1 - (g + 1) / 8 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 509) (ns := [((g + 1) % 8), 3]) (w := (8 * ((g + 1) % 8))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 510) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 511) (ns := [(adr (rk k t.1) 0), (8 * ((g + 1) % 8))]) (w := (adr (rk k t.1) (8 * ((g + 1) % 8)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 512) (ns := [(adr (rk k t.1) (8 * ((g + 1) % 8))), 64]) (w := (adr (rk k t.1) (8 * ((g + 1) % 8) + 64))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.query (pc := 513) (r := (rk k t.1)) (o := (8 * ((g + 1) % 8) + 64)) (u := (1 - (g + 1) / 8 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) fun v425 =>  ?_
  refine Go.any (pc := 514) (ns := [1, 0, v425]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v426 _ =>  ?_
  refine Go.alu (pc := 515) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 516) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 517) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(10, x10), (23, x23), (196, x196), (197, x197), (198, x198), (221, x221), (222, x222), (281, x281), (306, x306), (307, x307), (308, x308), (313, x313), (314, x314), (316, x316), (323, x323), (324, x324), (325, x325), (329, x329), (331, x331), (332, (1 - (g + 1) / 8 % 2)), (333, x333), (334, 0), (335, x335), (336, ((g + 1) % 8)), (337, x337), (338, x338), (356, x356), (358, x358), (365, x365), (408, x408), (409, (g % 8)), (412, (adr (rk k t.1) (8 * (g % 8)))), (427, 4294967295), (428, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.elect (pc := 518) h rfl rfl rfl (by omega) rfl fun u518 z518 =>  ?_
  refine Go.sel (b' := [(10, x10), (23, x23), (196, x196), (197, x197), (198, x198), (221, x221), (222, x222), (281, x281), (306, x306), (307, x307), (308, x308), (313, x313), (314, x314), (316, x316), (323, x323), (324, x324), (325, x325), (329, x329), (331, x331), (332, (1 - (g + 1) / 8 % 2)), (333, x333), (334, 0), (335, x335), (336, ((g + 1) % 8)), (337, x337), (338, x338), (356, x356), (358, x358), (365, x365), (408, x408), (409, (g % 8)), (412, (adr (rk k t.1) (8 * (g % 8)))), (428, 0), (430, z518), (431, u518)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont u518 z518

theorem load2_a0 (h : Setup k d) {x10 x23 x196 x197 x198 x221 x222 x281 x306 x307 x308 x313 x314 x316 x323 x324 x325 x329 x331 x333 x335 x337 x338 x356 x358 x365 x408 : Nat} {v j g : Nat} 
    (cont : ∀ u518 z518 : Nat, Go k d t a n 519 (m + 1) 2 { q with fl := u518 != 0 } [(10, x10), (23, x23), (196, x196), (197, x197), (198, x198), (221, x221), (222, x222), (281, x281), (306, x306), (307, x307), (308, x308), (313, x313), (314, x314), (316, x316), (323, x323), (324, x324), (325, x325), (329, x329), (331, x331), (332, (1 - (g + 1) / 8 % 2)), (333, x333), (334, 1), (335, x335), (336, ((g + 1) % 8)), (337, x337), (338, x338), (356, x356), (358, x358), (365, x365), (408, x408), (409, (g % 8)), (412, (adr (rk k t.1) (8 * (g % 8)))), (428, 0), (430, z518), (431, u518)] F) :
    Go k d t a (n + 23) 494 m 2 q [(10, x10), (23, x23), (196, x196), (197, x197), (198, x198), (221, x221), (222, x222), (281, x281), (306, x306), (307, x307), (308, x308), (313, x313), (314, x314), (316, x316), (323, x323), (324, x324), (325, x325), (329, x329), (331, x331), (332, (1 - g / 8 % 2)), (333, x333), (334, 1), (335, x335), (337, x337), (338, x338), (356, x356), (358, x358), (365, x365), (408, x408), (409, (g % 8))] (⟨(v + 1), (j + 1), 499, m, .wait (emptyAt (g % 8)) (odd (g / 8)) .relaxed .cluster, false⟩ :: ⟨(v + 1), (j + 1), 500, m, .fence (.restricted (.sharedCluster false)), false⟩ :: ⟨(v + 1), (j + 1), 513, m, .query (emptyAt ((g + 1) % 8)) (odd ((g + 1) / 8)) .cta, false⟩ :: ⟨(v + 1), (j + 1), 518, m, .elect, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.alu (pc := 494) (ns := [(g % 8), 3]) (w := (8 * (g % 8))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 495) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 496) (ns := [(adr (rk k t.1) 0), (8 * (g % 8))]) (w := (adr (rk k t.1) (8 * (g % 8)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 497) (ns := [(adr (rk k t.1) (8 * (g % 8))), 64]) (w := (adr (rk k t.1) (8 * (g % 8) + 64))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 498) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 499) (r := (rk k t.1)) (o := (8 * (g % 8) + 64)) (u := (1 - g / 8 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.fence (pc := 500) h rfl rfl rfl (by omega) nofun ?_
  refine Go.taken (pc := 501) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 504) (ns := [(g % 8), 1]) (w := ((g % 8) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 505) (ns := [((g % 8) + 1), 8]) (w := (ind (g % 8 = 7))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 506) (ns := [0, ((g % 8) + 1), (ind (g % 8 = 7))]) (w := ((g + 1) % 8)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 507) (ns := [1, 0, (ind (g % 8 = 7))]) (w := (ind (g % 8 = 7))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 508) (ns := [(1 - g / 8 % 2), (ind (g % 8 = 7))]) (w := (1 - (g + 1) / 8 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 509) (ns := [((g + 1) % 8), 3]) (w := (8 * ((g + 1) % 8))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 510) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 511) (ns := [(adr (rk k t.1) 0), (8 * ((g + 1) % 8))]) (w := (adr (rk k t.1) (8 * ((g + 1) % 8)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 512) (ns := [(adr (rk k t.1) (8 * ((g + 1) % 8))), 64]) (w := (adr (rk k t.1) (8 * ((g + 1) % 8) + 64))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.query (pc := 513) (r := (rk k t.1)) (o := (8 * ((g + 1) % 8) + 64)) (u := (1 - (g + 1) / 8 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) fun v425 =>  ?_
  refine Go.any (pc := 514) (ns := [1, 0, v425]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v426 _ =>  ?_
  refine Go.alu (pc := 515) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 516) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 517) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 518) h rfl rfl rfl (by omega) rfl fun u518 z518 =>  ?_
  refine Go.sel (b' := [(10, x10), (23, x23), (196, x196), (197, x197), (198, x198), (221, x221), (222, x222), (281, x281), (306, x306), (307, x307), (308, x308), (313, x313), (314, x314), (316, x316), (323, x323), (324, x324), (325, x325), (329, x329), (331, x331), (332, (1 - (g + 1) / 8 % 2)), (333, x333), (334, 1), (335, x335), (336, ((g + 1) % 8)), (337, x337), (338, x338), (356, x356), (358, x358), (365, x365), (408, x408), (409, (g % 8)), (412, (adr (rk k t.1) (8 * (g % 8)))), (428, 0), (430, z518), (431, u518)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont u518 z518

theorem load2_b1 (h : Setup k d) {x10 x23 x197 x198 x222 x281 x306 x307 x308 x323 x324 x325 x329 x331 x332 x333 x334 x337 x338 : Nat} {v j g u z : Nat} (hj : j < steps k) (hs : slice k t.1 a v < 2 ^ 31) (hf : u ≠ 0) (hq : q.fl = true)
    (cont : Go k d t a n 536 m 2 q [(10, x10), (23, x23), (196, ((5 * 2 ^ (rk k t.1 % 2)))), (197, x197), (198, x198), (221, (slice k t.1 a v)), (222, x222), (281, x281), (306, x306), (307, x307), (308, x308), (313, 4398046773376), (314, 4398046773632), (316, (adr (rk k t.1) (8192 * (rk k t.1 / 2)))), (323, x323), (324, x324), (325, x325), (329, x329), (331, x331), (332, x332), (333, x333), (334, x334), (335, (v / 2 % 2)), (336, ((g + 1) % 8)), (337, x337), (338, x338), (356, ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (358, ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2))), (365, j), (408, (steps k))] F) :
    Go k d t a (n + 17) 519 m 2 q [(10, x10), (23, x23), (196, ((5 * 2 ^ (rk k t.1 % 2)))), (197, x197), (198, x198), (221, (slice k t.1 a v)), (222, x222), (281, x281), (306, x306), (307, x307), (308, x308), (313, 4398046773376), (314, 4398046773632), (316, (adr (rk k t.1) (8192 * (rk k t.1 / 2)))), (323, x323), (324, x324), (325, x325), (329, x329), (331, x331), (332, x332), (333, x333), (334, x334), (335, (v / 2 % 2)), (336, ((g + 1) % 8)), (337, x337), (338, x338), (356, ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (358, ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2))), (365, j), (408, (steps k)), (409, (g % 8)), (412, (adr (rk k t.1) (8 * (g % 8)))), (428, 0), (430, z), (431, u)] (⟨(v + 1), (j + 1), 529, m, .load [rk k t.1 % 2, rk k t.1 % 2 + 2] (rowsAt (g % 8) + 8192 * (rk k t.1 / 2)) (fullAt (g % 8)) .tokens (128 * j) ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2)) (slice k t.1 a v), true⟩ :: ⟨(v + 1), (j + 1), 535, m, .load [(rk k t.1)] (colsAt (g % 8)) (fullAt (g % 8)) .weight (128 * j) ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2)) (slice k t.1 a v), true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  have hfr : firstRow k t.1 a v % 256 = 0 ∧ firstRow k t.1 a v < 4294967296 := first_row
  have hfc : firstCol k t.1 a v % 128 = 0 ∧ firstCol k t.1 a v < 4294967296 := first_col
  refine Go.aluYes (pc := 519) (ns := [1]) (v := 1) h rfl rfl rfl rfl rfl rfl rfl hf ?_
  refine Go.alu (pc := 520) (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 521) (ns := [1, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 522) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 523) (ns := [j, 7]) (w := (128 * j)) h rfl rfl rfl rfl rfl ((a_shl (P := 128) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 524) (ns := [(g % 8), 14]) (w := (16384 * (g % 8))) h rfl rfl rfl rfl rfl ((a_shl (P := 16384) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 525) (ns := [(adr (rk k t.1) (8192 * (rk k t.1 / 2))), (16384 * (g % 8))]) (w := (adr (rk k t.1) (8192 * (rk k t.1 / 2) + 16384 * (g % 8)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 526) (ns := [(adr (rk k t.1) (8192 * (rk k t.1 / 2) + 16384 * (g % 8))), 33792]) (w := (adr (rk k t.1) (8192 * (rk k t.1 / 2) + 16384 * (g % 8) + 33792))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 527) (ns := [1152921504606846976]) (w := 1152921504606846976) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.policy (pc := 528) h rfl rfl rfl (by decide) ?_
  refine Go.loadTo (u := ((5 * 2 ^ (rk k t.1 % 2)))) (pc := 529) (ds := [rk k t.1 % 2, rk k t.1 % 2 + 2]) (o := (8192 * (rk k t.1 / 2) + 16384 * (g % 8) + 33792)) (o' := (8 * (g % 8))) (x := (128 * j)) (y := ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))) (z := (slice k t.1 a v)) (p := 128) h rfl rfl (by omega) hq (dA rfl (by omega) (by omega) (by decide) rfl) rfl (.inl ⟨rfl, rfl⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by omega) (by omega) (by omega) rfl like_lt like_mask (List.cons_ne_nil _ _) (by unfold smBytes; omega) (by unfold smBytes; omega) (by simp only [rowsAt, colsAt] <;> omega) (by simp only [fullAt] <;> omega) (by omega) ?_
  refine Go.alu (pc := 530) (ns := [(g % 8), 13]) (w := (8192 * (g % 8))) h rfl rfl rfl rfl rfl ((a_shl (P := 8192) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 531) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 532) (ns := [(adr (rk k t.1) 0), (8192 * (g % 8))]) (w := (adr (rk k t.1) (8192 * (g % 8)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 533) (ns := [(adr (rk k t.1) (8192 * (g % 8))), 164864]) (w := (adr (rk k t.1) (8192 * (g % 8) + 164864))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.policy (pc := 534) h rfl rfl rfl (by decide) ?_
  refine Go.loadMate (pc := 535) (ds := [(rk k t.1)]) (o := (8192 * (g % 8) + 164864)) (o' := (8 * (g % 8))) (x := (128 * j)) (y := ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2))) (z := (slice k t.1 a v)) (p := 384) h rfl rfl (by omega) hq (dA rfl (by omega) (by omega) (by decide) rfl) rfl (.inr ⟨rfl, rfl⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by omega) (by omega) (by omega) rfl (by unfold smBytes; omega) (by unfold smBytes; omega) (by simp only [rowsAt, colsAt] <;> omega) (by simp only [fullAt] <;> omega) (by omega) ?_
  refine Go.sel (b' := [(10, x10), (23, x23), (196, ((5 * 2 ^ (rk k t.1 % 2)))), (197, x197), (198, x198), (221, (slice k t.1 a v)), (222, x222), (281, x281), (306, x306), (307, x307), (308, x308), (313, 4398046773376), (314, 4398046773632), (316, (adr (rk k t.1) (8192 * (rk k t.1 / 2)))), (323, x323), (324, x324), (325, x325), (329, x329), (331, x331), (332, x332), (333, x333), (334, x334), (335, (v / 2 % 2)), (336, ((g + 1) % 8)), (337, x337), (338, x338), (356, ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (358, ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2))), (365, j), (408, (steps k))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem load2_b0 (h : Setup k d) {x10 x23 x197 x198 x222 x281 x306 x307 x308 x323 x324 x325 x329 x331 x332 x333 x334 x337 x338 : Nat} {v j g u z : Nat} (hj : j < steps k) (hs : slice k t.1 a v < 2 ^ 31) (hf : u = 0) (hq : q.fl = false)
    (cont : Go k d t a n 536 m 2 q [(10, x10), (23, x23), (196, ((5 * 2 ^ (rk k t.1 % 2)))), (197, x197), (198, x198), (221, (slice k t.1 a v)), (222, x222), (281, x281), (306, x306), (307, x307), (308, x308), (313, 4398046773376), (314, 4398046773632), (316, (adr (rk k t.1) (8192 * (rk k t.1 / 2)))), (323, x323), (324, x324), (325, x325), (329, x329), (331, x331), (332, x332), (333, x333), (334, x334), (335, (v / 2 % 2)), (336, ((g + 1) % 8)), (337, x337), (338, x338), (356, ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (358, ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2))), (365, j), (408, (steps k))] F) :
    Go k d t a (n + 6) 519 m 2 q [(10, x10), (23, x23), (196, ((5 * 2 ^ (rk k t.1 % 2)))), (197, x197), (198, x198), (221, (slice k t.1 a v)), (222, x222), (281, x281), (306, x306), (307, x307), (308, x308), (313, 4398046773376), (314, 4398046773632), (316, (adr (rk k t.1) (8192 * (rk k t.1 / 2)))), (323, x323), (324, x324), (325, x325), (329, x329), (331, x331), (332, x332), (333, x333), (334, x334), (335, (v / 2 % 2)), (336, ((g + 1) % 8)), (337, x337), (338, x338), (356, ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (358, ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2))), (365, j), (408, (steps k)), (409, (g % 8)), (412, (adr (rk k t.1) (8 * (g % 8)))), (428, 0), (430, z), (431, u)] (⟨(v + 1), (j + 1), 529, m, .load [rk k t.1 % 2, rk k t.1 % 2 + 2] (rowsAt (g % 8) + 8192 * (rk k t.1 / 2)) (fullAt (g % 8)) .tokens (128 * j) ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2)) (slice k t.1 a v), true⟩ :: ⟨(v + 1), (j + 1), 535, m, .load [(rk k t.1)] (colsAt (g % 8)) (fullAt (g % 8)) .weight (128 * j) ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2)) (slice k t.1 a v), true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  have hfr : firstRow k t.1 a v % 256 = 0 ∧ firstRow k t.1 a v < 4294967296 := first_row
  have hfc : firstCol k t.1 a v % 128 = 0 ∧ firstCol k t.1 a v < 4294967296 := first_col
  refine Go.leave rfl hq ?_
  refine Go.leave rfl hq ?_
  refine Go.past (pc := 519) h rfl rfl rfl hf ?_
  refine Go.alu (pc := 520) (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 521) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 522) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(10, x10), (23, x23), (196, ((5 * 2 ^ (rk k t.1 % 2)))), (197, x197), (198, x198), (221, (slice k t.1 a v)), (222, x222), (281, x281), (306, x306), (307, x307), (308, x308), (313, 4398046773376), (314, 4398046773632), (316, (adr (rk k t.1) (8192 * (rk k t.1 / 2)))), (323, x323), (324, x324), (325, x325), (329, x329), (331, x331), (332, x332), (333, x333), (334, x334), (335, (v / 2 % 2)), (336, ((g + 1) % 8)), (337, x337), (338, x338), (356, ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (358, ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2))), (365, j), (408, (steps k))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

end
end Lachesis.GemmListener
