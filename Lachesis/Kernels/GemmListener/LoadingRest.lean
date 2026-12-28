import Kernels.GemmListener.LoadingBase

/-! # The loading warp: between the fillings, the answer read, and the end

Written by `scripts/loading.py`. -/

namespace Lachesis.GemmListener
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {a : Nat → Nat} {n m : Nat} {q : St} {F : List Entry}

theorem load_next1 (h : Setup k d) {x10 x23 x196 x197 x198 x221 x222 x281 x306 x307 x308 x313 x314 x316 x324 x325 x329 x331 x332 x333 x334 x335 x337 x338 x356 x358 : Nat} {j g : Nat} (hj : j + 1 < min (steps k) 8)
    (cont : Go k d t a n 437 m 2 q [(10, x10), (23, x23), (196, x196), (197, x197), (198, x198), (221, x221), (222, x222), (281, x281), (306, x306), (307, x307), (308, x308), (313, x313), (314, x314), (316, x316), (323, (min (steps k) 8)), (324, x324), (325, x325), (329, x329), (331, x331), (332, x332), (333, x333), (334, x334), (335, x335), (337, x337), (338, x338), (356, x356), (358, x358), (366, (128 * j + 128)), (367, ((4294967297 - min (steps k) 8 + (j + 1)) % 4294967296)), (368, ((g + 1) % 8))] F) :
    Go k d t a (n + 6) 478 m 2 q [(10, x10), (23, x23), (196, x196), (197, x197), (198, x198), (221, x221), (222, x222), (281, x281), (306, x306), (307, x307), (308, x308), (313, x313), (314, x314), (316, x316), (323, (min (steps k) 8)), (324, x324), (325, x325), (329, x329), (331, x331), (332, x332), (333, x333), (334, x334), (335, x335), (336, ((g + 1) % 8)), (337, x337), (338, x338), (356, x356), (358, x358), (366, (128 * j)), (367, ((4294967297 - min (steps k) 8 + j) % 4294967296))] F := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.alu (pc := 478) (ns := [((4294967297 - min (steps k) 8 + j) % 4294967296), 1]) (w := ((4294967297 - min (steps k) 8 + (j + 1)) % 4294967296)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 479) (ns := [(128 * j), 128]) (w := (128 * j + 128)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 480) (ns := [((4294967297 - min (steps k) 8 + (j + 1)) % 4294967296), 1]) (w := 1) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.alu (pc := 481) (ns := [((g + 1) % 8)]) (w := ((g + 1) % 8)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 482) (ns := [(min (steps k) 8)]) (w := (min (steps k) 8)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 483) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(10, x10), (23, x23), (196, x196), (197, x197), (198, x198), (221, x221), (222, x222), (281, x281), (306, x306), (307, x307), (308, x308), (313, x313), (314, x314), (316, x316), (323, (min (steps k) 8)), (324, x324), (325, x325), (329, x329), (331, x331), (332, x332), (333, x333), (334, x334), (335, x335), (337, x337), (338, x338), (356, x356), (358, x358), (366, (128 * j + 128)), (367, ((4294967297 - min (steps k) 8 + (j + 1)) % 4294967296)), (368, ((g + 1) % 8))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem load_out1 (h : Setup k d) {x10 x23 x196 x197 x198 x221 x222 x281 x308 x313 x314 x316 x324 x325 x329 x331 x333 x334 x335 x337 x338 x356 x358 : Nat} {j g : Nat} (hj : j + 1 = min (steps k) 8) (h8 : steps k ≤ 8)
    (cont : Go k d t a n 540 m 2 q [(10, x10), (23, x23), (196, x196), (197, x197), (198, x198), (221, x221), (222, x222), (281, x281), (306, (steps k)), (307, (min (steps k) 8)), (308, x308), (313, x313), (314, x314), (316, x316), (323, (min (steps k) 8)), (324, x324), (325, x325), (329, x329), (331, x331), (332, (1 - (g + 1) / 8 % 2)), (333, x333), (334, x334), (335, x335), (336, ((g + 1) % 8)), (337, x337), (338, x338)] F) :
    Go k d t a (n + 14) 478 m 2 q [(10, x10), (23, x23), (196, x196), (197, x197), (198, x198), (221, x221), (222, x222), (281, x281), (306, (steps k)), (307, (min (steps k) 8)), (308, x308), (313, x313), (314, x314), (316, x316), (323, (min (steps k) 8)), (324, x324), (325, x325), (329, x329), (331, x331), (332, (1 - (g + 1) / 8 % 2)), (333, x333), (334, x334), (335, x335), (336, ((g + 1) % 8)), (337, x337), (338, x338), (356, x356), (358, x358), (366, (128 * j)), (367, ((4294967297 - min (steps k) 8 + j) % 4294967296))] (⟨(v + 1), (j + 1), 489, m, .query (emptyAt ((g + 1) % 8)) (odd ((g + 1) / 8)) .cta, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.alu (pc := 478) (ns := [((4294967297 - min (steps k) 8 + j) % 4294967296), 1]) (w := ((4294967297 - min (steps k) 8 + (j + 1)) % 4294967296)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 479) (ns := [(128 * j), 128]) (w := (128 * j + 128)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 480) (ns := [((4294967297 - min (steps k) 8 + (j + 1)) % 4294967296), 1]) (w := 0) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 481) (ns := [((g + 1) % 8)]) (w := ((g + 1) % 8)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 482) (ns := [(min (steps k) 8)]) (w := (min (steps k) 8)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 483) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 484) (ns := [(steps k), (min (steps k) 8)]) (w := 1) h rfl rfl rfl rfl rfl ((a_les ..).trans (ind_one (by rw [toInt_small (by omega), toInt_small (by omega)]; omega))) ?_
  refine Go.alu (pc := 485) (ns := [((g + 1) % 8), 3]) (w := (8 * ((g + 1) % 8))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 486) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 487) (ns := [(adr (rk k t.1) 0), (8 * ((g + 1) % 8))]) (w := (adr (rk k t.1) (8 * ((g + 1) % 8)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 488) (ns := [(adr (rk k t.1) (8 * ((g + 1) % 8))), 64]) (w := (adr (rk k t.1) (8 * ((g + 1) % 8) + 64))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.query (pc := 489) (r := (rk k t.1)) (o := (8 * ((g + 1) % 8) + 64)) (u := (1 - (g + 1) / 8 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) fun v406 =>  ?_
  refine Go.any (pc := 490) (ns := [1, 0, v406]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v407 _ =>  ?_
  refine Go.taken (pc := 491) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(10, x10), (23, x23), (196, x196), (197, x197), (198, x198), (221, x221), (222, x222), (281, x281), (306, (steps k)), (307, (min (steps k) 8)), (308, x308), (313, x313), (314, x314), (316, x316), (323, (min (steps k) 8)), (324, x324), (325, x325), (329, x329), (331, x331), (332, (1 - (g + 1) / 8 % 2)), (333, x333), (334, x334), (335, x335), (336, ((g + 1) % 8)), (337, x337), (338, x338)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem load_on (h : Setup k d) {x10 x23 x196 x197 x198 x221 x222 x281 x308 x313 x314 x316 x325 x329 x331 x333 x334 x335 x337 x338 x356 x358 : Nat} {j g : Nat} (hj : j + 1 = min (steps k) 8) (h8 : 8 < steps k)
    (cont : Go k d t a n 494 m 2 q [(10, x10), (23, x23), (196, x196), (197, x197), (198, x198), (221, x221), (222, x222), (281, x281), (306, (steps k)), (307, (min (steps k) 8)), (308, x308), (313, x313), (314, x314), (316, x316), (323, (min (steps k) 8)), (324, (steps k - min (steps k) 8)), (325, x325), (329, x329), (331, x331), (332, (1 - (g + 1) / 8 % 2)), (333, x333), (334, x334), (335, x335), (337, x337), (338, x338), (356, x356), (358, x358), (365, (j + 1)), (408, (steps k)), (409, ((g + 1) % 8))] F) :
    Go k d t a (n + 16) 478 m 2 q [(10, x10), (23, x23), (196, x196), (197, x197), (198, x198), (221, x221), (222, x222), (281, x281), (306, (steps k)), (307, (min (steps k) 8)), (308, x308), (313, x313), (314, x314), (316, x316), (323, (min (steps k) 8)), (324, (steps k - min (steps k) 8)), (325, x325), (329, x329), (331, x331), (332, (1 - (g + 1) / 8 % 2)), (333, x333), (334, x334), (335, x335), (336, ((g + 1) % 8)), (337, x337), (338, x338), (356, x356), (358, x358), (366, (128 * j)), (367, ((4294967297 - min (steps k) 8 + j) % 4294967296))] (⟨(v + 1), (j + 1), 489, m, .query (emptyAt ((g + 1) % 8)) (odd ((g + 1) / 8)) .cta, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.alu (pc := 478) (ns := [((4294967297 - min (steps k) 8 + j) % 4294967296), 1]) (w := ((4294967297 - min (steps k) 8 + (j + 1)) % 4294967296)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 479) (ns := [(128 * j), 128]) (w := (128 * j + 128)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 480) (ns := [((4294967297 - min (steps k) 8 + (j + 1)) % 4294967296), 1]) (w := 0) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 481) (ns := [((g + 1) % 8)]) (w := ((g + 1) % 8)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 482) (ns := [(min (steps k) 8)]) (w := (j + 1)) h rfl rfl rfl rfl rfl ((a_mov ..).trans hj.symm) ?_
  refine Go.past (pc := 483) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 484) (ns := [(steps k), (min (steps k) 8)]) (w := 0) h rfl rfl rfl rfl rfl ((a_les ..).trans (ind_zero (by rw [toInt_small (by omega), toInt_small (by omega)]; omega))) ?_
  refine Go.alu (pc := 485) (ns := [((g + 1) % 8), 3]) (w := (8 * ((g + 1) % 8))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 486) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 487) (ns := [(adr (rk k t.1) 0), (8 * ((g + 1) % 8))]) (w := (adr (rk k t.1) (8 * ((g + 1) % 8)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 488) (ns := [(adr (rk k t.1) (8 * ((g + 1) % 8))), 64]) (w := (adr (rk k t.1) (8 * ((g + 1) % 8) + 64))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.query (pc := 489) (r := (rk k t.1)) (o := (8 * ((g + 1) % 8) + 64)) (u := (1 - (g + 1) / 8 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) fun v406 =>  ?_
  refine Go.any (pc := 490) (ns := [1, 0, v406]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v407 _ =>  ?_
  refine Go.past (pc := 491) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 492) (ns := [(steps k - min (steps k) 8), (j + 1)]) (w := (steps k)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 493) (ns := [((g + 1) % 8)]) (w := ((g + 1) % 8)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(10, x10), (23, x23), (196, x196), (197, x197), (198, x198), (221, x221), (222, x222), (281, x281), (306, (steps k)), (307, (min (steps k) 8)), (308, x308), (313, x313), (314, x314), (316, x316), (323, (min (steps k) 8)), (324, (steps k - min (steps k) 8)), (325, x325), (329, x329), (331, x331), (332, (1 - (g + 1) / 8 % 2)), (333, x333), (334, x334), (335, x335), (337, x337), (338, x338), (356, x356), (358, x358), (365, (j + 1)), (408, (steps k)), (409, ((g + 1) % 8))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem load_next2 (h : Setup k d) {x10 x23 x196 x197 x198 x221 x222 x281 x306 x307 x308 x313 x314 x316 x323 x324 x325 x329 x331 x332 x333 x334 x335 x337 x338 x356 x358 : Nat} {j g : Nat} (hj : j + 1 < steps k)
    (cont : Go k d t a n 494 m 2 q [(10, x10), (23, x23), (196, x196), (197, x197), (198, x198), (221, x221), (222, x222), (281, x281), (306, x306), (307, x307), (308, x308), (313, x313), (314, x314), (316, x316), (323, x323), (324, x324), (325, x325), (329, x329), (331, x331), (332, x332), (333, x333), (334, x334), (335, x335), (337, x337), (338, x338), (356, x356), (358, x358), (365, (j + 1)), (408, (steps k)), (409, ((g + 1) % 8))] F) :
    Go k d t a (n + 4) 536 m 2 q [(10, x10), (23, x23), (196, x196), (197, x197), (198, x198), (221, x221), (222, x222), (281, x281), (306, x306), (307, x307), (308, x308), (313, x313), (314, x314), (316, x316), (323, x323), (324, x324), (325, x325), (329, x329), (331, x331), (332, x332), (333, x333), (334, x334), (335, x335), (336, ((g + 1) % 8)), (337, x337), (338, x338), (356, x356), (358, x358), (365, j), (408, (steps k))] F := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.alu (pc := 536) (ns := [j, 1]) (w := (j + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 537) (ns := [(j + 1), (steps k)]) (w := 1) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.alu (pc := 538) (ns := [((g + 1) % 8)]) (w := ((g + 1) % 8)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 539) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(10, x10), (23, x23), (196, x196), (197, x197), (198, x198), (221, x221), (222, x222), (281, x281), (306, x306), (307, x307), (308, x308), (313, x313), (314, x314), (316, x316), (323, x323), (324, x324), (325, x325), (329, x329), (331, x331), (332, x332), (333, x333), (334, x334), (335, x335), (337, x337), (338, x338), (356, x356), (358, x358), (365, (j + 1)), (408, (steps k)), (409, ((g + 1) % 8))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem load_out2 (h : Setup k d) {x10 x23 x196 x197 x198 x221 x222 x281 x306 x307 x308 x313 x314 x316 x323 x324 x325 x329 x331 x332 x333 x334 x335 x337 x338 x356 x358 : Nat} {j g : Nat} (hj : j + 1 = steps k)
    (cont : Go k d t a n 540 m 2 q [(10, x10), (23, x23), (196, x196), (197, x197), (198, x198), (221, x221), (222, x222), (281, x281), (306, x306), (307, x307), (308, x308), (313, x313), (314, x314), (316, x316), (323, x323), (324, x324), (325, x325), (329, x329), (331, x331), (332, x332), (333, x333), (334, x334), (335, x335), (336, ((g + 1) % 8)), (337, x337), (338, x338)] F) :
    Go k d t a (n + 4) 536 m 2 q [(10, x10), (23, x23), (196, x196), (197, x197), (198, x198), (221, x221), (222, x222), (281, x281), (306, x306), (307, x307), (308, x308), (313, x313), (314, x314), (316, x316), (323, x323), (324, x324), (325, x325), (329, x329), (331, x331), (332, x332), (333, x333), (334, x334), (335, x335), (336, ((g + 1) % 8)), (337, x337), (338, x338), (356, x356), (358, x358), (365, j), (408, (steps k))] F := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.alu (pc := 536) (ns := [j, 1]) (w := (j + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 537) (ns := [(j + 1), (steps k)]) (w := 0) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 538) (ns := [((g + 1) % 8)]) (w := ((g + 1) % 8)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 539) h rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(10, x10), (23, x23), (196, x196), (197, x197), (198, x198), (221, x221), (222, x222), (281, x281), (306, x306), (307, x307), (308, x308), (313, x313), (314, x314), (316, x316), (323, x323), (324, x324), (325, x325), (329, x329), (331, x331), (332, x332), (333, x333), (334, x334), (335, x335), (336, ((g + 1) % 8)), (337, x337), (338, x338)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem load_read1 (h : Setup k d) {x23 x196 x221 x306 x307 x308 x313 x314 x316 x323 x324 x325 x329 x331 x332 x334 x336 x337 x338 : Nat} {S v : Nat} (ht : turned k) (hy : more (a v) = true)
    (cont : Go k d t a n 403 (m + 1) 2 q [(10, 262144), (23, x23), (196, x196), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (220, (across2 k t.1 a (v + 1))), (221, (bits (a v) 48 16)), (222, 0), (224, (down2 k t.1 a (v + 1))), (281, (field k 1968 4)), (306, x306), (307, x307), (308, x308), (313, x313), (314, x314), (316, x316), (323, x323), (324, x324), (325, x325), (329, x329), (331, x331), (332, x332), (333, ((v + 1) % 2)), (334, x334), (335, ((v + 1) / 2 % 2)), (336, x336), (337, x337), (338, x338)] F) :
    Go k d t a (n + 52) 540 m 2 q [(10, 262144), (23, x23), (196, x196), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (221, x221), (222, 0), (281, (field k 1968 4)), (306, x306), (307, x307), (308, x308), (313, x313), (314, x314), (316, x316), (323, x323), (324, x324), (325, x325), (329, x329), (331, x331), (332, x332), (333, (v % 2)), (334, x334), (335, (v / 2 % 2)), (336, x336), (337, x337), (338, x338)] (⟨(v + 1), (S + 1), 540, m, .wbar, false⟩ :: ⟨(v + 1), (S + 1), 546, (m + 1), .wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta, false⟩ :: ⟨(v + 1), (S + 1), 549, (m + 1), .answer (v % 2) v, false⟩ :: ⟨(v + 1), (S + 1), 558, (m + 1), .fence (.proxy (.sp .shared)), false⟩ :: ⟨(v + 1), (S + 1), 559, (m + 1), .fence (.restricted (.sharedCta true)), false⟩ :: ⟨(v + 1), (S + 1), 563, (m + 1), .arrive 0 (backAt (v % 2)) 0 .relaxed .cluster, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ho : field k 1968 4 = 1 := by rw [h.host.order]; simp [ht]
  have hh := h.half
  have hx1 : bits (a v) 0 32 < 4294967296 := bits_lt; have hx2 : bits (a v) 32 16 < 65536 := bits_lt
  refine Go.wbar (pc := 540) h rfl rfl rfl (by omega) rfl ?_
  refine Go.alu (pc := 541) (ns := [(v % 2), 3]) (w := (8 * (v % 2))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 542) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 543) (ns := [(adr (rk k t.1) 0), (8 * (v % 2))]) (w := (adr (rk k t.1) (8 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 544) (ns := [(adr (rk k t.1) (8 * (v % 2))), 208]) (w := (adr (rk k t.1) (8 * (v % 2) + 208))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 545) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 546) (r := (rk k t.1)) (o := (8 * (v % 2) + 208)) (u := (v / 2 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 547) (ns := [(adr (rk k t.1) (8 * (v % 2))), (8 * (v % 2))]) (w := (adr (rk k t.1) (16 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 548) (ns := [(adr (rk k t.1) (16 * (v % 2))), 352]) (w := (adr (rk k t.1) (16 * (v % 2) + 352))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.answer (pc := 549) (s := (v % 2)) (c := v) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) (by unfold respAt; omega)) (by omega) ?_
  refine Go.yes (pc := 550) h rfl rfl rfl ?_
  refine Go.alu (pc := 551) (ns := [1, 0, (ind (more (a v) = true))]) (w := 1) h rfl rfl rfl rfl rfl (selInd (ite_eq_left hy).symm) ?_
  refine Go.overNot (pc := 552) h rfl rfl rfl (ind_ne.2 hy) ?_
  refine Go.overNot (pc := 553) h rfl rfl rfl (ind_ne.2 hy) ?_
  refine Go.overNot (pc := 554) h rfl rfl rfl (ind_ne.2 hy) ?_
  refine Go.field (pc := 555) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
  refine Go.field (pc := 556) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
  refine Go.field (pc := 557) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
  refine Go.fence (pc := 558) h rfl rfl rfl (by omega) nofun ?_
  refine Go.fence (pc := 559) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 560) (ns := [(adr (rk k t.1) (8 * (v % 2))), 224]) (w := (adr (rk k t.1) (8 * (v % 2) + 224))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 561) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 562) (r := (rk k t.1)) (o := (8 * (v % 2) + 224)) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 563) (r := 0) (o := (8 * (v % 2) + 224)) (tx := 0) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v459 =>  ?_
  refine Go.sel (b' := [(10, 262144), (23, x23), (196, x196), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (221, (bits (a v) 48 16)), (222, 0), (281, (field k 1968 4)), (306, x306), (307, x307), (308, x308), (313, x313), (314, x314), (316, x316), (323, x323), (324, x324), (325, x325), (329, x329), (331, x331), (332, x332), (333, (v % 2)), (334, x334), (335, (v / 2 % 2)), (336, x336), (337, x337), (338, x338), (453, 1), (454, (bits (a v) 0 32)), (455, (bits (a v) 32 16))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 564) (ns := [0, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 565) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 618) (ns := [(field k 1968 4), 1]) (w := 0) h rfl rfl rfl rfl rfl (by rw [ho]; rfl) ?_
  refine Go.past (pc := 619) h rfl rfl rfl rfl ?_
  refine Go.known (pc := 620) (o := 1952) (z := 0) h rfl rfl rfl rfl (by decide) (by decide) hh.2.2.2.2.2 ?_
  refine Go.known4 (pc := 621) (o := 1936) (z0 := 2147483648) (z1 := 0) (z2 := 2) (z3 := 2147483648) h rfl rfl rfl rfl (by decide) (by decide) hh.2.1 hh.2.2.1 hh.2.2.2.1 hh.2.2.2.2.1 ?_
  refine Go.known (pc := 622) (o := 1932) (z := 2) h rfl rfl rfl rfl (by decide) (by decide) hh.1 ?_
  refine Go.alu (pc := 623) (ns := [2, 1]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 624) (ns := [(bits (a v) 0 32), 2147483648]) (w := (bits (a v) 0 32 / 2)) h rfl rfl rfl rfl rfl (half (by omega)) ?_
  refine Go.alu (pc := 625) (ns := [(bits (a v) 0 32 / 2), 0]) (w := (bits (a v) 0 32 / 2)) h rfl rfl rfl rfl rfl ((a_shr_div (P := 1) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 626) (ns := [(bits (a v) 0 32), (bits (a v) 0 32 / 2), 0]) (w := (bits (a v) 0 32 / 2)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 627) (ns := [2, 1]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 628) (ns := [(bits (a v) 32 16), 2147483648]) (w := (bits (a v) 32 16 / 2)) h rfl rfl rfl rfl rfl (half (by omega)) ?_
  refine Go.alu (pc := 629) (ns := [(bits (a v) 32 16 / 2), 0]) (w := (bits (a v) 32 16 / 2)) h rfl rfl rfl rfl rfl ((a_shr_div (P := 1) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 630) (ns := [(bits (a v) 32 16), (bits (a v) 32 16 / 2), 0]) (w := (bits (a v) 32 16 / 2)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 631) (ns := [(bits (a v) 32 16 / 2), (bits (a v) 0 32 / 2)]) (w := (ofInt 32 (((bits (a v) 32 16 / 2) : Nat) - ((bits (a v) 0 32 / 2) : Nat) : Int))) h rfl rfl rfl rfl rfl (a_sub ..) ?_
  refine Go.alu (pc := 632) (ns := [(ofInt 32 (((bits (a v) 32 16 / 2) : Nat) - ((bits (a v) 0 32 / 2) : Nat) : Int)), 2, (bits (a v) 0 32)]) (w := ((2 * (bits (a v) 32 16 / 2) + bits (a v) 0 32 % 2))) h rfl rfl rfl rfl rfl (turnd rfl (by omega)) ?_
  refine Go.alu (pc := 633) (ns := [(bits (a v) 0 32 / 2), (bits (a v) 32 16 / 2)]) (w := (ofInt 32 (((bits (a v) 0 32 / 2) : Nat) - ((bits (a v) 32 16 / 2) : Nat) : Int))) h rfl rfl rfl rfl rfl (a_sub ..) ?_
  refine Go.alu (pc := 634) (ns := [(ofInt 32 (((bits (a v) 0 32 / 2) : Nat) - ((bits (a v) 32 16 / 2) : Nat) : Int)), 2, (bits (a v) 32 16)]) (w := ((2 * (bits (a v) 0 32 / 2) + bits (a v) 32 16 % 2))) h rfl rfl rfl rfl rfl (turnd rfl (by omega)) ?_
  refine Go.alu (pc := 635) (ns := [1, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 636) (ns := [((2 * (bits (a v) 32 16 / 2) + bits (a v) 0 32 % 2)), (cx k t.1 % 2)]) (w := (down2 k t.1 a (v + 1))) h rfl rfl rfl rfl rfl (by simp only [a_add, down2, corner, ht, ite_true]) ?_
  refine Go.alu (pc := 637) (ns := [((2 * (bits (a v) 0 32 / 2) + bits (a v) 32 16 % 2)), (cy k t.1 % 2)]) (w := (across2 k t.1 a (v + 1))) h rfl rfl rfl rfl rfl (by simp only [a_add, across2, corner, ht, ite_true]) ?_
  refine Go.alu (pc := 638) (ns := [(v % 2), 1]) (w := ((v % 2) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 639) (ns := [((v % 2) + 1), 2]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.sel (b' := [(10, 262144), (23, x23), (196, x196), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (220, (across2 k t.1 a (v + 1))), (221, (bits (a v) 48 16)), (222, 0), (224, (down2 k t.1 a (v + 1))), (281, (field k 1968 4)), (306, x306), (307, x307), (308, x308), (313, x313), (314, x314), (316, x316), (323, x323), (324, x324), (325, x325), (329, x329), (331, x331), (332, x332), (334, x334), (335, (v / 2 % 2)), (336, x336), (337, x337), (338, x338), (454, ((2 * (bits (a v) 32 16 / 2) + bits (a v) 0 32 % 2))), (455, ((2 * (bits (a v) 0 32 / 2) + bits (a v) 32 16 % 2))), (532, 1), (533, ((v % 2) + 1)), (534, (ind (v % 2 = 1)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 640) (ns := [0, ((v % 2) + 1), (ind (v % 2 = 1))]) (w := ((v + 1) % 2)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 641) (ns := [1, 0, (ind (v % 2 = 1))]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 642) (ns := [(v / 2 % 2), (ind (v % 2 = 1))]) (w := ((v + 1) / 2 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.taken (pc := 643) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(10, 262144), (23, x23), (196, x196), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (220, (across2 k t.1 a (v + 1))), (221, (bits (a v) 48 16)), (222, 0), (224, (down2 k t.1 a (v + 1))), (281, (field k 1968 4)), (306, x306), (307, x307), (308, x308), (313, x313), (314, x314), (316, x316), (323, x323), (324, x324), (325, x325), (329, x329), (331, x331), (332, x332), (333, ((v + 1) % 2)), (334, x334), (335, ((v + 1) / 2 % 2)), (336, x336), (337, x337), (338, x338)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem load_last1 (h : Setup k d) {x23 x196 x221 x306 x307 x308 x313 x314 x316 x323 x324 x325 x329 x331 x332 x334 x336 x337 x338 : Nat} {S v : Nat} (ht : turned k) (hy : ¬more (a v) = true)
    (cont : Go k d t a n 644 (m + 1) 2 q [(332, x332), (336, x336)] F) :
    Go k d t a (n + 52) 540 m 2 q [(10, 262144), (23, x23), (196, x196), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (221, x221), (222, 0), (281, (field k 1968 4)), (306, x306), (307, x307), (308, x308), (313, x313), (314, x314), (316, x316), (323, x323), (324, x324), (325, x325), (329, x329), (331, x331), (332, x332), (333, (v % 2)), (334, x334), (335, (v / 2 % 2)), (336, x336), (337, x337), (338, x338)] (⟨(v + 1), (S + 1), 540, m, .wbar, false⟩ :: ⟨(v + 1), (S + 1), 546, (m + 1), .wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta, false⟩ :: ⟨(v + 1), (S + 1), 549, (m + 1), .answer (v % 2) v, false⟩ :: ⟨(v + 1), (S + 1), 558, (m + 1), .fence (.proxy (.sp .shared)), false⟩ :: ⟨(v + 1), (S + 1), 559, (m + 1), .fence (.restricted (.sharedCta true)), false⟩ :: ⟨(v + 1), (S + 1), 563, (m + 1), .arrive 0 (backAt (v % 2)) 0 .relaxed .cluster, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ho : field k 1968 4 = 1 := by rw [h.host.order]; simp [ht]
  have hh := h.half
  refine Go.wbar (pc := 540) h rfl rfl rfl (by omega) rfl ?_
  refine Go.alu (pc := 541) (ns := [(v % 2), 3]) (w := (8 * (v % 2))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 542) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 543) (ns := [(adr (rk k t.1) 0), (8 * (v % 2))]) (w := (adr (rk k t.1) (8 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 544) (ns := [(adr (rk k t.1) (8 * (v % 2))), 208]) (w := (adr (rk k t.1) (8 * (v % 2) + 208))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 545) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 546) (r := (rk k t.1)) (o := (8 * (v % 2) + 208)) (u := (v / 2 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 547) (ns := [(adr (rk k t.1) (8 * (v % 2))), (8 * (v % 2))]) (w := (adr (rk k t.1) (16 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 548) (ns := [(adr (rk k t.1) (16 * (v % 2))), 352]) (w := (adr (rk k t.1) (16 * (v % 2) + 352))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.answer (pc := 549) (s := (v % 2)) (c := v) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) (by unfold respAt; omega)) (by omega) ?_
  refine Go.yes (pc := 550) h rfl rfl rfl ?_
  refine Go.alu (pc := 551) (ns := [1, 0, (ind (more (a v) = true))]) (w := 0) h rfl rfl rfl rfl rfl (selInd (ite_eq_right hy).symm) ?_
  refine Go.movNot (pc := 552) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.movNot (pc := 553) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.movNot (pc := 554) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.past (pc := 555) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.past (pc := 556) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.past (pc := 557) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.fence (pc := 558) h rfl rfl rfl (by omega) nofun ?_
  refine Go.fence (pc := 559) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 560) (ns := [(adr (rk k t.1) (8 * (v % 2))), 224]) (w := (adr (rk k t.1) (8 * (v % 2) + 224))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 561) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 562) (r := (rk k t.1)) (o := (8 * (v % 2) + 224)) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 563) (r := 0) (o := (8 * (v % 2) + 224)) (tx := 0) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v459 =>  ?_
  refine Go.sel (b' := [(10, 262144), (23, x23), (196, x196), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (221, 0), (222, 0), (281, (field k 1968 4)), (306, x306), (307, x307), (308, x308), (313, x313), (314, x314), (316, x316), (323, x323), (324, x324), (325, x325), (329, x329), (331, x331), (332, x332), (333, (v % 2)), (334, x334), (335, (v / 2 % 2)), (336, x336), (337, x337), (338, x338), (453, 0), (454, 0), (455, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 564) (ns := [0, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 565) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 618) (ns := [(field k 1968 4), 1]) (w := 0) h rfl rfl rfl rfl rfl (by rw [ho]; rfl) ?_
  refine Go.past (pc := 619) h rfl rfl rfl rfl ?_
  refine Go.known (pc := 620) (o := 1952) (z := 0) h rfl rfl rfl rfl (by decide) (by decide) hh.2.2.2.2.2 ?_
  refine Go.known4 (pc := 621) (o := 1936) (z0 := 2147483648) (z1 := 0) (z2 := 2) (z3 := 2147483648) h rfl rfl rfl rfl (by decide) (by decide) hh.2.1 hh.2.2.1 hh.2.2.2.1 hh.2.2.2.2.1 ?_
  refine Go.known (pc := 622) (o := 1932) (z := 2) h rfl rfl rfl rfl (by decide) (by decide) hh.1 ?_
  refine Go.alu (pc := 623) (ns := [2, 1]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 624) (ns := [0, 2147483648]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 625) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 626) (ns := [0, 0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 627) (ns := [2, 1]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 628) (ns := [0, 2147483648]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 629) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 630) (ns := [0, 0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 631) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 632) (ns := [0, 2, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 633) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 634) (ns := [0, 2, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 635) (ns := [0, 1]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 636) (ns := [0, (cx k t.1 % 2)]) (w := (cx k t.1 % 2)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 637) (ns := [0, (cy k t.1 % 2)]) (w := (cy k t.1 % 2)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 638) (ns := [(v % 2), 1]) (w := ((v % 2) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 639) (ns := [((v % 2) + 1), 2]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.sel (b' := [(10, 262144), (23, x23), (196, x196), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (220, (cy k t.1 % 2)), (221, 0), (222, 0), (224, (cx k t.1 % 2)), (281, (field k 1968 4)), (306, x306), (307, x307), (308, x308), (313, x313), (314, x314), (316, x316), (323, x323), (324, x324), (325, x325), (329, x329), (331, x331), (332, x332), (334, x334), (335, (v / 2 % 2)), (336, x336), (337, x337), (338, x338), (454, 0), (455, 0), (532, 0), (533, ((v % 2) + 1)), (534, (ind (v % 2 = 1)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 640) (ns := [0, ((v % 2) + 1), (ind (v % 2 = 1))]) (w := ((v + 1) % 2)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 641) (ns := [1, 0, (ind (v % 2 = 1))]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 642) (ns := [(v / 2 % 2), (ind (v % 2 = 1))]) (w := ((v + 1) / 2 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.past (pc := 643) h rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(332, x332), (336, x336)]) ⟨rfl, rfl, trivial⟩ ?_
  exact cont

theorem load_read0 (h : Setup k d) {x23 x196 x221 x306 x307 x308 x313 x314 x316 x323 x324 x325 x329 x331 x332 x334 x336 x337 x338 : Nat} {S v : Nat} (ht : ¬turned k) (hy : more (a v) = true)
    (cont : Go k d t a n 403 (m + 1) 2 q [(10, 262144), (23, x23), (196, x196), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (220, (across2 k t.1 a (v + 1))), (221, (bits (a v) 48 16)), (222, 0), (224, (down2 k t.1 a (v + 1))), (281, (field k 1968 4)), (306, x306), (307, x307), (308, x308), (313, x313), (314, x314), (316, x316), (323, x323), (324, x324), (325, x325), (329, x329), (331, x331), (332, x332), (333, ((v + 1) % 2)), (334, x334), (335, ((v + 1) / 2 % 2)), (336, x336), (337, x337), (338, x338)] F) :
    Go k d t a (n + 37) 540 m 2 q [(10, 262144), (23, x23), (196, x196), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (221, x221), (222, 0), (281, (field k 1968 4)), (306, x306), (307, x307), (308, x308), (313, x313), (314, x314), (316, x316), (323, x323), (324, x324), (325, x325), (329, x329), (331, x331), (332, x332), (333, (v % 2)), (334, x334), (335, (v / 2 % 2)), (336, x336), (337, x337), (338, x338)] (⟨(v + 1), (S + 1), 540, m, .wbar, false⟩ :: ⟨(v + 1), (S + 1), 546, (m + 1), .wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta, false⟩ :: ⟨(v + 1), (S + 1), 549, (m + 1), .answer (v % 2) v, false⟩ :: ⟨(v + 1), (S + 1), 558, (m + 1), .fence (.proxy (.sp .shared)), false⟩ :: ⟨(v + 1), (S + 1), 559, (m + 1), .fence (.restricted (.sharedCta true)), false⟩ :: ⟨(v + 1), (S + 1), 563, (m + 1), .arrive 0 (backAt (v % 2)) 0 .relaxed .cluster, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ho : field k 1968 4 = 0 := by rw [h.host.order]; simp [ht]
  have hh := h.half
  have hx1 : bits (a v) 0 32 < 4294967296 := bits_lt; have hx2 : bits (a v) 32 16 < 65536 := bits_lt
  refine Go.wbar (pc := 540) h rfl rfl rfl (by omega) rfl ?_
  refine Go.alu (pc := 541) (ns := [(v % 2), 3]) (w := (8 * (v % 2))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 542) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 543) (ns := [(adr (rk k t.1) 0), (8 * (v % 2))]) (w := (adr (rk k t.1) (8 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 544) (ns := [(adr (rk k t.1) (8 * (v % 2))), 208]) (w := (adr (rk k t.1) (8 * (v % 2) + 208))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 545) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 546) (r := (rk k t.1)) (o := (8 * (v % 2) + 208)) (u := (v / 2 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 547) (ns := [(adr (rk k t.1) (8 * (v % 2))), (8 * (v % 2))]) (w := (adr (rk k t.1) (16 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 548) (ns := [(adr (rk k t.1) (16 * (v % 2))), 352]) (w := (adr (rk k t.1) (16 * (v % 2) + 352))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.answer (pc := 549) (s := (v % 2)) (c := v) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) (by unfold respAt; omega)) (by omega) ?_
  refine Go.yes (pc := 550) h rfl rfl rfl ?_
  refine Go.alu (pc := 551) (ns := [1, 0, (ind (more (a v) = true))]) (w := 1) h rfl rfl rfl rfl rfl (selInd (ite_eq_left hy).symm) ?_
  refine Go.overNot (pc := 552) h rfl rfl rfl (ind_ne.2 hy) ?_
  refine Go.overNot (pc := 553) h rfl rfl rfl (ind_ne.2 hy) ?_
  refine Go.overNot (pc := 554) h rfl rfl rfl (ind_ne.2 hy) ?_
  refine Go.field (pc := 555) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
  refine Go.field (pc := 556) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
  refine Go.field (pc := 557) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
  refine Go.fence (pc := 558) h rfl rfl rfl (by omega) nofun ?_
  refine Go.fence (pc := 559) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 560) (ns := [(adr (rk k t.1) (8 * (v % 2))), 224]) (w := (adr (rk k t.1) (8 * (v % 2) + 224))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 561) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 562) (r := (rk k t.1)) (o := (8 * (v % 2) + 224)) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 563) (r := 0) (o := (8 * (v % 2) + 224)) (tx := 0) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v459 =>  ?_
  refine Go.sel (b' := [(10, 262144), (23, x23), (196, x196), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (221, (bits (a v) 48 16)), (222, 0), (281, (field k 1968 4)), (306, x306), (307, x307), (308, x308), (313, x313), (314, x314), (316, x316), (323, x323), (324, x324), (325, x325), (329, x329), (331, x331), (332, x332), (333, (v % 2)), (334, x334), (335, (v / 2 % 2)), (336, x336), (337, x337), (338, x338), (453, 1), (454, (bits (a v) 0 32)), (455, (bits (a v) 32 16))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 564) (ns := [0, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 565) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 618) (ns := [(field k 1968 4), 1]) (w := 1) h rfl rfl rfl rfl rfl (by rw [ho]; rfl) ?_
  refine Go.taken (pc := 619) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 635) (ns := [1, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 636) (ns := [(bits (a v) 0 32), (cx k t.1 % 2)]) (w := (down2 k t.1 a (v + 1))) h rfl rfl rfl rfl rfl (by simp only [a_add, down2, corner, ht, ite_false]) ?_
  refine Go.alu (pc := 637) (ns := [(bits (a v) 32 16), (cy k t.1 % 2)]) (w := (across2 k t.1 a (v + 1))) h rfl rfl rfl rfl rfl (by simp only [a_add, across2, corner, ht, ite_false]) ?_
  refine Go.alu (pc := 638) (ns := [(v % 2), 1]) (w := ((v % 2) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 639) (ns := [((v % 2) + 1), 2]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 640) (ns := [0, ((v % 2) + 1), (ind (v % 2 = 1))]) (w := ((v + 1) % 2)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 641) (ns := [1, 0, (ind (v % 2 = 1))]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 642) (ns := [(v / 2 % 2), (ind (v % 2 = 1))]) (w := ((v + 1) / 2 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.taken (pc := 643) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(10, 262144), (23, x23), (196, x196), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (220, (across2 k t.1 a (v + 1))), (221, (bits (a v) 48 16)), (222, 0), (224, (down2 k t.1 a (v + 1))), (281, (field k 1968 4)), (306, x306), (307, x307), (308, x308), (313, x313), (314, x314), (316, x316), (323, x323), (324, x324), (325, x325), (329, x329), (331, x331), (332, x332), (333, ((v + 1) % 2)), (334, x334), (335, ((v + 1) / 2 % 2)), (336, x336), (337, x337), (338, x338)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem load_last0 (h : Setup k d) {x23 x196 x221 x306 x307 x308 x313 x314 x316 x323 x324 x325 x329 x331 x332 x334 x336 x337 x338 : Nat} {S v : Nat} (ht : ¬turned k) (hy : ¬more (a v) = true)
    (cont : Go k d t a n 644 (m + 1) 2 q [(332, x332), (336, x336)] F) :
    Go k d t a (n + 37) 540 m 2 q [(10, 262144), (23, x23), (196, x196), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (221, x221), (222, 0), (281, (field k 1968 4)), (306, x306), (307, x307), (308, x308), (313, x313), (314, x314), (316, x316), (323, x323), (324, x324), (325, x325), (329, x329), (331, x331), (332, x332), (333, (v % 2)), (334, x334), (335, (v / 2 % 2)), (336, x336), (337, x337), (338, x338)] (⟨(v + 1), (S + 1), 540, m, .wbar, false⟩ :: ⟨(v + 1), (S + 1), 546, (m + 1), .wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta, false⟩ :: ⟨(v + 1), (S + 1), 549, (m + 1), .answer (v % 2) v, false⟩ :: ⟨(v + 1), (S + 1), 558, (m + 1), .fence (.proxy (.sp .shared)), false⟩ :: ⟨(v + 1), (S + 1), 559, (m + 1), .fence (.restricted (.sharedCta true)), false⟩ :: ⟨(v + 1), (S + 1), 563, (m + 1), .arrive 0 (backAt (v % 2)) 0 .relaxed .cluster, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ho : field k 1968 4 = 0 := by rw [h.host.order]; simp [ht]
  have hh := h.half
  refine Go.wbar (pc := 540) h rfl rfl rfl (by omega) rfl ?_
  refine Go.alu (pc := 541) (ns := [(v % 2), 3]) (w := (8 * (v % 2))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 542) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 543) (ns := [(adr (rk k t.1) 0), (8 * (v % 2))]) (w := (adr (rk k t.1) (8 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 544) (ns := [(adr (rk k t.1) (8 * (v % 2))), 208]) (w := (adr (rk k t.1) (8 * (v % 2) + 208))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 545) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 546) (r := (rk k t.1)) (o := (8 * (v % 2) + 208)) (u := (v / 2 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 547) (ns := [(adr (rk k t.1) (8 * (v % 2))), (8 * (v % 2))]) (w := (adr (rk k t.1) (16 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 548) (ns := [(adr (rk k t.1) (16 * (v % 2))), 352]) (w := (adr (rk k t.1) (16 * (v % 2) + 352))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.answer (pc := 549) (s := (v % 2)) (c := v) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) (by unfold respAt; omega)) (by omega) ?_
  refine Go.yes (pc := 550) h rfl rfl rfl ?_
  refine Go.alu (pc := 551) (ns := [1, 0, (ind (more (a v) = true))]) (w := 0) h rfl rfl rfl rfl rfl (selInd (ite_eq_right hy).symm) ?_
  refine Go.movNot (pc := 552) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.movNot (pc := 553) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.movNot (pc := 554) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.past (pc := 555) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.past (pc := 556) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.past (pc := 557) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.fence (pc := 558) h rfl rfl rfl (by omega) nofun ?_
  refine Go.fence (pc := 559) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 560) (ns := [(adr (rk k t.1) (8 * (v % 2))), 224]) (w := (adr (rk k t.1) (8 * (v % 2) + 224))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 561) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 562) (r := (rk k t.1)) (o := (8 * (v % 2) + 224)) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 563) (r := 0) (o := (8 * (v % 2) + 224)) (tx := 0) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v459 =>  ?_
  refine Go.sel (b' := [(10, 262144), (23, x23), (196, x196), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (221, 0), (222, 0), (281, (field k 1968 4)), (306, x306), (307, x307), (308, x308), (313, x313), (314, x314), (316, x316), (323, x323), (324, x324), (325, x325), (329, x329), (331, x331), (332, x332), (333, (v % 2)), (334, x334), (335, (v / 2 % 2)), (336, x336), (337, x337), (338, x338), (453, 0), (454, 0), (455, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 564) (ns := [0, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 565) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 618) (ns := [(field k 1968 4), 1]) (w := 1) h rfl rfl rfl rfl rfl (by rw [ho]; rfl) ?_
  refine Go.taken (pc := 619) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 635) (ns := [0, 1]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 636) (ns := [0, (cx k t.1 % 2)]) (w := (cx k t.1 % 2)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 637) (ns := [0, (cy k t.1 % 2)]) (w := (cy k t.1 % 2)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 638) (ns := [(v % 2), 1]) (w := ((v % 2) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 639) (ns := [((v % 2) + 1), 2]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 640) (ns := [0, ((v % 2) + 1), (ind (v % 2 = 1))]) (w := ((v + 1) % 2)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 641) (ns := [1, 0, (ind (v % 2 = 1))]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 642) (ns := [(v / 2 % 2), (ind (v % 2 = 1))]) (w := ((v + 1) / 2 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.past (pc := 643) h rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(332, x332), (336, x336)]) ⟨rfl, rfl, trivial⟩ ?_
  exact cont

theorem load_in1 (h : Setup k d) {x8 x9 : Nat}
    (cont : Go k d t a n 403 m 2 q [(10, 262144), (23, (rk k t.1)), (196, ((5 * 2 ^ (rk k t.1 % 2)))), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (220, (across2 k t.1 (fun _ => 0) 0)), (221, 0), (222, 0), (224, (down2 k t.1 (fun _ => 0) 0)), (281, (field k 1968 4)), (306, (steps k)), (307, (min (steps k) 8)), (308, ((K k) + 254)), (313, 4398046773376), (314, 4398046773632), (316, (adr (rk k t.1) (8192 * (rk k t.1 / 2)))), (323, (min (steps k) 8)), (324, (steps k - min (steps k) 8)), (325, ((4294967297 - min (steps k) 8) % 4294967296)), (329, (128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (331, (64 * (rk k t.1 % 2))), (332, 1), (333, 0), (334, 0), (335, 0), (336, 0), (337, 0), (338, 1)] F) :
    Go k d t a (n + 40) 363 m 2 q [(8, x8), (9, x9), (10, 262144), (13, (K k)), (23, (rk k t.1)), (194, (cx k t.1)), (196, ((5 * 2 ^ (rk k t.1 % 2)))), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (220, (across2 k t.1 (fun _ => 0) 0)), (221, 0), (222, 0), (224, (down2 k t.1 (fun _ => 0) 0)), (281, (field k 1968 4)), (299, 0), (52, 1)] F := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  have hpl := (h.place t.1.isLt).2.2.2
  refine Go.past (pc := 363) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 364) (ns := [(rk k t.1), 12]) (w := (4096 * (rk k t.1))) h rfl rfl rfl rfl rfl ((a_shl (P := 4096) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 365) (ns := [(4096 * (rk k t.1)), 8192]) (w := (8192 * (rk k t.1 / 2))) h rfl rfl rfl rfl rfl ((a_bit (k := 13) rfl (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 366) (ns := [(K k), 127]) (w := ((K k) + 127)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 367) (ns := [((K k) + 127), 31]) (w := 0) h rfl rfl rfl rfl rfl (a_sar (P := 2 ^ 31) (by omega) (by decide) (by omega)) ?_
  refine Go.alu (pc := 368) (ns := [0, 25]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 369) (ns := [((K k) + 127), 0]) (w := ((K k) + 127)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 370) (ns := [((K k) + 127), 7]) (w := (steps k)) h rfl rfl rfl rfl rfl (a_sar (P := 128) (by omega) (by decide) (by unfold steps; omega)) ?_
  refine Go.alu (pc := 371) (ns := [(steps k), 8]) (w := (min (steps k) 8)) h rfl rfl rfl rfl rfl ((a_min (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 372) (ns := [(K k), 254]) (w := ((K k) + 254)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 373) (ns := [262144, 0]) (w := 262144) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 374) (ns := [262144, 16777216]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 375) (ns := [262144, 4398046511104]) (w := 4398046773248) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 376) (ns := [4398046773248, 18446744073709551615, 1]) (w := 4398046773248) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 377) (ns := [4398046773248, 128]) (w := 4398046773376) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 378) (ns := [4398046773248, 384]) (w := 4398046773632) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 379) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 380) (ns := [(adr (rk k t.1) 0), (8192 * (rk k t.1 / 2))]) (w := (adr (rk k t.1) (8192 * (rk k t.1 / 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 381) (ns := [x8]) (w := x8) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 382) (ns := [x9]) (w := x9) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 383) (ns := [(K k), 4294967295]) (w := (K k - 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 384) (ns := [(K k - 1), 4294967041]) (w := 1) h rfl rfl rfl rfl rfl ((a_ltu ..).trans (ind_one (by omega))) ?_
  refine Go.alu (pc := 385) (ns := [4294967295, 0, 1]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 386) (ns := [(min (steps k) 8), 4294967295]) (w := (min (steps k) 8 - 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.sel (b' := [(10, 262144), (23, (rk k t.1)), (52, 1), (194, (cx k t.1)), (196, ((5 * 2 ^ (rk k t.1 % 2)))), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (220, (across2 k t.1 (fun _ => 0) 0)), (221, 0), (222, 0), (224, (down2 k t.1 (fun _ => 0) 0)), (281, (field k 1968 4)), (301, (8192 * (rk k t.1 / 2))), (306, (steps k)), (307, (min (steps k) 8)), (308, ((K k) + 254)), (313, 4398046773376), (314, 4398046773632), (316, (adr (rk k t.1) (8192 * (rk k t.1 / 2)))), (322, (min (steps k) 8 - 1))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 387) (ns := [(min (steps k) 8 - 1), 1]) (w := (min (steps k) 8)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 388) (ns := [(steps k), (min (steps k) 8)]) (w := (steps k - min (steps k) 8)) h rfl rfl rfl rfl rfl ((a_sub_nat (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 389) (ns := [(min (steps k) 8 - 1)]) (w := ((4294967297 - min (steps k) 8) % 4294967296)) h rfl rfl rfl rfl rfl (a_neg (by omega) (by omega)) ?_
  refine Go.alu (pc := 390) (ns := [(8192 * (rk k t.1 / 2)), 7]) (w := (64 * (rk k t.1 / 2))) h rfl rfl rfl rfl rfl ((a_shr_div (P := 128) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 391) (ns := [(cx k t.1), 7]) (w := ((cx k t.1 * 128 % 2 ^ 32))) h rfl rfl rfl rfl rfl ((a_shl (P := 128) (by decide)).trans rfl) ?_
  refine Go.alu (pc := 392) (ns := [((cx k t.1 * 128 % 2 ^ 32)), 128]) (w := (128 * (rk k t.1 % 2))) h rfl rfl rfl rfl rfl ((a_bit (k := 7) rfl (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 393) (ns := [(64 * (rk k t.1 / 2)), (128 * (rk k t.1 % 2))]) (w := (128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))) h rfl rfl rfl rfl rfl (above (j := 7) (by omega) (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 394) (ns := [(cx k t.1), 6]) (w := ((cx k t.1 * 64 % 2 ^ 32))) h rfl rfl rfl rfl rfl ((a_shl (P := 64) (by decide)).trans rfl) ?_
  refine Go.alu (pc := 395) (ns := [((cx k t.1 * 64 % 2 ^ 32)), 64]) (w := (64 * (rk k t.1 % 2))) h rfl rfl rfl rfl rfl ((a_bit (k := 6) rfl (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 396) (ns := [1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 397) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 398) (ns := [1]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 399) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 400) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 401) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 402) (ns := [1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(10, 262144), (23, (rk k t.1)), (196, ((5 * 2 ^ (rk k t.1 % 2)))), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (220, (across2 k t.1 (fun _ => 0) 0)), (221, 0), (222, 0), (224, (down2 k t.1 (fun _ => 0) 0)), (281, (field k 1968 4)), (306, (steps k)), (307, (min (steps k) 8)), (308, ((K k) + 254)), (313, 4398046773376), (314, 4398046773632), (316, (adr (rk k t.1) (8192 * (rk k t.1 / 2)))), (323, (min (steps k) 8)), (324, (steps k - min (steps k) 8)), (325, ((4294967297 - min (steps k) 8) % 4294967296)), (329, (128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (331, (64 * (rk k t.1 % 2))), (332, 1), (333, 0), (334, 0), (335, 0), (336, 0), (337, 0), (338, 1)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem load_in0 (h : Setup k d) {x8 x9 : Nat}
    (cont : Go k d t a n 403 m 2 q [(10, 262144), (23, (rk k t.1)), (196, ((5 * 2 ^ (rk k t.1 % 2)))), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (220, (across2 k t.1 (fun _ => 0) 0)), (221, 0), (222, 0), (224, (down2 k t.1 (fun _ => 0) 0)), (281, (field k 1968 4)), (306, (steps k)), (307, (min (steps k) 8)), (308, ((K k) + 254)), (313, 4398046773376), (314, 4398046773632), (316, (adr (rk k t.1) (8192 * (rk k t.1 / 2)))), (323, (min (steps k) 8)), (324, (steps k - min (steps k) 8)), (325, ((4294967297 - min (steps k) 8) % 4294967296)), (329, (128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (331, (64 * (rk k t.1 % 2))), (332, 1), (333, 0), (334, 1), (335, 0), (336, 0), (337, 0), (338, 1)] F) :
    Go k d t a (n + 40) 363 m 2 q [(8, x8), (9, x9), (10, 262144), (13, (K k)), (23, (rk k t.1)), (194, (cx k t.1)), (196, ((5 * 2 ^ (rk k t.1 % 2)))), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (220, (across2 k t.1 (fun _ => 0) 0)), (221, 0), (222, 0), (224, (down2 k t.1 (fun _ => 0) 0)), (281, (field k 1968 4)), (299, 0), (52, 0)] F := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  have hpl := (h.place t.1.isLt).2.2.2
  refine Go.past (pc := 363) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 364) (ns := [(rk k t.1), 12]) (w := (4096 * (rk k t.1))) h rfl rfl rfl rfl rfl ((a_shl (P := 4096) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 365) (ns := [(4096 * (rk k t.1)), 8192]) (w := (8192 * (rk k t.1 / 2))) h rfl rfl rfl rfl rfl ((a_bit (k := 13) rfl (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 366) (ns := [(K k), 127]) (w := ((K k) + 127)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 367) (ns := [((K k) + 127), 31]) (w := 0) h rfl rfl rfl rfl rfl (a_sar (P := 2 ^ 31) (by omega) (by decide) (by omega)) ?_
  refine Go.alu (pc := 368) (ns := [0, 25]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 369) (ns := [((K k) + 127), 0]) (w := ((K k) + 127)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 370) (ns := [((K k) + 127), 7]) (w := (steps k)) h rfl rfl rfl rfl rfl (a_sar (P := 128) (by omega) (by decide) (by unfold steps; omega)) ?_
  refine Go.alu (pc := 371) (ns := [(steps k), 8]) (w := (min (steps k) 8)) h rfl rfl rfl rfl rfl ((a_min (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 372) (ns := [(K k), 254]) (w := ((K k) + 254)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 373) (ns := [262144, 0]) (w := 262144) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 374) (ns := [262144, 16777216]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 375) (ns := [262144, 4398046511104]) (w := 4398046773248) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 376) (ns := [4398046773248, 18446744073709551615, 1]) (w := 4398046773248) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 377) (ns := [4398046773248, 128]) (w := 4398046773376) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 378) (ns := [4398046773248, 384]) (w := 4398046773632) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 379) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 380) (ns := [(adr (rk k t.1) 0), (8192 * (rk k t.1 / 2))]) (w := (adr (rk k t.1) (8192 * (rk k t.1 / 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 381) (ns := [x8]) (w := x8) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 382) (ns := [x9]) (w := x9) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 383) (ns := [(K k), 4294967295]) (w := (K k - 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 384) (ns := [(K k - 1), 4294967041]) (w := 1) h rfl rfl rfl rfl rfl ((a_ltu ..).trans (ind_one (by omega))) ?_
  refine Go.alu (pc := 385) (ns := [4294967295, 0, 1]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 386) (ns := [(min (steps k) 8), 4294967295]) (w := (min (steps k) 8 - 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.sel (b' := [(10, 262144), (23, (rk k t.1)), (52, 0), (194, (cx k t.1)), (196, ((5 * 2 ^ (rk k t.1 % 2)))), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (220, (across2 k t.1 (fun _ => 0) 0)), (221, 0), (222, 0), (224, (down2 k t.1 (fun _ => 0) 0)), (281, (field k 1968 4)), (301, (8192 * (rk k t.1 / 2))), (306, (steps k)), (307, (min (steps k) 8)), (308, ((K k) + 254)), (313, 4398046773376), (314, 4398046773632), (316, (adr (rk k t.1) (8192 * (rk k t.1 / 2)))), (322, (min (steps k) 8 - 1))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 387) (ns := [(min (steps k) 8 - 1), 1]) (w := (min (steps k) 8)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 388) (ns := [(steps k), (min (steps k) 8)]) (w := (steps k - min (steps k) 8)) h rfl rfl rfl rfl rfl ((a_sub_nat (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 389) (ns := [(min (steps k) 8 - 1)]) (w := ((4294967297 - min (steps k) 8) % 4294967296)) h rfl rfl rfl rfl rfl (a_neg (by omega) (by omega)) ?_
  refine Go.alu (pc := 390) (ns := [(8192 * (rk k t.1 / 2)), 7]) (w := (64 * (rk k t.1 / 2))) h rfl rfl rfl rfl rfl ((a_shr_div (P := 128) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 391) (ns := [(cx k t.1), 7]) (w := ((cx k t.1 * 128 % 2 ^ 32))) h rfl rfl rfl rfl rfl ((a_shl (P := 128) (by decide)).trans rfl) ?_
  refine Go.alu (pc := 392) (ns := [((cx k t.1 * 128 % 2 ^ 32)), 128]) (w := (128 * (rk k t.1 % 2))) h rfl rfl rfl rfl rfl ((a_bit (k := 7) rfl (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 393) (ns := [(64 * (rk k t.1 / 2)), (128 * (rk k t.1 % 2))]) (w := (128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))) h rfl rfl rfl rfl rfl (above (j := 7) (by omega) (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 394) (ns := [(cx k t.1), 6]) (w := ((cx k t.1 * 64 % 2 ^ 32))) h rfl rfl rfl rfl rfl ((a_shl (P := 64) (by decide)).trans rfl) ?_
  refine Go.alu (pc := 395) (ns := [((cx k t.1 * 64 % 2 ^ 32)), 64]) (w := (64 * (rk k t.1 % 2))) h rfl rfl rfl rfl rfl ((a_bit (k := 6) rfl (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 396) (ns := [1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 397) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 398) (ns := [0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 399) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 400) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 401) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 402) (ns := [1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(10, 262144), (23, (rk k t.1)), (196, ((5 * 2 ^ (rk k t.1 % 2)))), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (220, (across2 k t.1 (fun _ => 0) 0)), (221, 0), (222, 0), (224, (down2 k t.1 (fun _ => 0) 0)), (281, (field k 1968 4)), (306, (steps k)), (307, (min (steps k) 8)), (308, ((K k) + 254)), (313, 4398046773376), (314, 4398046773632), (316, (adr (rk k t.1) (8192 * (rk k t.1 / 2)))), (323, (min (steps k) 8)), (324, (steps k - min (steps k) 8)), (325, ((4294967297 - min (steps k) 8) % 4294967296)), (329, (128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (331, (64 * (rk k t.1 % 2))), (332, 1), (333, 0), (334, 1), (335, 0), (336, 0), (337, 0), (338, 1)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem load_head1 (h : Setup k d) {x10 x196 x197 x198 x221 x222 x281 x306 x307 x313 x314 x316 x323 x324 x333 x334 x335 : Nat} {v g : Nat} (hr : (rk k t.1) = 0)
    (cont : Go k d t a n 437 m 2 q [(10, x10), (23, (rk k t.1)), (196, x196), (197, x197), (198, x198), (221, x221), (222, x222), (281, x281), (306, x306), (307, x307), (308, ((K k) + 254)), (313, x313), (314, x314), (316, x316), (323, x323), (324, x324), (325, ((4294967297 - min (steps k) 8) % 4294967296)), (329, (128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (331, (64 * (rk k t.1 % 2))), (332, (1 - g / 8 % 2)), (333, x333), (334, x334), (335, x335), (337, ((v + 1) % 2)), (338, (1 - (v + 1) / 2 % 2)), (356, ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (358, ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2))), (366, 0), (367, ((4294967297 - min (steps k) 8) % 4294967296)), (368, (g % 8))] F) :
    Go k d t a (n + 34) 403 m 2 q [(10, x10), (23, (rk k t.1)), (196, x196), (197, x197), (198, x198), (220, (across2 k t.1 a v)), (221, x221), (222, x222), (224, (down2 k t.1 a v)), (281, x281), (306, x306), (307, x307), (308, ((K k) + 254)), (313, x313), (314, x314), (316, x316), (323, x323), (324, x324), (325, ((4294967297 - min (steps k) 8) % 4294967296)), (329, (128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (331, (64 * (rk k t.1 % 2))), (332, (1 - g / 8 % 2)), (333, x333), (334, x334), (335, x335), (336, (g % 8)), (337, (v % 2)), (338, (1 - v / 2 % 2))] (⟨(v + 1), 0, 410, m, .wait (askedAt (v % 2)) (odd (v / 2)) .acquire .cta, false⟩ :: ⟨(v + 1), 0, 412, m, .arrive 0 (goAt (v % 2)) 0 .release .cta, false⟩ :: ⟨(v + 1), 0, 430, m, .query (emptyAt (g % 8)) (odd (g / 8)) .cta, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  have hfr : firstRow k t.1 a v % 256 = 0 ∧ firstRow k t.1 a v < 4294967296 := first_row
  have hfc : firstCol k t.1 a v % 128 = 0 ∧ firstCol k t.1 a v < 4294967296 := first_col
  have hdv : (down2 k t.1 a v) < 4294967296 := Nat.mod_lt _ (by decide)
  refine Go.alu (pc := 403) (ns := [(rk k t.1), 0]) (w := (ind (¬(rk k t.1) = 0))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.past (pc := 404) h rfl rfl rfl (ind_zero (not_not_intro hr)) ?_
  refine Go.alu (pc := 405) (ns := [(v % 2), 3]) (w := (8 * (v % 2))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 406) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 407) (ns := [(adr (rk k t.1) 0), (8 * (v % 2))]) (w := (adr (rk k t.1) (8 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 408) (ns := [(adr (rk k t.1) (8 * (v % 2))), 320]) (w := (adr (rk k t.1) (8 * (v % 2) + 320))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 409) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 410) (r := (rk k t.1)) (o := (8 * (v % 2) + 320)) (u := (1 - v / 2 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 411) (ns := [(adr (rk k t.1) (8 * (v % 2))), 304]) (w := (adr (rk k t.1) (8 * (v % 2) + 304))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.arrive (pc := 412) (r := (rk k t.1)) (o := (8 * (v % 2) + 304)) (tx := 0) h rfl rfl rfl (by omega) (.inl ⟨rfl, rfl⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) hr.symm (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v347 =>  ?_
  refine Go.alu (pc := 413) (ns := [(v % 2), 1]) (w := ((v % 2) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 414) (ns := [((v % 2) + 1), 2]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 415) (ns := [0, ((v % 2) + 1), (ind (v % 2 = 1))]) (w := ((v + 1) % 2)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 416) (ns := [1, 0, (ind (v % 2 = 1))]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 417) (ns := [(1 - v / 2 % 2), (ind (v % 2 = 1))]) (w := (1 - (v + 1) / 2 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 418) (ns := [((K k) + 254), 255]) (w := 0) h rfl rfl rfl rfl rfl ((a_ltu ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 419) (ns := [(down2 k t.1 a v), 31]) (w := ((down2 k t.1 a v) / 2 ^ 31)) h rfl rfl rfl rfl rfl ((a_shr_div (P := 2147483648) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 420) (ns := [(down2 k t.1 a v), ((down2 k t.1 a v) / 2 ^ 31)]) (w := (((down2 k t.1 a v) + (down2 k t.1 a v) / 2 ^ 31) % 2 ^ 32)) h rfl rfl rfl rfl rfl (a_add ..) ?_
  refine Go.alu (pc := 421) (ns := [(((down2 k t.1 a v) + (down2 k t.1 a v) / 2 ^ 31) % 2 ^ 32), 7]) (w := (((((down2 k t.1 a v) + (down2 k t.1 a v) / 2 ^ 31) % 2 ^ 32) * 128 % 2 ^ 32))) h rfl rfl rfl rfl rfl (a_shl (P := 128) (by decide)) ?_
  refine Go.alu (pc := 422) (ns := [(((((down2 k t.1 a v) + (down2 k t.1 a v) / 2 ^ 31) % 2 ^ 32) * 128 % 2 ^ 32)), 4294967040]) (w := (firstRow k t.1 a v)) h rfl rfl rfl rfl rfl ((highs (by omega)).trans rfl) ?_
  refine Go.alu (pc := 423) (ns := [(128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2)), (firstRow k t.1 a v)]) (w := ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))) h rfl rfl rfl rfl rfl (above (j := 8) (by omega) (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 424) (ns := [(across2 k t.1 a v), 7]) (w := (firstCol k t.1 a v)) h rfl rfl rfl rfl rfl ((a_shl (P := 128) (by decide)).trans rfl) ?_
  refine Go.alu (pc := 425) (ns := [(firstCol k t.1 a v), (64 * (rk k t.1 % 2))]) (w := ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2))) h rfl rfl rfl rfl rfl (below (j := 7) (by omega) (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 426) (ns := [(g % 8), 3]) (w := (8 * (g % 8))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.sel (b' := [(10, x10), (23, (rk k t.1)), (196, x196), (197, x197), (198, x198), (221, x221), (222, x222), (281, x281), (306, x306), (307, x307), (308, ((K k) + 254)), (313, x313), (314, x314), (316, x316), (323, x323), (324, x324), (325, ((4294967297 - min (steps k) 8) % 4294967296)), (329, (128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (331, (64 * (rk k t.1 % 2))), (332, (1 - g / 8 % 2)), (333, x333), (334, x334), (335, x335), (336, (g % 8)), (337, ((v + 1) % 2)), (338, (1 - (v + 1) / 2 % 2)), (351, 0), (356, ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (358, ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2))), (359, (8 * (g % 8)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 427) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 428) (ns := [(adr (rk k t.1) 0), (8 * (g % 8))]) (w := (adr (rk k t.1) (8 * (g % 8)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 429) (ns := [(adr (rk k t.1) (8 * (g % 8))), 64]) (w := (adr (rk k t.1) (8 * (g % 8) + 64))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.query (pc := 430) (r := (rk k t.1)) (o := (8 * (g % 8) + 64)) (u := (1 - g / 8 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) fun v363 =>  ?_
  refine Go.any (pc := 431) (ns := [1, 0, v363]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v364 _ =>  ?_
  refine Go.alu (pc := 432) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 433) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 434) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 435) (ns := [((4294967297 - min (steps k) 8) % 4294967296)]) (w := ((4294967297 - min (steps k) 8) % 4294967296)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 436) (ns := [(g % 8)]) (w := (g % 8)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(10, x10), (23, (rk k t.1)), (196, x196), (197, x197), (198, x198), (221, x221), (222, x222), (281, x281), (306, x306), (307, x307), (308, ((K k) + 254)), (313, x313), (314, x314), (316, x316), (323, x323), (324, x324), (325, ((4294967297 - min (steps k) 8) % 4294967296)), (329, (128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (331, (64 * (rk k t.1 % 2))), (332, (1 - g / 8 % 2)), (333, x333), (334, x334), (335, x335), (337, ((v + 1) % 2)), (338, (1 - (v + 1) / 2 % 2)), (356, ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (358, ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2))), (366, 0), (367, ((4294967297 - min (steps k) 8) % 4294967296)), (368, (g % 8))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem load_head0 (h : Setup k d) {x10 x196 x197 x198 x221 x222 x281 x306 x307 x313 x314 x316 x323 x324 x333 x334 x335 x337 x338 : Nat} {v g : Nat} (hr : ¬(rk k t.1) = 0)
    (cont : Go k d t a n 437 m 2 q [(10, x10), (23, (rk k t.1)), (196, x196), (197, x197), (198, x198), (221, x221), (222, x222), (281, x281), (306, x306), (307, x307), (308, ((K k) + 254)), (313, x313), (314, x314), (316, x316), (323, x323), (324, x324), (325, ((4294967297 - min (steps k) 8) % 4294967296)), (329, (128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (331, (64 * (rk k t.1 % 2))), (332, (1 - g / 8 % 2)), (333, x333), (334, x334), (335, x335), (337, x337), (338, x338), (356, ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (358, ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2))), (366, 0), (367, ((4294967297 - min (steps k) 8) % 4294967296)), (368, (g % 8))] F) :
    Go k d t a (n + 21) 403 m 2 q [(10, x10), (23, (rk k t.1)), (196, x196), (197, x197), (198, x198), (220, (across2 k t.1 a v)), (221, x221), (222, x222), (224, (down2 k t.1 a v)), (281, x281), (306, x306), (307, x307), (308, ((K k) + 254)), (313, x313), (314, x314), (316, x316), (323, x323), (324, x324), (325, ((4294967297 - min (steps k) 8) % 4294967296)), (329, (128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (331, (64 * (rk k t.1 % 2))), (332, (1 - g / 8 % 2)), (333, x333), (334, x334), (335, x335), (336, (g % 8)), (337, x337), (338, x338)] (⟨(v + 1), 0, 430, m, .query (emptyAt (g % 8)) (odd (g / 8)) .cta, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  have hfr : firstRow k t.1 a v % 256 = 0 ∧ firstRow k t.1 a v < 4294967296 := first_row
  have hfc : firstCol k t.1 a v % 128 = 0 ∧ firstCol k t.1 a v < 4294967296 := first_col
  have hdv : (down2 k t.1 a v) < 4294967296 := Nat.mod_lt _ (by decide)
  refine Go.alu (pc := 403) (ns := [(rk k t.1), 0]) (w := (ind (¬(rk k t.1) = 0))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.taken (pc := 404) h rfl rfl rfl (ind_ne.2 hr) ?_
  refine Go.alu (pc := 418) (ns := [((K k) + 254), 255]) (w := 0) h rfl rfl rfl rfl rfl ((a_ltu ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 419) (ns := [(down2 k t.1 a v), 31]) (w := ((down2 k t.1 a v) / 2 ^ 31)) h rfl rfl rfl rfl rfl ((a_shr_div (P := 2147483648) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 420) (ns := [(down2 k t.1 a v), ((down2 k t.1 a v) / 2 ^ 31)]) (w := (((down2 k t.1 a v) + (down2 k t.1 a v) / 2 ^ 31) % 2 ^ 32)) h rfl rfl rfl rfl rfl (a_add ..) ?_
  refine Go.alu (pc := 421) (ns := [(((down2 k t.1 a v) + (down2 k t.1 a v) / 2 ^ 31) % 2 ^ 32), 7]) (w := (((((down2 k t.1 a v) + (down2 k t.1 a v) / 2 ^ 31) % 2 ^ 32) * 128 % 2 ^ 32))) h rfl rfl rfl rfl rfl (a_shl (P := 128) (by decide)) ?_
  refine Go.alu (pc := 422) (ns := [(((((down2 k t.1 a v) + (down2 k t.1 a v) / 2 ^ 31) % 2 ^ 32) * 128 % 2 ^ 32)), 4294967040]) (w := (firstRow k t.1 a v)) h rfl rfl rfl rfl rfl ((highs (by omega)).trans rfl) ?_
  refine Go.alu (pc := 423) (ns := [(128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2)), (firstRow k t.1 a v)]) (w := ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))) h rfl rfl rfl rfl rfl (above (j := 8) (by omega) (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 424) (ns := [(across2 k t.1 a v), 7]) (w := (firstCol k t.1 a v)) h rfl rfl rfl rfl rfl ((a_shl (P := 128) (by decide)).trans rfl) ?_
  refine Go.alu (pc := 425) (ns := [(firstCol k t.1 a v), (64 * (rk k t.1 % 2))]) (w := ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2))) h rfl rfl rfl rfl rfl (below (j := 7) (by omega) (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 426) (ns := [(g % 8), 3]) (w := (8 * (g % 8))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 427) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 428) (ns := [(adr (rk k t.1) 0), (8 * (g % 8))]) (w := (adr (rk k t.1) (8 * (g % 8)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 429) (ns := [(adr (rk k t.1) (8 * (g % 8))), 64]) (w := (adr (rk k t.1) (8 * (g % 8) + 64))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.query (pc := 430) (r := (rk k t.1)) (o := (8 * (g % 8) + 64)) (u := (1 - g / 8 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) fun v363 =>  ?_
  refine Go.any (pc := 431) (ns := [1, 0, v363]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v364 _ =>  ?_
  refine Go.alu (pc := 432) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 433) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 434) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 435) (ns := [((4294967297 - min (steps k) 8) % 4294967296)]) (w := ((4294967297 - min (steps k) 8) % 4294967296)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 436) (ns := [(g % 8)]) (w := (g % 8)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(10, x10), (23, (rk k t.1)), (196, x196), (197, x197), (198, x198), (221, x221), (222, x222), (281, x281), (306, x306), (307, x307), (308, ((K k) + 254)), (313, x313), (314, x314), (316, x316), (323, x323), (324, x324), (325, ((4294967297 - min (steps k) 8) % 4294967296)), (329, (128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (331, (64 * (rk k t.1 % 2))), (332, (1 - g / 8 % 2)), (333, x333), (334, x334), (335, x335), (337, x337), (338, x338), (356, ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (358, ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2))), (366, 0), (367, ((4294967297 - min (steps k) 8) % 4294967296)), (368, (g % 8))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem load_end (h : Setup k d) {V g : Nat} :
    Go k d t a 72 644 m 2 q [(332, (1 - g / 8 % 2)), (336, (g % 8))] (⟨(V + 1), 0, 649, m, .wait (emptyAt ((g + 0) % 8)) (odd ((g + 0) / 8)) .relaxed .cluster, false⟩ :: ⟨(V + 1), 0, 658, m, .wait (emptyAt ((g + 1) % 8)) (odd ((g + 1) / 8)) .relaxed .cluster, false⟩ :: ⟨(V + 1), 0, 667, m, .wait (emptyAt ((g + 2) % 8)) (odd ((g + 2) / 8)) .relaxed .cluster, false⟩ :: ⟨(V + 1), 0, 676, m, .wait (emptyAt ((g + 3) % 8)) (odd ((g + 3) / 8)) .relaxed .cluster, false⟩ :: ⟨(V + 1), 0, 685, m, .wait (emptyAt ((g + 4) % 8)) (odd ((g + 4) / 8)) .relaxed .cluster, false⟩ :: ⟨(V + 1), 0, 694, m, .wait (emptyAt ((g + 5) % 8)) (odd ((g + 5) / 8)) .relaxed .cluster, false⟩ :: ⟨(V + 1), 0, 703, m, .wait (emptyAt ((g + 6) % 8)) (odd ((g + 6) / 8)) .relaxed .cluster, false⟩ :: ⟨(V + 1), 0, 712, m, .wait (emptyAt ((g + 7) % 8)) (odd ((g + 7) / 8)) .relaxed .cluster, false⟩ :: []) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.alu (pc := 644) (ns := [(g % 8), 3]) (w := (8 * (g % 8))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 645) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 646) (ns := [(adr (rk k t.1) 0), (8 * (g % 8))]) (w := (adr (rk k t.1) (8 * (g % 8)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 647) (ns := [(adr (rk k t.1) (8 * (g % 8))), 64]) (w := (adr (rk k t.1) (8 * (g % 8) + 64))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 648) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 649) (r := (rk k t.1)) (o := (8 * (g % 8) + 64)) (u := (1 - g / 8 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 650) (ns := [(g % 8), 1]) (w := ((g % 8) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 651) (ns := [((g % 8) + 1), 8]) (w := (ind ((g + 0) % 8 = 7))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 652) (ns := [0, ((g % 8) + 1), (ind ((g + 0) % 8 = 7))]) (w := ((g + 1) % 8)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 653) (ns := [1, 0, (ind ((g + 0) % 8 = 7))]) (w := (ind ((g + 0) % 8 = 7))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 654) (ns := [(1 - g / 8 % 2), (ind ((g + 0) % 8 = 7))]) (w := (1 - (g + 1) / 8 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 655) (ns := [((g + 1) % 8), 3]) (w := (8 * ((g + 1) % 8))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 656) (ns := [(adr (rk k t.1) 0), (8 * ((g + 1) % 8))]) (w := (adr (rk k t.1) (8 * ((g + 1) % 8)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 657) (ns := [(adr (rk k t.1) (8 * ((g + 1) % 8))), 64]) (w := (adr (rk k t.1) (8 * ((g + 1) % 8) + 64))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.wait (pc := 658) (r := (rk k t.1)) (o := (8 * ((g + 1) % 8) + 64)) (u := (1 - (g + 1) / 8 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 659) (ns := [((g + 1) % 8), 1]) (w := (((g + 1) % 8) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 660) (ns := [(((g + 1) % 8) + 1), 8]) (w := (ind ((g + 1) % 8 = 7))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 661) (ns := [0, (((g + 1) % 8) + 1), (ind ((g + 1) % 8 = 7))]) (w := ((g + 2) % 8)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 662) (ns := [1, 0, (ind ((g + 1) % 8 = 7))]) (w := (ind ((g + 1) % 8 = 7))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 663) (ns := [(1 - (g + 1) / 8 % 2), (ind ((g + 1) % 8 = 7))]) (w := (1 - (g + 2) / 8 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 664) (ns := [((g + 2) % 8), 3]) (w := (8 * ((g + 2) % 8))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 665) (ns := [(adr (rk k t.1) 0), (8 * ((g + 2) % 8))]) (w := (adr (rk k t.1) (8 * ((g + 2) % 8)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 666) (ns := [(adr (rk k t.1) (8 * ((g + 2) % 8))), 64]) (w := (adr (rk k t.1) (8 * ((g + 2) % 8) + 64))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.wait (pc := 667) (r := (rk k t.1)) (o := (8 * ((g + 2) % 8) + 64)) (u := (1 - (g + 2) / 8 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 668) (ns := [((g + 2) % 8), 1]) (w := (((g + 2) % 8) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 669) (ns := [(((g + 2) % 8) + 1), 8]) (w := (ind ((g + 2) % 8 = 7))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 670) (ns := [0, (((g + 2) % 8) + 1), (ind ((g + 2) % 8 = 7))]) (w := ((g + 3) % 8)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 671) (ns := [1, 0, (ind ((g + 2) % 8 = 7))]) (w := (ind ((g + 2) % 8 = 7))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 672) (ns := [(1 - (g + 2) / 8 % 2), (ind ((g + 2) % 8 = 7))]) (w := (1 - (g + 3) / 8 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 673) (ns := [((g + 3) % 8), 3]) (w := (8 * ((g + 3) % 8))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 674) (ns := [(adr (rk k t.1) 0), (8 * ((g + 3) % 8))]) (w := (adr (rk k t.1) (8 * ((g + 3) % 8)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 675) (ns := [(adr (rk k t.1) (8 * ((g + 3) % 8))), 64]) (w := (adr (rk k t.1) (8 * ((g + 3) % 8) + 64))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.wait (pc := 676) (r := (rk k t.1)) (o := (8 * ((g + 3) % 8) + 64)) (u := (1 - (g + 3) / 8 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 677) (ns := [((g + 3) % 8), 1]) (w := (((g + 3) % 8) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 678) (ns := [(((g + 3) % 8) + 1), 8]) (w := (ind ((g + 3) % 8 = 7))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 679) (ns := [0, (((g + 3) % 8) + 1), (ind ((g + 3) % 8 = 7))]) (w := ((g + 4) % 8)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 680) (ns := [1, 0, (ind ((g + 3) % 8 = 7))]) (w := (ind ((g + 3) % 8 = 7))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 681) (ns := [(1 - (g + 3) / 8 % 2), (ind ((g + 3) % 8 = 7))]) (w := (1 - (g + 4) / 8 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 682) (ns := [((g + 4) % 8), 3]) (w := (8 * ((g + 4) % 8))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 683) (ns := [(adr (rk k t.1) 0), (8 * ((g + 4) % 8))]) (w := (adr (rk k t.1) (8 * ((g + 4) % 8)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 684) (ns := [(adr (rk k t.1) (8 * ((g + 4) % 8))), 64]) (w := (adr (rk k t.1) (8 * ((g + 4) % 8) + 64))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.wait (pc := 685) (r := (rk k t.1)) (o := (8 * ((g + 4) % 8) + 64)) (u := (1 - (g + 4) / 8 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 686) (ns := [((g + 4) % 8), 1]) (w := (((g + 4) % 8) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 687) (ns := [(((g + 4) % 8) + 1), 8]) (w := (ind ((g + 4) % 8 = 7))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 688) (ns := [0, (((g + 4) % 8) + 1), (ind ((g + 4) % 8 = 7))]) (w := ((g + 5) % 8)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 689) (ns := [1, 0, (ind ((g + 4) % 8 = 7))]) (w := (ind ((g + 4) % 8 = 7))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 690) (ns := [(1 - (g + 4) / 8 % 2), (ind ((g + 4) % 8 = 7))]) (w := (1 - (g + 5) / 8 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 691) (ns := [((g + 5) % 8), 3]) (w := (8 * ((g + 5) % 8))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 692) (ns := [(adr (rk k t.1) 0), (8 * ((g + 5) % 8))]) (w := (adr (rk k t.1) (8 * ((g + 5) % 8)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 693) (ns := [(adr (rk k t.1) (8 * ((g + 5) % 8))), 64]) (w := (adr (rk k t.1) (8 * ((g + 5) % 8) + 64))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.wait (pc := 694) (r := (rk k t.1)) (o := (8 * ((g + 5) % 8) + 64)) (u := (1 - (g + 5) / 8 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 695) (ns := [((g + 5) % 8), 1]) (w := (((g + 5) % 8) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 696) (ns := [(((g + 5) % 8) + 1), 8]) (w := (ind ((g + 5) % 8 = 7))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 697) (ns := [0, (((g + 5) % 8) + 1), (ind ((g + 5) % 8 = 7))]) (w := ((g + 6) % 8)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 698) (ns := [1, 0, (ind ((g + 5) % 8 = 7))]) (w := (ind ((g + 5) % 8 = 7))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 699) (ns := [(1 - (g + 5) / 8 % 2), (ind ((g + 5) % 8 = 7))]) (w := (1 - (g + 6) / 8 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 700) (ns := [((g + 6) % 8), 3]) (w := (8 * ((g + 6) % 8))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 701) (ns := [(adr (rk k t.1) 0), (8 * ((g + 6) % 8))]) (w := (adr (rk k t.1) (8 * ((g + 6) % 8)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 702) (ns := [(adr (rk k t.1) (8 * ((g + 6) % 8))), 64]) (w := (adr (rk k t.1) (8 * ((g + 6) % 8) + 64))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.wait (pc := 703) (r := (rk k t.1)) (o := (8 * ((g + 6) % 8) + 64)) (u := (1 - (g + 6) / 8 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 704) (ns := [((g + 6) % 8), 1]) (w := (((g + 6) % 8) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 705) (ns := [(((g + 6) % 8) + 1), 8]) (w := (ind ((g + 6) % 8 = 7))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 706) (ns := [0, (((g + 6) % 8) + 1), (ind ((g + 6) % 8 = 7))]) (w := ((g + 7) % 8)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 707) (ns := [1, 0, (ind ((g + 6) % 8 = 7))]) (w := (ind ((g + 6) % 8 = 7))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 708) (ns := [(1 - (g + 6) / 8 % 2), (ind ((g + 6) % 8 = 7))]) (w := (1 - (g + 7) / 8 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 709) (ns := [((g + 7) % 8), 3]) (w := (8 * ((g + 7) % 8))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 710) (ns := [(adr (rk k t.1) 0), (8 * ((g + 7) % 8))]) (w := (adr (rk k t.1) (8 * ((g + 7) % 8)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 711) (ns := [(adr (rk k t.1) (8 * ((g + 7) % 8))), 64]) (w := (adr (rk k t.1) (8 * ((g + 7) % 8) + 64))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.wait (pc := 712) (r := (rk k t.1)) (o := (8 * ((g + 7) % 8) + 64)) (u := (1 - (g + 7) / 8 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.jump (pc := 713) h rfl rfl ?_
  exact Go.mono (Go.exit (n := 0) (pc := 1956) h rfl rfl) (by omega)

end
end Lachesis.GemmListener
