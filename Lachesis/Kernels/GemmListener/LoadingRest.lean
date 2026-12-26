import Kernels.GemmListener.LoadingBase

/-! # The loading warp: between the fillings, the answer read, and the end

Written by `scripts/loading.py`. -/

namespace Lachesis.GemmListener
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {a : Nat → Nat} {n m : Nat} {q : St} {F : List Entry}

theorem load_next1 (h : Setup k d) {x10 x23 x193 x194 x195 x218 x219 x278 x303 x304 x305 x310 x311 x313 x321 x322 x326 x328 x329 x330 x331 x332 x334 x335 x353 x355 : Nat} {j g : Nat} (hj : j + 1 < min (steps k) 8)
    (cont : Go k d t a n 428 m 2 q [(10, x10), (23, x23), (193, x193), (194, x194), (195, x195), (218, x218), (219, x219), (278, x278), (303, x303), (304, x304), (305, x305), (310, x310), (311, x311), (313, x313), (320, (min (steps k) 8)), (321, x321), (322, x322), (326, x326), (328, x328), (329, x329), (330, x330), (331, x331), (332, x332), (334, x334), (335, x335), (353, x353), (355, x355), (357, (128 * j + 128)), (358, ((4294967297 - min (steps k) 8 + (j + 1)) % 4294967296)), (359, ((g + 1) % 8))] F) :
    Go k d t a (n + 6) 463 m 2 q [(10, x10), (23, x23), (193, x193), (194, x194), (195, x195), (218, x218), (219, x219), (278, x278), (303, x303), (304, x304), (305, x305), (310, x310), (311, x311), (313, x313), (320, (min (steps k) 8)), (321, x321), (322, x322), (326, x326), (328, x328), (329, x329), (330, x330), (331, x331), (332, x332), (333, ((g + 1) % 8)), (334, x334), (335, x335), (353, x353), (355, x355), (357, (128 * j)), (358, ((4294967297 - min (steps k) 8 + j) % 4294967296))] F := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.alu (pc := 463) (ns := [((4294967297 - min (steps k) 8 + j) % 4294967296), 1]) (w := ((4294967297 - min (steps k) 8 + (j + 1)) % 4294967296)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 464) (ns := [(128 * j), 128]) (w := (128 * j + 128)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 465) (ns := [((4294967297 - min (steps k) 8 + (j + 1)) % 4294967296), 1]) (w := 1) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.alu (pc := 466) (ns := [((g + 1) % 8)]) (w := ((g + 1) % 8)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 467) (ns := [(min (steps k) 8)]) (w := (min (steps k) 8)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 468) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(10, x10), (23, x23), (193, x193), (194, x194), (195, x195), (218, x218), (219, x219), (278, x278), (303, x303), (304, x304), (305, x305), (310, x310), (311, x311), (313, x313), (320, (min (steps k) 8)), (321, x321), (322, x322), (326, x326), (328, x328), (329, x329), (330, x330), (331, x331), (332, x332), (334, x334), (335, x335), (353, x353), (355, x355), (357, (128 * j + 128)), (358, ((4294967297 - min (steps k) 8 + (j + 1)) % 4294967296)), (359, ((g + 1) % 8))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem load_out1 (h : Setup k d) {x10 x23 x193 x194 x195 x218 x219 x278 x305 x310 x311 x313 x321 x322 x326 x328 x329 x330 x331 x332 x334 x335 x353 x355 : Nat} {j g : Nat} (hj : j + 1 = min (steps k) 8) (h8 : steps k ≤ 8)
    (cont : Go k d t a n 513 m 2 q [(10, x10), (23, x23), (193, x193), (194, x194), (195, x195), (218, x218), (219, x219), (278, x278), (303, (steps k)), (304, (min (steps k) 8)), (305, x305), (310, x310), (311, x311), (313, x313), (320, (min (steps k) 8)), (321, x321), (322, x322), (326, x326), (328, x328), (329, x329), (330, x330), (331, x331), (332, x332), (333, ((g + 1) % 8)), (334, x334), (335, x335)] F) :
    Go k d t a (n + 8) 463 m 2 q [(10, x10), (23, x23), (193, x193), (194, x194), (195, x195), (218, x218), (219, x219), (278, x278), (303, (steps k)), (304, (min (steps k) 8)), (305, x305), (310, x310), (311, x311), (313, x313), (320, (min (steps k) 8)), (321, x321), (322, x322), (326, x326), (328, x328), (329, x329), (330, x330), (331, x331), (332, x332), (333, ((g + 1) % 8)), (334, x334), (335, x335), (353, x353), (355, x355), (357, (128 * j)), (358, ((4294967297 - min (steps k) 8 + j) % 4294967296))] F := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.alu (pc := 463) (ns := [((4294967297 - min (steps k) 8 + j) % 4294967296), 1]) (w := ((4294967297 - min (steps k) 8 + (j + 1)) % 4294967296)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 464) (ns := [(128 * j), 128]) (w := (128 * j + 128)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 465) (ns := [((4294967297 - min (steps k) 8 + (j + 1)) % 4294967296), 1]) (w := 0) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 466) (ns := [((g + 1) % 8)]) (w := ((g + 1) % 8)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 467) (ns := [(min (steps k) 8)]) (w := (min (steps k) 8)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 468) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 469) (ns := [(steps k), (min (steps k) 8)]) (w := 1) h rfl rfl rfl rfl rfl ((a_les ..).trans (ind_one (by rw [toInt_small (by omega), toInt_small (by omega)]; omega))) ?_
  refine Go.taken (pc := 470) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(10, x10), (23, x23), (193, x193), (194, x194), (195, x195), (218, x218), (219, x219), (278, x278), (303, (steps k)), (304, (min (steps k) 8)), (305, x305), (310, x310), (311, x311), (313, x313), (320, (min (steps k) 8)), (321, x321), (322, x322), (326, x326), (328, x328), (329, x329), (330, x330), (331, x331), (332, x332), (333, ((g + 1) % 8)), (334, x334), (335, x335)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem load_on (h : Setup k d) {x10 x23 x193 x194 x195 x218 x219 x278 x305 x310 x311 x313 x322 x326 x328 x329 x330 x331 x332 x334 x335 x353 x355 : Nat} {j g : Nat} (hj : j + 1 = min (steps k) 8) (h8 : 8 < steps k)
    (cont : Go k d t a n 473 m 2 q [(10, x10), (23, x23), (193, x193), (194, x194), (195, x195), (218, x218), (219, x219), (278, x278), (303, (steps k)), (304, (min (steps k) 8)), (305, x305), (310, x310), (311, x311), (313, x313), (320, (min (steps k) 8)), (321, (steps k - min (steps k) 8)), (322, x322), (326, x326), (328, x328), (329, x329), (330, x330), (331, x331), (332, x332), (334, x334), (335, x335), (353, x353), (355, x355), (356, (j + 1)), (387, (steps k)), (388, ((g + 1) % 8))] F) :
    Go k d t a (n + 10) 463 m 2 q [(10, x10), (23, x23), (193, x193), (194, x194), (195, x195), (218, x218), (219, x219), (278, x278), (303, (steps k)), (304, (min (steps k) 8)), (305, x305), (310, x310), (311, x311), (313, x313), (320, (min (steps k) 8)), (321, (steps k - min (steps k) 8)), (322, x322), (326, x326), (328, x328), (329, x329), (330, x330), (331, x331), (332, x332), (333, ((g + 1) % 8)), (334, x334), (335, x335), (353, x353), (355, x355), (357, (128 * j)), (358, ((4294967297 - min (steps k) 8 + j) % 4294967296))] F := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.alu (pc := 463) (ns := [((4294967297 - min (steps k) 8 + j) % 4294967296), 1]) (w := ((4294967297 - min (steps k) 8 + (j + 1)) % 4294967296)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 464) (ns := [(128 * j), 128]) (w := (128 * j + 128)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 465) (ns := [((4294967297 - min (steps k) 8 + (j + 1)) % 4294967296), 1]) (w := 0) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 466) (ns := [((g + 1) % 8)]) (w := ((g + 1) % 8)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 467) (ns := [(min (steps k) 8)]) (w := (j + 1)) h rfl rfl rfl rfl rfl ((a_mov ..).trans hj.symm) ?_
  refine Go.past (pc := 468) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 469) (ns := [(steps k), (min (steps k) 8)]) (w := 0) h rfl rfl rfl rfl rfl ((a_les ..).trans (ind_zero (by rw [toInt_small (by omega), toInt_small (by omega)]; omega))) ?_
  refine Go.past (pc := 470) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 471) (ns := [(steps k - min (steps k) 8), (j + 1)]) (w := (steps k)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 472) (ns := [((g + 1) % 8)]) (w := ((g + 1) % 8)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(10, x10), (23, x23), (193, x193), (194, x194), (195, x195), (218, x218), (219, x219), (278, x278), (303, (steps k)), (304, (min (steps k) 8)), (305, x305), (310, x310), (311, x311), (313, x313), (320, (min (steps k) 8)), (321, (steps k - min (steps k) 8)), (322, x322), (326, x326), (328, x328), (329, x329), (330, x330), (331, x331), (332, x332), (334, x334), (335, x335), (353, x353), (355, x355), (356, (j + 1)), (387, (steps k)), (388, ((g + 1) % 8))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem load_next2 (h : Setup k d) {x10 x23 x193 x194 x195 x218 x219 x278 x303 x304 x305 x310 x311 x313 x320 x321 x322 x326 x328 x329 x330 x331 x332 x334 x335 x353 x355 : Nat} {j g : Nat} (hj : j + 1 < steps k)
    (cont : Go k d t a n 473 m 2 q [(10, x10), (23, x23), (193, x193), (194, x194), (195, x195), (218, x218), (219, x219), (278, x278), (303, x303), (304, x304), (305, x305), (310, x310), (311, x311), (313, x313), (320, x320), (321, x321), (322, x322), (326, x326), (328, x328), (329, x329), (330, x330), (331, x331), (332, x332), (334, x334), (335, x335), (353, x353), (355, x355), (356, (j + 1)), (387, (steps k)), (388, ((g + 1) % 8))] F) :
    Go k d t a (n + 4) 509 m 2 q [(10, x10), (23, x23), (193, x193), (194, x194), (195, x195), (218, x218), (219, x219), (278, x278), (303, x303), (304, x304), (305, x305), (310, x310), (311, x311), (313, x313), (320, x320), (321, x321), (322, x322), (326, x326), (328, x328), (329, x329), (330, x330), (331, x331), (332, x332), (333, ((g + 1) % 8)), (334, x334), (335, x335), (353, x353), (355, x355), (356, j), (387, (steps k))] F := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.alu (pc := 509) (ns := [j, 1]) (w := (j + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 510) (ns := [(j + 1), (steps k)]) (w := 1) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.alu (pc := 511) (ns := [((g + 1) % 8)]) (w := ((g + 1) % 8)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 512) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(10, x10), (23, x23), (193, x193), (194, x194), (195, x195), (218, x218), (219, x219), (278, x278), (303, x303), (304, x304), (305, x305), (310, x310), (311, x311), (313, x313), (320, x320), (321, x321), (322, x322), (326, x326), (328, x328), (329, x329), (330, x330), (331, x331), (332, x332), (334, x334), (335, x335), (353, x353), (355, x355), (356, (j + 1)), (387, (steps k)), (388, ((g + 1) % 8))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem load_out2 (h : Setup k d) {x10 x23 x193 x194 x195 x218 x219 x278 x303 x304 x305 x310 x311 x313 x320 x321 x322 x326 x328 x329 x330 x331 x332 x334 x335 x353 x355 : Nat} {j g : Nat} (hj : j + 1 = steps k)
    (cont : Go k d t a n 513 m 2 q [(10, x10), (23, x23), (193, x193), (194, x194), (195, x195), (218, x218), (219, x219), (278, x278), (303, x303), (304, x304), (305, x305), (310, x310), (311, x311), (313, x313), (320, x320), (321, x321), (322, x322), (326, x326), (328, x328), (329, x329), (330, x330), (331, x331), (332, x332), (333, ((g + 1) % 8)), (334, x334), (335, x335)] F) :
    Go k d t a (n + 4) 509 m 2 q [(10, x10), (23, x23), (193, x193), (194, x194), (195, x195), (218, x218), (219, x219), (278, x278), (303, x303), (304, x304), (305, x305), (310, x310), (311, x311), (313, x313), (320, x320), (321, x321), (322, x322), (326, x326), (328, x328), (329, x329), (330, x330), (331, x331), (332, x332), (333, ((g + 1) % 8)), (334, x334), (335, x335), (353, x353), (355, x355), (356, j), (387, (steps k))] F := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.alu (pc := 509) (ns := [j, 1]) (w := (j + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 510) (ns := [(j + 1), (steps k)]) (w := 0) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 511) (ns := [((g + 1) % 8)]) (w := ((g + 1) % 8)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 512) h rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(10, x10), (23, x23), (193, x193), (194, x194), (195, x195), (218, x218), (219, x219), (278, x278), (303, x303), (304, x304), (305, x305), (310, x310), (311, x311), (313, x313), (320, x320), (321, x321), (322, x322), (326, x326), (328, x328), (329, x329), (330, x330), (331, x331), (332, x332), (333, ((g + 1) % 8)), (334, x334), (335, x335)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem load_read1 (h : Setup k d) {x23 x193 x218 x303 x304 x305 x310 x311 x313 x320 x321 x322 x326 x328 x329 x331 x333 x334 x335 : Nat} {S v : Nat} (ht : turned k) (hy : more (a v) = true)
    (cont : Go k d t a n 400 (m + 1) 2 q [(10, 262144), (23, x23), (193, x193), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (217, (across2 k t.1 a (v + 1))), (218, (bits (a v) 48 16)), (219, 0), (221, (down2 k t.1 a (v + 1))), (278, (field k 1968 4)), (303, x303), (304, x304), (305, x305), (310, x310), (311, x311), (313, x313), (320, x320), (321, x321), (322, x322), (326, x326), (328, x328), (329, x329), (330, ((v + 1) % 2)), (331, x331), (332, ((v + 1) / 2 % 2)), (333, x333), (334, x334), (335, x335)] F) :
    Go k d t a (n + 52) 513 m 2 q [(10, 262144), (23, x23), (193, x193), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (218, x218), (219, 0), (278, (field k 1968 4)), (303, x303), (304, x304), (305, x305), (310, x310), (311, x311), (313, x313), (320, x320), (321, x321), (322, x322), (326, x326), (328, x328), (329, x329), (330, (v % 2)), (331, x331), (332, (v / 2 % 2)), (333, x333), (334, x334), (335, x335)] (⟨(v + 1), (S + 1), 513, m, .wbar, false⟩ :: ⟨(v + 1), (S + 1), 519, (m + 1), .wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta, false⟩ :: ⟨(v + 1), (S + 1), 522, (m + 1), .answer (v % 2) v, false⟩ :: ⟨(v + 1), (S + 1), 531, (m + 1), .fence (.proxy (.sp .shared)), false⟩ :: ⟨(v + 1), (S + 1), 532, (m + 1), .fence (.restricted (.sharedCta true)), false⟩ :: ⟨(v + 1), (S + 1), 536, (m + 1), .arrive 0 (backAt (v % 2)) 0 .relaxed .cluster, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ho : field k 1968 4 = 1 := by rw [h.host.order]; simp [ht]
  have hh := h.half
  have hx1 : bits (a v) 0 32 < 4294967296 := bits_lt; have hx2 : bits (a v) 32 16 < 65536 := bits_lt
  refine Go.wbar (pc := 513) h rfl rfl rfl (by omega) rfl ?_
  refine Go.alu (pc := 514) (ns := [(v % 2), 3]) (w := (8 * (v % 2))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 515) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 516) (ns := [(adr (rk k t.1) 0), (8 * (v % 2))]) (w := (adr (rk k t.1) (8 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 517) (ns := [(adr (rk k t.1) (8 * (v % 2))), 208]) (w := (adr (rk k t.1) (8 * (v % 2) + 208))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 518) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 519) (r := (rk k t.1)) (o := (8 * (v % 2) + 208)) (u := (v / 2 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 520) (ns := [(adr (rk k t.1) (8 * (v % 2))), (8 * (v % 2))]) (w := (adr (rk k t.1) (16 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 521) (ns := [(adr (rk k t.1) (16 * (v % 2))), 352]) (w := (adr (rk k t.1) (16 * (v % 2) + 352))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.answer (pc := 522) (s := (v % 2)) (c := v) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) (by unfold respAt; omega)) (by omega) ?_
  refine Go.yes (pc := 523) h rfl rfl rfl ?_
  refine Go.alu (pc := 524) (ns := [1, 0, (ind (more (a v) = true))]) (w := 1) h rfl rfl rfl rfl rfl (selInd (ite_eq_left hy).symm) ?_
  refine Go.overNot (pc := 525) h rfl rfl rfl (ind_ne.2 hy) ?_
  refine Go.overNot (pc := 526) h rfl rfl rfl (ind_ne.2 hy) ?_
  refine Go.overNot (pc := 527) h rfl rfl rfl (ind_ne.2 hy) ?_
  refine Go.field (pc := 528) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
  refine Go.field (pc := 529) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
  refine Go.field (pc := 530) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
  refine Go.fence (pc := 531) h rfl rfl rfl (by omega) nofun ?_
  refine Go.fence (pc := 532) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 533) (ns := [(adr (rk k t.1) (8 * (v % 2))), 224]) (w := (adr (rk k t.1) (8 * (v % 2) + 224))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 534) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 535) (r := (rk k t.1)) (o := (8 * (v % 2) + 224)) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 536) (r := 0) (o := (8 * (v % 2) + 224)) (tx := 0) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v432 =>  ?_
  refine Go.sel (b' := [(10, 262144), (23, x23), (193, x193), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (218, (bits (a v) 48 16)), (219, 0), (278, (field k 1968 4)), (303, x303), (304, x304), (305, x305), (310, x310), (311, x311), (313, x313), (320, x320), (321, x321), (322, x322), (326, x326), (328, x328), (329, x329), (330, (v % 2)), (331, x331), (332, (v / 2 % 2)), (333, x333), (334, x334), (335, x335), (426, 1), (427, (bits (a v) 0 32)), (428, (bits (a v) 32 16))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 537) (ns := [0, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 538) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 591) (ns := [(field k 1968 4), 1]) (w := 0) h rfl rfl rfl rfl rfl (by rw [ho]; rfl) ?_
  refine Go.past (pc := 592) h rfl rfl rfl rfl ?_
  refine Go.known (pc := 593) (o := 1952) (z := 0) h rfl rfl rfl rfl (by decide) (by decide) hh.2.2.2.2.2 ?_
  refine Go.known4 (pc := 594) (o := 1936) (z0 := 2147483648) (z1 := 0) (z2 := 2) (z3 := 2147483648) h rfl rfl rfl rfl (by decide) (by decide) hh.2.1 hh.2.2.1 hh.2.2.2.1 hh.2.2.2.2.1 ?_
  refine Go.known (pc := 595) (o := 1932) (z := 2) h rfl rfl rfl rfl (by decide) (by decide) hh.1 ?_
  refine Go.alu (pc := 596) (ns := [2, 1]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 597) (ns := [(bits (a v) 0 32), 2147483648]) (w := (bits (a v) 0 32 / 2)) h rfl rfl rfl rfl rfl (half (by omega)) ?_
  refine Go.alu (pc := 598) (ns := [(bits (a v) 0 32 / 2), 0]) (w := (bits (a v) 0 32 / 2)) h rfl rfl rfl rfl rfl ((a_shr_div (P := 1) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 599) (ns := [(bits (a v) 0 32), (bits (a v) 0 32 / 2), 0]) (w := (bits (a v) 0 32 / 2)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 600) (ns := [2, 1]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 601) (ns := [(bits (a v) 32 16), 2147483648]) (w := (bits (a v) 32 16 / 2)) h rfl rfl rfl rfl rfl (half (by omega)) ?_
  refine Go.alu (pc := 602) (ns := [(bits (a v) 32 16 / 2), 0]) (w := (bits (a v) 32 16 / 2)) h rfl rfl rfl rfl rfl ((a_shr_div (P := 1) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 603) (ns := [(bits (a v) 32 16), (bits (a v) 32 16 / 2), 0]) (w := (bits (a v) 32 16 / 2)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 604) (ns := [(bits (a v) 32 16 / 2), (bits (a v) 0 32 / 2)]) (w := (ofInt 32 (((bits (a v) 32 16 / 2) : Nat) - ((bits (a v) 0 32 / 2) : Nat) : Int))) h rfl rfl rfl rfl rfl (a_sub ..) ?_
  refine Go.alu (pc := 605) (ns := [(ofInt 32 (((bits (a v) 32 16 / 2) : Nat) - ((bits (a v) 0 32 / 2) : Nat) : Int)), 2, (bits (a v) 0 32)]) (w := ((2 * (bits (a v) 32 16 / 2) + bits (a v) 0 32 % 2))) h rfl rfl rfl rfl rfl (turnd rfl (by omega)) ?_
  refine Go.alu (pc := 606) (ns := [(bits (a v) 0 32 / 2), (bits (a v) 32 16 / 2)]) (w := (ofInt 32 (((bits (a v) 0 32 / 2) : Nat) - ((bits (a v) 32 16 / 2) : Nat) : Int))) h rfl rfl rfl rfl rfl (a_sub ..) ?_
  refine Go.alu (pc := 607) (ns := [(ofInt 32 (((bits (a v) 0 32 / 2) : Nat) - ((bits (a v) 32 16 / 2) : Nat) : Int)), 2, (bits (a v) 32 16)]) (w := ((2 * (bits (a v) 0 32 / 2) + bits (a v) 32 16 % 2))) h rfl rfl rfl rfl rfl (turnd rfl (by omega)) ?_
  refine Go.alu (pc := 608) (ns := [1, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 609) (ns := [((2 * (bits (a v) 32 16 / 2) + bits (a v) 0 32 % 2)), (cx k t.1 % 2)]) (w := (down2 k t.1 a (v + 1))) h rfl rfl rfl rfl rfl (by simp only [a_add, down2, corner, ht, ite_true]) ?_
  refine Go.alu (pc := 610) (ns := [((2 * (bits (a v) 0 32 / 2) + bits (a v) 32 16 % 2)), (cy k t.1 % 2)]) (w := (across2 k t.1 a (v + 1))) h rfl rfl rfl rfl rfl (by simp only [a_add, across2, corner, ht, ite_true]) ?_
  refine Go.alu (pc := 611) (ns := [(v % 2), 1]) (w := ((v % 2) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 612) (ns := [((v % 2) + 1), 2]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.sel (b' := [(10, 262144), (23, x23), (193, x193), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (217, (across2 k t.1 a (v + 1))), (218, (bits (a v) 48 16)), (219, 0), (221, (down2 k t.1 a (v + 1))), (278, (field k 1968 4)), (303, x303), (304, x304), (305, x305), (310, x310), (311, x311), (313, x313), (320, x320), (321, x321), (322, x322), (326, x326), (328, x328), (329, x329), (331, x331), (332, (v / 2 % 2)), (333, x333), (334, x334), (335, x335), (427, ((2 * (bits (a v) 32 16 / 2) + bits (a v) 0 32 % 2))), (428, ((2 * (bits (a v) 0 32 / 2) + bits (a v) 32 16 % 2))), (505, 1), (506, ((v % 2) + 1)), (507, (ind (v % 2 = 1)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 613) (ns := [0, ((v % 2) + 1), (ind (v % 2 = 1))]) (w := ((v + 1) % 2)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 614) (ns := [1, 0, (ind (v % 2 = 1))]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 615) (ns := [(v / 2 % 2), (ind (v % 2 = 1))]) (w := ((v + 1) / 2 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.taken (pc := 616) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(10, 262144), (23, x23), (193, x193), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (217, (across2 k t.1 a (v + 1))), (218, (bits (a v) 48 16)), (219, 0), (221, (down2 k t.1 a (v + 1))), (278, (field k 1968 4)), (303, x303), (304, x304), (305, x305), (310, x310), (311, x311), (313, x313), (320, x320), (321, x321), (322, x322), (326, x326), (328, x328), (329, x329), (330, ((v + 1) % 2)), (331, x331), (332, ((v + 1) / 2 % 2)), (333, x333), (334, x334), (335, x335)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem load_last1 (h : Setup k d) {x23 x193 x218 x303 x304 x305 x310 x311 x313 x320 x321 x322 x326 x328 x329 x331 x333 x334 x335 : Nat} {S v : Nat} (ht : turned k) (hy : ¬more (a v) = true)
    (cont : Go k d t a n 617 (m + 1) 2 q [(329, x329), (333, x333)] F) :
    Go k d t a (n + 52) 513 m 2 q [(10, 262144), (23, x23), (193, x193), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (218, x218), (219, 0), (278, (field k 1968 4)), (303, x303), (304, x304), (305, x305), (310, x310), (311, x311), (313, x313), (320, x320), (321, x321), (322, x322), (326, x326), (328, x328), (329, x329), (330, (v % 2)), (331, x331), (332, (v / 2 % 2)), (333, x333), (334, x334), (335, x335)] (⟨(v + 1), (S + 1), 513, m, .wbar, false⟩ :: ⟨(v + 1), (S + 1), 519, (m + 1), .wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta, false⟩ :: ⟨(v + 1), (S + 1), 522, (m + 1), .answer (v % 2) v, false⟩ :: ⟨(v + 1), (S + 1), 531, (m + 1), .fence (.proxy (.sp .shared)), false⟩ :: ⟨(v + 1), (S + 1), 532, (m + 1), .fence (.restricted (.sharedCta true)), false⟩ :: ⟨(v + 1), (S + 1), 536, (m + 1), .arrive 0 (backAt (v % 2)) 0 .relaxed .cluster, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ho : field k 1968 4 = 1 := by rw [h.host.order]; simp [ht]
  have hh := h.half
  refine Go.wbar (pc := 513) h rfl rfl rfl (by omega) rfl ?_
  refine Go.alu (pc := 514) (ns := [(v % 2), 3]) (w := (8 * (v % 2))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 515) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 516) (ns := [(adr (rk k t.1) 0), (8 * (v % 2))]) (w := (adr (rk k t.1) (8 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 517) (ns := [(adr (rk k t.1) (8 * (v % 2))), 208]) (w := (adr (rk k t.1) (8 * (v % 2) + 208))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 518) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 519) (r := (rk k t.1)) (o := (8 * (v % 2) + 208)) (u := (v / 2 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 520) (ns := [(adr (rk k t.1) (8 * (v % 2))), (8 * (v % 2))]) (w := (adr (rk k t.1) (16 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 521) (ns := [(adr (rk k t.1) (16 * (v % 2))), 352]) (w := (adr (rk k t.1) (16 * (v % 2) + 352))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.answer (pc := 522) (s := (v % 2)) (c := v) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) (by unfold respAt; omega)) (by omega) ?_
  refine Go.yes (pc := 523) h rfl rfl rfl ?_
  refine Go.alu (pc := 524) (ns := [1, 0, (ind (more (a v) = true))]) (w := 0) h rfl rfl rfl rfl rfl (selInd (ite_eq_right hy).symm) ?_
  refine Go.movNot (pc := 525) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.movNot (pc := 526) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.movNot (pc := 527) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.past (pc := 528) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.past (pc := 529) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.past (pc := 530) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.fence (pc := 531) h rfl rfl rfl (by omega) nofun ?_
  refine Go.fence (pc := 532) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 533) (ns := [(adr (rk k t.1) (8 * (v % 2))), 224]) (w := (adr (rk k t.1) (8 * (v % 2) + 224))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 534) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 535) (r := (rk k t.1)) (o := (8 * (v % 2) + 224)) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 536) (r := 0) (o := (8 * (v % 2) + 224)) (tx := 0) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v432 =>  ?_
  refine Go.sel (b' := [(10, 262144), (23, x23), (193, x193), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (218, 0), (219, 0), (278, (field k 1968 4)), (303, x303), (304, x304), (305, x305), (310, x310), (311, x311), (313, x313), (320, x320), (321, x321), (322, x322), (326, x326), (328, x328), (329, x329), (330, (v % 2)), (331, x331), (332, (v / 2 % 2)), (333, x333), (334, x334), (335, x335), (426, 0), (427, 0), (428, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 537) (ns := [0, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 538) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 591) (ns := [(field k 1968 4), 1]) (w := 0) h rfl rfl rfl rfl rfl (by rw [ho]; rfl) ?_
  refine Go.past (pc := 592) h rfl rfl rfl rfl ?_
  refine Go.known (pc := 593) (o := 1952) (z := 0) h rfl rfl rfl rfl (by decide) (by decide) hh.2.2.2.2.2 ?_
  refine Go.known4 (pc := 594) (o := 1936) (z0 := 2147483648) (z1 := 0) (z2 := 2) (z3 := 2147483648) h rfl rfl rfl rfl (by decide) (by decide) hh.2.1 hh.2.2.1 hh.2.2.2.1 hh.2.2.2.2.1 ?_
  refine Go.known (pc := 595) (o := 1932) (z := 2) h rfl rfl rfl rfl (by decide) (by decide) hh.1 ?_
  refine Go.alu (pc := 596) (ns := [2, 1]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 597) (ns := [0, 2147483648]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 598) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 599) (ns := [0, 0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 600) (ns := [2, 1]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 601) (ns := [0, 2147483648]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 602) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 603) (ns := [0, 0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 604) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 605) (ns := [0, 2, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 606) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 607) (ns := [0, 2, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 608) (ns := [0, 1]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 609) (ns := [0, (cx k t.1 % 2)]) (w := (cx k t.1 % 2)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 610) (ns := [0, (cy k t.1 % 2)]) (w := (cy k t.1 % 2)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 611) (ns := [(v % 2), 1]) (w := ((v % 2) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 612) (ns := [((v % 2) + 1), 2]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.sel (b' := [(10, 262144), (23, x23), (193, x193), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (217, (cy k t.1 % 2)), (218, 0), (219, 0), (221, (cx k t.1 % 2)), (278, (field k 1968 4)), (303, x303), (304, x304), (305, x305), (310, x310), (311, x311), (313, x313), (320, x320), (321, x321), (322, x322), (326, x326), (328, x328), (329, x329), (331, x331), (332, (v / 2 % 2)), (333, x333), (334, x334), (335, x335), (427, 0), (428, 0), (505, 0), (506, ((v % 2) + 1)), (507, (ind (v % 2 = 1)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 613) (ns := [0, ((v % 2) + 1), (ind (v % 2 = 1))]) (w := ((v + 1) % 2)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 614) (ns := [1, 0, (ind (v % 2 = 1))]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 615) (ns := [(v / 2 % 2), (ind (v % 2 = 1))]) (w := ((v + 1) / 2 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.past (pc := 616) h rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(329, x329), (333, x333)]) ⟨rfl, rfl, trivial⟩ ?_
  exact cont

theorem load_read0 (h : Setup k d) {x23 x193 x218 x303 x304 x305 x310 x311 x313 x320 x321 x322 x326 x328 x329 x331 x333 x334 x335 : Nat} {S v : Nat} (ht : ¬turned k) (hy : more (a v) = true)
    (cont : Go k d t a n 400 (m + 1) 2 q [(10, 262144), (23, x23), (193, x193), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (217, (across2 k t.1 a (v + 1))), (218, (bits (a v) 48 16)), (219, 0), (221, (down2 k t.1 a (v + 1))), (278, (field k 1968 4)), (303, x303), (304, x304), (305, x305), (310, x310), (311, x311), (313, x313), (320, x320), (321, x321), (322, x322), (326, x326), (328, x328), (329, x329), (330, ((v + 1) % 2)), (331, x331), (332, ((v + 1) / 2 % 2)), (333, x333), (334, x334), (335, x335)] F) :
    Go k d t a (n + 37) 513 m 2 q [(10, 262144), (23, x23), (193, x193), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (218, x218), (219, 0), (278, (field k 1968 4)), (303, x303), (304, x304), (305, x305), (310, x310), (311, x311), (313, x313), (320, x320), (321, x321), (322, x322), (326, x326), (328, x328), (329, x329), (330, (v % 2)), (331, x331), (332, (v / 2 % 2)), (333, x333), (334, x334), (335, x335)] (⟨(v + 1), (S + 1), 513, m, .wbar, false⟩ :: ⟨(v + 1), (S + 1), 519, (m + 1), .wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta, false⟩ :: ⟨(v + 1), (S + 1), 522, (m + 1), .answer (v % 2) v, false⟩ :: ⟨(v + 1), (S + 1), 531, (m + 1), .fence (.proxy (.sp .shared)), false⟩ :: ⟨(v + 1), (S + 1), 532, (m + 1), .fence (.restricted (.sharedCta true)), false⟩ :: ⟨(v + 1), (S + 1), 536, (m + 1), .arrive 0 (backAt (v % 2)) 0 .relaxed .cluster, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ho : field k 1968 4 = 0 := by rw [h.host.order]; simp [ht]
  have hh := h.half
  have hx1 : bits (a v) 0 32 < 4294967296 := bits_lt; have hx2 : bits (a v) 32 16 < 65536 := bits_lt
  refine Go.wbar (pc := 513) h rfl rfl rfl (by omega) rfl ?_
  refine Go.alu (pc := 514) (ns := [(v % 2), 3]) (w := (8 * (v % 2))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 515) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 516) (ns := [(adr (rk k t.1) 0), (8 * (v % 2))]) (w := (adr (rk k t.1) (8 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 517) (ns := [(adr (rk k t.1) (8 * (v % 2))), 208]) (w := (adr (rk k t.1) (8 * (v % 2) + 208))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 518) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 519) (r := (rk k t.1)) (o := (8 * (v % 2) + 208)) (u := (v / 2 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 520) (ns := [(adr (rk k t.1) (8 * (v % 2))), (8 * (v % 2))]) (w := (adr (rk k t.1) (16 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 521) (ns := [(adr (rk k t.1) (16 * (v % 2))), 352]) (w := (adr (rk k t.1) (16 * (v % 2) + 352))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.answer (pc := 522) (s := (v % 2)) (c := v) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) (by unfold respAt; omega)) (by omega) ?_
  refine Go.yes (pc := 523) h rfl rfl rfl ?_
  refine Go.alu (pc := 524) (ns := [1, 0, (ind (more (a v) = true))]) (w := 1) h rfl rfl rfl rfl rfl (selInd (ite_eq_left hy).symm) ?_
  refine Go.overNot (pc := 525) h rfl rfl rfl (ind_ne.2 hy) ?_
  refine Go.overNot (pc := 526) h rfl rfl rfl (ind_ne.2 hy) ?_
  refine Go.overNot (pc := 527) h rfl rfl rfl (ind_ne.2 hy) ?_
  refine Go.field (pc := 528) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
  refine Go.field (pc := 529) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
  refine Go.field (pc := 530) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
  refine Go.fence (pc := 531) h rfl rfl rfl (by omega) nofun ?_
  refine Go.fence (pc := 532) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 533) (ns := [(adr (rk k t.1) (8 * (v % 2))), 224]) (w := (adr (rk k t.1) (8 * (v % 2) + 224))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 534) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 535) (r := (rk k t.1)) (o := (8 * (v % 2) + 224)) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 536) (r := 0) (o := (8 * (v % 2) + 224)) (tx := 0) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v432 =>  ?_
  refine Go.sel (b' := [(10, 262144), (23, x23), (193, x193), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (218, (bits (a v) 48 16)), (219, 0), (278, (field k 1968 4)), (303, x303), (304, x304), (305, x305), (310, x310), (311, x311), (313, x313), (320, x320), (321, x321), (322, x322), (326, x326), (328, x328), (329, x329), (330, (v % 2)), (331, x331), (332, (v / 2 % 2)), (333, x333), (334, x334), (335, x335), (426, 1), (427, (bits (a v) 0 32)), (428, (bits (a v) 32 16))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 537) (ns := [0, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 538) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 591) (ns := [(field k 1968 4), 1]) (w := 1) h rfl rfl rfl rfl rfl (by rw [ho]; rfl) ?_
  refine Go.taken (pc := 592) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 608) (ns := [1, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 609) (ns := [(bits (a v) 0 32), (cx k t.1 % 2)]) (w := (down2 k t.1 a (v + 1))) h rfl rfl rfl rfl rfl (by simp only [a_add, down2, corner, ht, ite_false]) ?_
  refine Go.alu (pc := 610) (ns := [(bits (a v) 32 16), (cy k t.1 % 2)]) (w := (across2 k t.1 a (v + 1))) h rfl rfl rfl rfl rfl (by simp only [a_add, across2, corner, ht, ite_false]) ?_
  refine Go.alu (pc := 611) (ns := [(v % 2), 1]) (w := ((v % 2) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 612) (ns := [((v % 2) + 1), 2]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 613) (ns := [0, ((v % 2) + 1), (ind (v % 2 = 1))]) (w := ((v + 1) % 2)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 614) (ns := [1, 0, (ind (v % 2 = 1))]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 615) (ns := [(v / 2 % 2), (ind (v % 2 = 1))]) (w := ((v + 1) / 2 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.taken (pc := 616) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(10, 262144), (23, x23), (193, x193), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (217, (across2 k t.1 a (v + 1))), (218, (bits (a v) 48 16)), (219, 0), (221, (down2 k t.1 a (v + 1))), (278, (field k 1968 4)), (303, x303), (304, x304), (305, x305), (310, x310), (311, x311), (313, x313), (320, x320), (321, x321), (322, x322), (326, x326), (328, x328), (329, x329), (330, ((v + 1) % 2)), (331, x331), (332, ((v + 1) / 2 % 2)), (333, x333), (334, x334), (335, x335)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem load_last0 (h : Setup k d) {x23 x193 x218 x303 x304 x305 x310 x311 x313 x320 x321 x322 x326 x328 x329 x331 x333 x334 x335 : Nat} {S v : Nat} (ht : ¬turned k) (hy : ¬more (a v) = true)
    (cont : Go k d t a n 617 (m + 1) 2 q [(329, x329), (333, x333)] F) :
    Go k d t a (n + 37) 513 m 2 q [(10, 262144), (23, x23), (193, x193), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (218, x218), (219, 0), (278, (field k 1968 4)), (303, x303), (304, x304), (305, x305), (310, x310), (311, x311), (313, x313), (320, x320), (321, x321), (322, x322), (326, x326), (328, x328), (329, x329), (330, (v % 2)), (331, x331), (332, (v / 2 % 2)), (333, x333), (334, x334), (335, x335)] (⟨(v + 1), (S + 1), 513, m, .wbar, false⟩ :: ⟨(v + 1), (S + 1), 519, (m + 1), .wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta, false⟩ :: ⟨(v + 1), (S + 1), 522, (m + 1), .answer (v % 2) v, false⟩ :: ⟨(v + 1), (S + 1), 531, (m + 1), .fence (.proxy (.sp .shared)), false⟩ :: ⟨(v + 1), (S + 1), 532, (m + 1), .fence (.restricted (.sharedCta true)), false⟩ :: ⟨(v + 1), (S + 1), 536, (m + 1), .arrive 0 (backAt (v % 2)) 0 .relaxed .cluster, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ho : field k 1968 4 = 0 := by rw [h.host.order]; simp [ht]
  have hh := h.half
  refine Go.wbar (pc := 513) h rfl rfl rfl (by omega) rfl ?_
  refine Go.alu (pc := 514) (ns := [(v % 2), 3]) (w := (8 * (v % 2))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 515) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 516) (ns := [(adr (rk k t.1) 0), (8 * (v % 2))]) (w := (adr (rk k t.1) (8 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 517) (ns := [(adr (rk k t.1) (8 * (v % 2))), 208]) (w := (adr (rk k t.1) (8 * (v % 2) + 208))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 518) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 519) (r := (rk k t.1)) (o := (8 * (v % 2) + 208)) (u := (v / 2 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 520) (ns := [(adr (rk k t.1) (8 * (v % 2))), (8 * (v % 2))]) (w := (adr (rk k t.1) (16 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 521) (ns := [(adr (rk k t.1) (16 * (v % 2))), 352]) (w := (adr (rk k t.1) (16 * (v % 2) + 352))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.answer (pc := 522) (s := (v % 2)) (c := v) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) (by unfold respAt; omega)) (by omega) ?_
  refine Go.yes (pc := 523) h rfl rfl rfl ?_
  refine Go.alu (pc := 524) (ns := [1, 0, (ind (more (a v) = true))]) (w := 0) h rfl rfl rfl rfl rfl (selInd (ite_eq_right hy).symm) ?_
  refine Go.movNot (pc := 525) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.movNot (pc := 526) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.movNot (pc := 527) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.past (pc := 528) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.past (pc := 529) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.past (pc := 530) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.fence (pc := 531) h rfl rfl rfl (by omega) nofun ?_
  refine Go.fence (pc := 532) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 533) (ns := [(adr (rk k t.1) (8 * (v % 2))), 224]) (w := (adr (rk k t.1) (8 * (v % 2) + 224))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 534) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 535) (r := (rk k t.1)) (o := (8 * (v % 2) + 224)) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 536) (r := 0) (o := (8 * (v % 2) + 224)) (tx := 0) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v432 =>  ?_
  refine Go.sel (b' := [(10, 262144), (23, x23), (193, x193), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (218, 0), (219, 0), (278, (field k 1968 4)), (303, x303), (304, x304), (305, x305), (310, x310), (311, x311), (313, x313), (320, x320), (321, x321), (322, x322), (326, x326), (328, x328), (329, x329), (330, (v % 2)), (331, x331), (332, (v / 2 % 2)), (333, x333), (334, x334), (335, x335), (426, 0), (427, 0), (428, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 537) (ns := [0, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 538) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 591) (ns := [(field k 1968 4), 1]) (w := 1) h rfl rfl rfl rfl rfl (by rw [ho]; rfl) ?_
  refine Go.taken (pc := 592) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 608) (ns := [0, 1]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 609) (ns := [0, (cx k t.1 % 2)]) (w := (cx k t.1 % 2)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 610) (ns := [0, (cy k t.1 % 2)]) (w := (cy k t.1 % 2)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 611) (ns := [(v % 2), 1]) (w := ((v % 2) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 612) (ns := [((v % 2) + 1), 2]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 613) (ns := [0, ((v % 2) + 1), (ind (v % 2 = 1))]) (w := ((v + 1) % 2)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 614) (ns := [1, 0, (ind (v % 2 = 1))]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 615) (ns := [(v / 2 % 2), (ind (v % 2 = 1))]) (w := ((v + 1) / 2 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.past (pc := 616) h rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(329, x329), (333, x333)]) ⟨rfl, rfl, trivial⟩ ?_
  exact cont

theorem load_in1 (h : Setup k d) {x8 x9 : Nat}
    (cont : Go k d t a n 400 m 2 q [(10, 262144), (23, (rk k t.1)), (193, ((5 * 2 ^ (rk k t.1 % 2)))), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (217, (across2 k t.1 (fun _ => 0) 0)), (218, 0), (219, 0), (221, (down2 k t.1 (fun _ => 0) 0)), (278, (field k 1968 4)), (303, (steps k)), (304, (min (steps k) 8)), (305, ((K k) + 254)), (310, 4398046773376), (311, 4398046773632), (313, (adr (rk k t.1) (8192 * (rk k t.1 / 2)))), (320, (min (steps k) 8)), (321, (steps k - min (steps k) 8)), (322, ((4294967297 - min (steps k) 8) % 4294967296)), (326, (128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (328, (64 * (rk k t.1 % 2))), (329, 1), (330, 0), (331, 0), (332, 0), (333, 0), (334, 0), (335, 1)] F) :
    Go k d t a (n + 40) 360 m 2 q [(8, x8), (9, x9), (10, 262144), (13, (K k)), (23, (rk k t.1)), (191, (cx k t.1)), (193, ((5 * 2 ^ (rk k t.1 % 2)))), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (217, (across2 k t.1 (fun _ => 0) 0)), (218, 0), (219, 0), (221, (down2 k t.1 (fun _ => 0) 0)), (278, (field k 1968 4)), (296, 0), (52, 1)] F := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  have hpl := (h.place t.1.isLt).2.2.2
  refine Go.past (pc := 360) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 361) (ns := [(rk k t.1), 12]) (w := (4096 * (rk k t.1))) h rfl rfl rfl rfl rfl ((a_shl (P := 4096) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 362) (ns := [(4096 * (rk k t.1)), 8192]) (w := (8192 * (rk k t.1 / 2))) h rfl rfl rfl rfl rfl ((a_bit (k := 13) rfl (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 363) (ns := [(K k), 127]) (w := ((K k) + 127)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 364) (ns := [((K k) + 127), 31]) (w := 0) h rfl rfl rfl rfl rfl (a_sar (P := 2 ^ 31) (by omega) (by decide) (by omega)) ?_
  refine Go.alu (pc := 365) (ns := [0, 25]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 366) (ns := [((K k) + 127), 0]) (w := ((K k) + 127)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 367) (ns := [((K k) + 127), 7]) (w := (steps k)) h rfl rfl rfl rfl rfl (a_sar (P := 128) (by omega) (by decide) (by unfold steps; omega)) ?_
  refine Go.alu (pc := 368) (ns := [(steps k), 8]) (w := (min (steps k) 8)) h rfl rfl rfl rfl rfl ((a_min (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 369) (ns := [(K k), 254]) (w := ((K k) + 254)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 370) (ns := [262144, 0]) (w := 262144) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 371) (ns := [262144, 16777216]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 372) (ns := [262144, 4398046511104]) (w := 4398046773248) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 373) (ns := [4398046773248, 18446744073709551615, 1]) (w := 4398046773248) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 374) (ns := [4398046773248, 128]) (w := 4398046773376) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 375) (ns := [4398046773248, 384]) (w := 4398046773632) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 376) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 377) (ns := [(adr (rk k t.1) 0), (8192 * (rk k t.1 / 2))]) (w := (adr (rk k t.1) (8192 * (rk k t.1 / 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 378) (ns := [x8]) (w := x8) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 379) (ns := [x9]) (w := x9) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 380) (ns := [(K k), 4294967295]) (w := (K k - 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 381) (ns := [(K k - 1), 4294967041]) (w := 1) h rfl rfl rfl rfl rfl ((a_ltu ..).trans (ind_one (by omega))) ?_
  refine Go.alu (pc := 382) (ns := [4294967295, 0, 1]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 383) (ns := [(min (steps k) 8), 4294967295]) (w := (min (steps k) 8 - 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.sel (b' := [(10, 262144), (23, (rk k t.1)), (52, 1), (191, (cx k t.1)), (193, ((5 * 2 ^ (rk k t.1 % 2)))), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (217, (across2 k t.1 (fun _ => 0) 0)), (218, 0), (219, 0), (221, (down2 k t.1 (fun _ => 0) 0)), (278, (field k 1968 4)), (298, (8192 * (rk k t.1 / 2))), (303, (steps k)), (304, (min (steps k) 8)), (305, ((K k) + 254)), (310, 4398046773376), (311, 4398046773632), (313, (adr (rk k t.1) (8192 * (rk k t.1 / 2)))), (319, (min (steps k) 8 - 1))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 384) (ns := [(min (steps k) 8 - 1), 1]) (w := (min (steps k) 8)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 385) (ns := [(steps k), (min (steps k) 8)]) (w := (steps k - min (steps k) 8)) h rfl rfl rfl rfl rfl ((a_sub_nat (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 386) (ns := [(min (steps k) 8 - 1)]) (w := ((4294967297 - min (steps k) 8) % 4294967296)) h rfl rfl rfl rfl rfl (a_neg (by omega) (by omega)) ?_
  refine Go.alu (pc := 387) (ns := [(8192 * (rk k t.1 / 2)), 7]) (w := (64 * (rk k t.1 / 2))) h rfl rfl rfl rfl rfl ((a_shr_div (P := 128) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 388) (ns := [(cx k t.1), 7]) (w := ((cx k t.1 * 128 % 2 ^ 32))) h rfl rfl rfl rfl rfl ((a_shl (P := 128) (by decide)).trans rfl) ?_
  refine Go.alu (pc := 389) (ns := [((cx k t.1 * 128 % 2 ^ 32)), 128]) (w := (128 * (rk k t.1 % 2))) h rfl rfl rfl rfl rfl ((a_bit (k := 7) rfl (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 390) (ns := [(64 * (rk k t.1 / 2)), (128 * (rk k t.1 % 2))]) (w := (128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))) h rfl rfl rfl rfl rfl (above (j := 7) (by omega) (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 391) (ns := [(cx k t.1), 6]) (w := ((cx k t.1 * 64 % 2 ^ 32))) h rfl rfl rfl rfl rfl ((a_shl (P := 64) (by decide)).trans rfl) ?_
  refine Go.alu (pc := 392) (ns := [((cx k t.1 * 64 % 2 ^ 32)), 64]) (w := (64 * (rk k t.1 % 2))) h rfl rfl rfl rfl rfl ((a_bit (k := 6) rfl (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 393) (ns := [1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 394) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 395) (ns := [1]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 396) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 397) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 398) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 399) (ns := [1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(10, 262144), (23, (rk k t.1)), (193, ((5 * 2 ^ (rk k t.1 % 2)))), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (217, (across2 k t.1 (fun _ => 0) 0)), (218, 0), (219, 0), (221, (down2 k t.1 (fun _ => 0) 0)), (278, (field k 1968 4)), (303, (steps k)), (304, (min (steps k) 8)), (305, ((K k) + 254)), (310, 4398046773376), (311, 4398046773632), (313, (adr (rk k t.1) (8192 * (rk k t.1 / 2)))), (320, (min (steps k) 8)), (321, (steps k - min (steps k) 8)), (322, ((4294967297 - min (steps k) 8) % 4294967296)), (326, (128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (328, (64 * (rk k t.1 % 2))), (329, 1), (330, 0), (331, 0), (332, 0), (333, 0), (334, 0), (335, 1)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem load_in0 (h : Setup k d) {x8 x9 : Nat}
    (cont : Go k d t a n 400 m 2 q [(10, 262144), (23, (rk k t.1)), (193, ((5 * 2 ^ (rk k t.1 % 2)))), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (217, (across2 k t.1 (fun _ => 0) 0)), (218, 0), (219, 0), (221, (down2 k t.1 (fun _ => 0) 0)), (278, (field k 1968 4)), (303, (steps k)), (304, (min (steps k) 8)), (305, ((K k) + 254)), (310, 4398046773376), (311, 4398046773632), (313, (adr (rk k t.1) (8192 * (rk k t.1 / 2)))), (320, (min (steps k) 8)), (321, (steps k - min (steps k) 8)), (322, ((4294967297 - min (steps k) 8) % 4294967296)), (326, (128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (328, (64 * (rk k t.1 % 2))), (329, 1), (330, 0), (331, 1), (332, 0), (333, 0), (334, 0), (335, 1)] F) :
    Go k d t a (n + 40) 360 m 2 q [(8, x8), (9, x9), (10, 262144), (13, (K k)), (23, (rk k t.1)), (191, (cx k t.1)), (193, ((5 * 2 ^ (rk k t.1 % 2)))), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (217, (across2 k t.1 (fun _ => 0) 0)), (218, 0), (219, 0), (221, (down2 k t.1 (fun _ => 0) 0)), (278, (field k 1968 4)), (296, 0), (52, 0)] F := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  have hpl := (h.place t.1.isLt).2.2.2
  refine Go.past (pc := 360) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 361) (ns := [(rk k t.1), 12]) (w := (4096 * (rk k t.1))) h rfl rfl rfl rfl rfl ((a_shl (P := 4096) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 362) (ns := [(4096 * (rk k t.1)), 8192]) (w := (8192 * (rk k t.1 / 2))) h rfl rfl rfl rfl rfl ((a_bit (k := 13) rfl (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 363) (ns := [(K k), 127]) (w := ((K k) + 127)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 364) (ns := [((K k) + 127), 31]) (w := 0) h rfl rfl rfl rfl rfl (a_sar (P := 2 ^ 31) (by omega) (by decide) (by omega)) ?_
  refine Go.alu (pc := 365) (ns := [0, 25]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 366) (ns := [((K k) + 127), 0]) (w := ((K k) + 127)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 367) (ns := [((K k) + 127), 7]) (w := (steps k)) h rfl rfl rfl rfl rfl (a_sar (P := 128) (by omega) (by decide) (by unfold steps; omega)) ?_
  refine Go.alu (pc := 368) (ns := [(steps k), 8]) (w := (min (steps k) 8)) h rfl rfl rfl rfl rfl ((a_min (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 369) (ns := [(K k), 254]) (w := ((K k) + 254)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 370) (ns := [262144, 0]) (w := 262144) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 371) (ns := [262144, 16777216]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 372) (ns := [262144, 4398046511104]) (w := 4398046773248) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 373) (ns := [4398046773248, 18446744073709551615, 1]) (w := 4398046773248) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 374) (ns := [4398046773248, 128]) (w := 4398046773376) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 375) (ns := [4398046773248, 384]) (w := 4398046773632) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 376) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 377) (ns := [(adr (rk k t.1) 0), (8192 * (rk k t.1 / 2))]) (w := (adr (rk k t.1) (8192 * (rk k t.1 / 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 378) (ns := [x8]) (w := x8) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 379) (ns := [x9]) (w := x9) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 380) (ns := [(K k), 4294967295]) (w := (K k - 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 381) (ns := [(K k - 1), 4294967041]) (w := 1) h rfl rfl rfl rfl rfl ((a_ltu ..).trans (ind_one (by omega))) ?_
  refine Go.alu (pc := 382) (ns := [4294967295, 0, 1]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 383) (ns := [(min (steps k) 8), 4294967295]) (w := (min (steps k) 8 - 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.sel (b' := [(10, 262144), (23, (rk k t.1)), (52, 0), (191, (cx k t.1)), (193, ((5 * 2 ^ (rk k t.1 % 2)))), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (217, (across2 k t.1 (fun _ => 0) 0)), (218, 0), (219, 0), (221, (down2 k t.1 (fun _ => 0) 0)), (278, (field k 1968 4)), (298, (8192 * (rk k t.1 / 2))), (303, (steps k)), (304, (min (steps k) 8)), (305, ((K k) + 254)), (310, 4398046773376), (311, 4398046773632), (313, (adr (rk k t.1) (8192 * (rk k t.1 / 2)))), (319, (min (steps k) 8 - 1))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 384) (ns := [(min (steps k) 8 - 1), 1]) (w := (min (steps k) 8)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 385) (ns := [(steps k), (min (steps k) 8)]) (w := (steps k - min (steps k) 8)) h rfl rfl rfl rfl rfl ((a_sub_nat (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 386) (ns := [(min (steps k) 8 - 1)]) (w := ((4294967297 - min (steps k) 8) % 4294967296)) h rfl rfl rfl rfl rfl (a_neg (by omega) (by omega)) ?_
  refine Go.alu (pc := 387) (ns := [(8192 * (rk k t.1 / 2)), 7]) (w := (64 * (rk k t.1 / 2))) h rfl rfl rfl rfl rfl ((a_shr_div (P := 128) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 388) (ns := [(cx k t.1), 7]) (w := ((cx k t.1 * 128 % 2 ^ 32))) h rfl rfl rfl rfl rfl ((a_shl (P := 128) (by decide)).trans rfl) ?_
  refine Go.alu (pc := 389) (ns := [((cx k t.1 * 128 % 2 ^ 32)), 128]) (w := (128 * (rk k t.1 % 2))) h rfl rfl rfl rfl rfl ((a_bit (k := 7) rfl (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 390) (ns := [(64 * (rk k t.1 / 2)), (128 * (rk k t.1 % 2))]) (w := (128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))) h rfl rfl rfl rfl rfl (above (j := 7) (by omega) (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 391) (ns := [(cx k t.1), 6]) (w := ((cx k t.1 * 64 % 2 ^ 32))) h rfl rfl rfl rfl rfl ((a_shl (P := 64) (by decide)).trans rfl) ?_
  refine Go.alu (pc := 392) (ns := [((cx k t.1 * 64 % 2 ^ 32)), 64]) (w := (64 * (rk k t.1 % 2))) h rfl rfl rfl rfl rfl ((a_bit (k := 6) rfl (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 393) (ns := [1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 394) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 395) (ns := [0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 396) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 397) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 398) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 399) (ns := [1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(10, 262144), (23, (rk k t.1)), (193, ((5 * 2 ^ (rk k t.1 % 2)))), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (217, (across2 k t.1 (fun _ => 0) 0)), (218, 0), (219, 0), (221, (down2 k t.1 (fun _ => 0) 0)), (278, (field k 1968 4)), (303, (steps k)), (304, (min (steps k) 8)), (305, ((K k) + 254)), (310, 4398046773376), (311, 4398046773632), (313, (adr (rk k t.1) (8192 * (rk k t.1 / 2)))), (320, (min (steps k) 8)), (321, (steps k - min (steps k) 8)), (322, ((4294967297 - min (steps k) 8) % 4294967296)), (326, (128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (328, (64 * (rk k t.1 % 2))), (329, 1), (330, 0), (331, 1), (332, 0), (333, 0), (334, 0), (335, 1)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem load_head1 (h : Setup k d) {x10 x193 x194 x195 x218 x219 x278 x303 x304 x310 x311 x313 x320 x321 x329 x330 x331 x332 : Nat} {v g : Nat} (hr : (rk k t.1) = 0)
    (cont : Go k d t a n 428 m 2 q [(10, x10), (23, (rk k t.1)), (193, x193), (194, x194), (195, x195), (218, x218), (219, x219), (278, x278), (303, x303), (304, x304), (305, ((K k) + 254)), (310, x310), (311, x311), (313, x313), (320, x320), (321, x321), (322, ((4294967297 - min (steps k) 8) % 4294967296)), (326, (128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (328, (64 * (rk k t.1 % 2))), (329, x329), (330, x330), (331, x331), (332, x332), (334, ((v + 1) % 2)), (335, (1 - (v + 1) / 2 % 2)), (353, ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (355, ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2))), (357, 0), (358, ((4294967297 - min (steps k) 8) % 4294967296)), (359, (g % 8))] F) :
    Go k d t a (n + 28) 400 m 2 q [(10, x10), (23, (rk k t.1)), (193, x193), (194, x194), (195, x195), (217, (across2 k t.1 a v)), (218, x218), (219, x219), (221, (down2 k t.1 a v)), (278, x278), (303, x303), (304, x304), (305, ((K k) + 254)), (310, x310), (311, x311), (313, x313), (320, x320), (321, x321), (322, ((4294967297 - min (steps k) 8) % 4294967296)), (326, (128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (328, (64 * (rk k t.1 % 2))), (329, x329), (330, x330), (331, x331), (332, x332), (333, (g % 8)), (334, (v % 2)), (335, (1 - v / 2 % 2))] (⟨(v + 1), 0, 407, m, .wait (askedAt (v % 2)) (odd (v / 2)) .acquire .cta, false⟩ :: ⟨(v + 1), 0, 409, m, .arrive 0 (goAt (v % 2)) 0 .release .cta, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  have hfr : firstRow k t.1 a v % 256 = 0 ∧ firstRow k t.1 a v < 4294967296 := first_row
  have hfc : firstCol k t.1 a v % 128 = 0 ∧ firstCol k t.1 a v < 4294967296 := first_col
  have hdv : (down2 k t.1 a v) < 4294967296 := Nat.mod_lt _ (by decide)
  refine Go.alu (pc := 400) (ns := [(rk k t.1), 0]) (w := (ind (¬(rk k t.1) = 0))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.past (pc := 401) h rfl rfl rfl (ind_zero (not_not_intro hr)) ?_
  refine Go.alu (pc := 402) (ns := [(v % 2), 3]) (w := (8 * (v % 2))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 403) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 404) (ns := [(adr (rk k t.1) 0), (8 * (v % 2))]) (w := (adr (rk k t.1) (8 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 405) (ns := [(adr (rk k t.1) (8 * (v % 2))), 320]) (w := (adr (rk k t.1) (8 * (v % 2) + 320))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 406) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 407) (r := (rk k t.1)) (o := (8 * (v % 2) + 320)) (u := (1 - v / 2 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 408) (ns := [(adr (rk k t.1) (8 * (v % 2))), 304]) (w := (adr (rk k t.1) (8 * (v % 2) + 304))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.arrive (pc := 409) (r := (rk k t.1)) (o := (8 * (v % 2) + 304)) (tx := 0) h rfl rfl rfl (by omega) (.inl ⟨rfl, rfl⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) hr.symm (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v344 =>  ?_
  refine Go.alu (pc := 410) (ns := [(v % 2), 1]) (w := ((v % 2) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 411) (ns := [((v % 2) + 1), 2]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 412) (ns := [0, ((v % 2) + 1), (ind (v % 2 = 1))]) (w := ((v + 1) % 2)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 413) (ns := [1, 0, (ind (v % 2 = 1))]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 414) (ns := [(1 - v / 2 % 2), (ind (v % 2 = 1))]) (w := (1 - (v + 1) / 2 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 415) (ns := [((K k) + 254), 255]) (w := 0) h rfl rfl rfl rfl rfl ((a_ltu ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 416) (ns := [(down2 k t.1 a v), 31]) (w := ((down2 k t.1 a v) / 2 ^ 31)) h rfl rfl rfl rfl rfl ((a_shr_div (P := 2147483648) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 417) (ns := [(down2 k t.1 a v), ((down2 k t.1 a v) / 2 ^ 31)]) (w := (((down2 k t.1 a v) + (down2 k t.1 a v) / 2 ^ 31) % 2 ^ 32)) h rfl rfl rfl rfl rfl (a_add ..) ?_
  refine Go.alu (pc := 418) (ns := [(((down2 k t.1 a v) + (down2 k t.1 a v) / 2 ^ 31) % 2 ^ 32), 7]) (w := (((((down2 k t.1 a v) + (down2 k t.1 a v) / 2 ^ 31) % 2 ^ 32) * 128 % 2 ^ 32))) h rfl rfl rfl rfl rfl (a_shl (P := 128) (by decide)) ?_
  refine Go.alu (pc := 419) (ns := [(((((down2 k t.1 a v) + (down2 k t.1 a v) / 2 ^ 31) % 2 ^ 32) * 128 % 2 ^ 32)), 4294967040]) (w := (firstRow k t.1 a v)) h rfl rfl rfl rfl rfl ((highs (by omega)).trans rfl) ?_
  refine Go.alu (pc := 420) (ns := [(128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2)), (firstRow k t.1 a v)]) (w := ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))) h rfl rfl rfl rfl rfl (above (j := 8) (by omega) (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 421) (ns := [(across2 k t.1 a v), 7]) (w := (firstCol k t.1 a v)) h rfl rfl rfl rfl rfl ((a_shl (P := 128) (by decide)).trans rfl) ?_
  refine Go.alu (pc := 422) (ns := [(firstCol k t.1 a v), (64 * (rk k t.1 % 2))]) (w := ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2))) h rfl rfl rfl rfl rfl (below (j := 7) (by omega) (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 423) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(10, x10), (23, (rk k t.1)), (193, x193), (194, x194), (195, x195), (218, x218), (219, x219), (278, x278), (303, x303), (304, x304), (305, ((K k) + 254)), (310, x310), (311, x311), (313, x313), (320, x320), (321, x321), (322, ((4294967297 - min (steps k) 8) % 4294967296)), (326, (128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (328, (64 * (rk k t.1 % 2))), (329, x329), (330, x330), (331, x331), (332, x332), (333, (g % 8)), (334, ((v + 1) % 2)), (335, (1 - (v + 1) / 2 % 2)), (348, 0), (353, ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (355, ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2))), (356, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.past (pc := 424) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 425) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 426) (ns := [((4294967297 - min (steps k) 8) % 4294967296)]) (w := ((4294967297 - min (steps k) 8) % 4294967296)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 427) (ns := [(g % 8)]) (w := (g % 8)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(10, x10), (23, (rk k t.1)), (193, x193), (194, x194), (195, x195), (218, x218), (219, x219), (278, x278), (303, x303), (304, x304), (305, ((K k) + 254)), (310, x310), (311, x311), (313, x313), (320, x320), (321, x321), (322, ((4294967297 - min (steps k) 8) % 4294967296)), (326, (128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (328, (64 * (rk k t.1 % 2))), (329, x329), (330, x330), (331, x331), (332, x332), (334, ((v + 1) % 2)), (335, (1 - (v + 1) / 2 % 2)), (353, ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (355, ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2))), (357, 0), (358, ((4294967297 - min (steps k) 8) % 4294967296)), (359, (g % 8))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem load_head0 (h : Setup k d) {x10 x193 x194 x195 x218 x219 x278 x303 x304 x310 x311 x313 x320 x321 x329 x330 x331 x332 x334 x335 : Nat} {v g : Nat} (hr : ¬(rk k t.1) = 0)
    (cont : Go k d t a n 428 m 2 q [(10, x10), (23, (rk k t.1)), (193, x193), (194, x194), (195, x195), (218, x218), (219, x219), (278, x278), (303, x303), (304, x304), (305, ((K k) + 254)), (310, x310), (311, x311), (313, x313), (320, x320), (321, x321), (322, ((4294967297 - min (steps k) 8) % 4294967296)), (326, (128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (328, (64 * (rk k t.1 % 2))), (329, x329), (330, x330), (331, x331), (332, x332), (334, x334), (335, x335), (353, ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (355, ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2))), (357, 0), (358, ((4294967297 - min (steps k) 8) % 4294967296)), (359, (g % 8))] F) :
    Go k d t a (n + 15) 400 m 2 q [(10, x10), (23, (rk k t.1)), (193, x193), (194, x194), (195, x195), (217, (across2 k t.1 a v)), (218, x218), (219, x219), (221, (down2 k t.1 a v)), (278, x278), (303, x303), (304, x304), (305, ((K k) + 254)), (310, x310), (311, x311), (313, x313), (320, x320), (321, x321), (322, ((4294967297 - min (steps k) 8) % 4294967296)), (326, (128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (328, (64 * (rk k t.1 % 2))), (329, x329), (330, x330), (331, x331), (332, x332), (333, (g % 8)), (334, x334), (335, x335)] F := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  have hfr : firstRow k t.1 a v % 256 = 0 ∧ firstRow k t.1 a v < 4294967296 := first_row
  have hfc : firstCol k t.1 a v % 128 = 0 ∧ firstCol k t.1 a v < 4294967296 := first_col
  have hdv : (down2 k t.1 a v) < 4294967296 := Nat.mod_lt _ (by decide)
  refine Go.alu (pc := 400) (ns := [(rk k t.1), 0]) (w := (ind (¬(rk k t.1) = 0))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.taken (pc := 401) h rfl rfl rfl (ind_ne.2 hr) ?_
  refine Go.alu (pc := 415) (ns := [((K k) + 254), 255]) (w := 0) h rfl rfl rfl rfl rfl ((a_ltu ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 416) (ns := [(down2 k t.1 a v), 31]) (w := ((down2 k t.1 a v) / 2 ^ 31)) h rfl rfl rfl rfl rfl ((a_shr_div (P := 2147483648) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 417) (ns := [(down2 k t.1 a v), ((down2 k t.1 a v) / 2 ^ 31)]) (w := (((down2 k t.1 a v) + (down2 k t.1 a v) / 2 ^ 31) % 2 ^ 32)) h rfl rfl rfl rfl rfl (a_add ..) ?_
  refine Go.alu (pc := 418) (ns := [(((down2 k t.1 a v) + (down2 k t.1 a v) / 2 ^ 31) % 2 ^ 32), 7]) (w := (((((down2 k t.1 a v) + (down2 k t.1 a v) / 2 ^ 31) % 2 ^ 32) * 128 % 2 ^ 32))) h rfl rfl rfl rfl rfl (a_shl (P := 128) (by decide)) ?_
  refine Go.alu (pc := 419) (ns := [(((((down2 k t.1 a v) + (down2 k t.1 a v) / 2 ^ 31) % 2 ^ 32) * 128 % 2 ^ 32)), 4294967040]) (w := (firstRow k t.1 a v)) h rfl rfl rfl rfl rfl ((highs (by omega)).trans rfl) ?_
  refine Go.alu (pc := 420) (ns := [(128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2)), (firstRow k t.1 a v)]) (w := ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))) h rfl rfl rfl rfl rfl (above (j := 8) (by omega) (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 421) (ns := [(across2 k t.1 a v), 7]) (w := (firstCol k t.1 a v)) h rfl rfl rfl rfl rfl ((a_shl (P := 128) (by decide)).trans rfl) ?_
  refine Go.alu (pc := 422) (ns := [(firstCol k t.1 a v), (64 * (rk k t.1 % 2))]) (w := ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2))) h rfl rfl rfl rfl rfl (below (j := 7) (by omega) (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 423) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 424) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 425) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 426) (ns := [((4294967297 - min (steps k) 8) % 4294967296)]) (w := ((4294967297 - min (steps k) 8) % 4294967296)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 427) (ns := [(g % 8)]) (w := (g % 8)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(10, x10), (23, (rk k t.1)), (193, x193), (194, x194), (195, x195), (218, x218), (219, x219), (278, x278), (303, x303), (304, x304), (305, ((K k) + 254)), (310, x310), (311, x311), (313, x313), (320, x320), (321, x321), (322, ((4294967297 - min (steps k) 8) % 4294967296)), (326, (128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (328, (64 * (rk k t.1 % 2))), (329, x329), (330, x330), (331, x331), (332, x332), (334, x334), (335, x335), (353, ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (355, ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2))), (357, 0), (358, ((4294967297 - min (steps k) 8) % 4294967296)), (359, (g % 8))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem load_end (h : Setup k d) {V g : Nat} :
    Go k d t a 72 617 m 2 q [(329, (1 - g / 8 % 2)), (333, (g % 8))] (⟨(V + 1), 0, 622, m, .wait (emptyAt ((g + 0) % 8)) (odd ((g + 0) / 8)) .relaxed .cluster, false⟩ :: ⟨(V + 1), 0, 631, m, .wait (emptyAt ((g + 1) % 8)) (odd ((g + 1) / 8)) .relaxed .cluster, false⟩ :: ⟨(V + 1), 0, 640, m, .wait (emptyAt ((g + 2) % 8)) (odd ((g + 2) / 8)) .relaxed .cluster, false⟩ :: ⟨(V + 1), 0, 649, m, .wait (emptyAt ((g + 3) % 8)) (odd ((g + 3) / 8)) .relaxed .cluster, false⟩ :: ⟨(V + 1), 0, 658, m, .wait (emptyAt ((g + 4) % 8)) (odd ((g + 4) / 8)) .relaxed .cluster, false⟩ :: ⟨(V + 1), 0, 667, m, .wait (emptyAt ((g + 5) % 8)) (odd ((g + 5) / 8)) .relaxed .cluster, false⟩ :: ⟨(V + 1), 0, 676, m, .wait (emptyAt ((g + 6) % 8)) (odd ((g + 6) / 8)) .relaxed .cluster, false⟩ :: ⟨(V + 1), 0, 685, m, .wait (emptyAt ((g + 7) % 8)) (odd ((g + 7) / 8)) .relaxed .cluster, false⟩ :: []) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.alu (pc := 617) (ns := [(g % 8), 3]) (w := (8 * (g % 8))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 618) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 619) (ns := [(adr (rk k t.1) 0), (8 * (g % 8))]) (w := (adr (rk k t.1) (8 * (g % 8)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 620) (ns := [(adr (rk k t.1) (8 * (g % 8))), 64]) (w := (adr (rk k t.1) (8 * (g % 8) + 64))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 621) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 622) (r := (rk k t.1)) (o := (8 * (g % 8) + 64)) (u := (1 - g / 8 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 623) (ns := [(g % 8), 1]) (w := ((g % 8) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 624) (ns := [((g % 8) + 1), 8]) (w := (ind ((g + 0) % 8 = 7))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 625) (ns := [0, ((g % 8) + 1), (ind ((g + 0) % 8 = 7))]) (w := ((g + 1) % 8)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 626) (ns := [1, 0, (ind ((g + 0) % 8 = 7))]) (w := (ind ((g + 0) % 8 = 7))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 627) (ns := [(1 - g / 8 % 2), (ind ((g + 0) % 8 = 7))]) (w := (1 - (g + 1) / 8 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 628) (ns := [((g + 1) % 8), 3]) (w := (8 * ((g + 1) % 8))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 629) (ns := [(adr (rk k t.1) 0), (8 * ((g + 1) % 8))]) (w := (adr (rk k t.1) (8 * ((g + 1) % 8)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 630) (ns := [(adr (rk k t.1) (8 * ((g + 1) % 8))), 64]) (w := (adr (rk k t.1) (8 * ((g + 1) % 8) + 64))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.wait (pc := 631) (r := (rk k t.1)) (o := (8 * ((g + 1) % 8) + 64)) (u := (1 - (g + 1) / 8 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 632) (ns := [((g + 1) % 8), 1]) (w := (((g + 1) % 8) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 633) (ns := [(((g + 1) % 8) + 1), 8]) (w := (ind ((g + 1) % 8 = 7))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 634) (ns := [0, (((g + 1) % 8) + 1), (ind ((g + 1) % 8 = 7))]) (w := ((g + 2) % 8)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 635) (ns := [1, 0, (ind ((g + 1) % 8 = 7))]) (w := (ind ((g + 1) % 8 = 7))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 636) (ns := [(1 - (g + 1) / 8 % 2), (ind ((g + 1) % 8 = 7))]) (w := (1 - (g + 2) / 8 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 637) (ns := [((g + 2) % 8), 3]) (w := (8 * ((g + 2) % 8))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 638) (ns := [(adr (rk k t.1) 0), (8 * ((g + 2) % 8))]) (w := (adr (rk k t.1) (8 * ((g + 2) % 8)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 639) (ns := [(adr (rk k t.1) (8 * ((g + 2) % 8))), 64]) (w := (adr (rk k t.1) (8 * ((g + 2) % 8) + 64))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.wait (pc := 640) (r := (rk k t.1)) (o := (8 * ((g + 2) % 8) + 64)) (u := (1 - (g + 2) / 8 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 641) (ns := [((g + 2) % 8), 1]) (w := (((g + 2) % 8) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 642) (ns := [(((g + 2) % 8) + 1), 8]) (w := (ind ((g + 2) % 8 = 7))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 643) (ns := [0, (((g + 2) % 8) + 1), (ind ((g + 2) % 8 = 7))]) (w := ((g + 3) % 8)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 644) (ns := [1, 0, (ind ((g + 2) % 8 = 7))]) (w := (ind ((g + 2) % 8 = 7))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 645) (ns := [(1 - (g + 2) / 8 % 2), (ind ((g + 2) % 8 = 7))]) (w := (1 - (g + 3) / 8 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 646) (ns := [((g + 3) % 8), 3]) (w := (8 * ((g + 3) % 8))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 647) (ns := [(adr (rk k t.1) 0), (8 * ((g + 3) % 8))]) (w := (adr (rk k t.1) (8 * ((g + 3) % 8)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 648) (ns := [(adr (rk k t.1) (8 * ((g + 3) % 8))), 64]) (w := (adr (rk k t.1) (8 * ((g + 3) % 8) + 64))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.wait (pc := 649) (r := (rk k t.1)) (o := (8 * ((g + 3) % 8) + 64)) (u := (1 - (g + 3) / 8 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 650) (ns := [((g + 3) % 8), 1]) (w := (((g + 3) % 8) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 651) (ns := [(((g + 3) % 8) + 1), 8]) (w := (ind ((g + 3) % 8 = 7))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 652) (ns := [0, (((g + 3) % 8) + 1), (ind ((g + 3) % 8 = 7))]) (w := ((g + 4) % 8)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 653) (ns := [1, 0, (ind ((g + 3) % 8 = 7))]) (w := (ind ((g + 3) % 8 = 7))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 654) (ns := [(1 - (g + 3) / 8 % 2), (ind ((g + 3) % 8 = 7))]) (w := (1 - (g + 4) / 8 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 655) (ns := [((g + 4) % 8), 3]) (w := (8 * ((g + 4) % 8))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 656) (ns := [(adr (rk k t.1) 0), (8 * ((g + 4) % 8))]) (w := (adr (rk k t.1) (8 * ((g + 4) % 8)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 657) (ns := [(adr (rk k t.1) (8 * ((g + 4) % 8))), 64]) (w := (adr (rk k t.1) (8 * ((g + 4) % 8) + 64))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.wait (pc := 658) (r := (rk k t.1)) (o := (8 * ((g + 4) % 8) + 64)) (u := (1 - (g + 4) / 8 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 659) (ns := [((g + 4) % 8), 1]) (w := (((g + 4) % 8) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 660) (ns := [(((g + 4) % 8) + 1), 8]) (w := (ind ((g + 4) % 8 = 7))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 661) (ns := [0, (((g + 4) % 8) + 1), (ind ((g + 4) % 8 = 7))]) (w := ((g + 5) % 8)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 662) (ns := [1, 0, (ind ((g + 4) % 8 = 7))]) (w := (ind ((g + 4) % 8 = 7))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 663) (ns := [(1 - (g + 4) / 8 % 2), (ind ((g + 4) % 8 = 7))]) (w := (1 - (g + 5) / 8 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 664) (ns := [((g + 5) % 8), 3]) (w := (8 * ((g + 5) % 8))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 665) (ns := [(adr (rk k t.1) 0), (8 * ((g + 5) % 8))]) (w := (adr (rk k t.1) (8 * ((g + 5) % 8)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 666) (ns := [(adr (rk k t.1) (8 * ((g + 5) % 8))), 64]) (w := (adr (rk k t.1) (8 * ((g + 5) % 8) + 64))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.wait (pc := 667) (r := (rk k t.1)) (o := (8 * ((g + 5) % 8) + 64)) (u := (1 - (g + 5) / 8 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 668) (ns := [((g + 5) % 8), 1]) (w := (((g + 5) % 8) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 669) (ns := [(((g + 5) % 8) + 1), 8]) (w := (ind ((g + 5) % 8 = 7))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 670) (ns := [0, (((g + 5) % 8) + 1), (ind ((g + 5) % 8 = 7))]) (w := ((g + 6) % 8)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 671) (ns := [1, 0, (ind ((g + 5) % 8 = 7))]) (w := (ind ((g + 5) % 8 = 7))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 672) (ns := [(1 - (g + 5) / 8 % 2), (ind ((g + 5) % 8 = 7))]) (w := (1 - (g + 6) / 8 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 673) (ns := [((g + 6) % 8), 3]) (w := (8 * ((g + 6) % 8))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 674) (ns := [(adr (rk k t.1) 0), (8 * ((g + 6) % 8))]) (w := (adr (rk k t.1) (8 * ((g + 6) % 8)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 675) (ns := [(adr (rk k t.1) (8 * ((g + 6) % 8))), 64]) (w := (adr (rk k t.1) (8 * ((g + 6) % 8) + 64))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.wait (pc := 676) (r := (rk k t.1)) (o := (8 * ((g + 6) % 8) + 64)) (u := (1 - (g + 6) / 8 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 677) (ns := [((g + 6) % 8), 1]) (w := (((g + 6) % 8) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 678) (ns := [(((g + 6) % 8) + 1), 8]) (w := (ind ((g + 6) % 8 = 7))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 679) (ns := [0, (((g + 6) % 8) + 1), (ind ((g + 6) % 8 = 7))]) (w := ((g + 7) % 8)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 680) (ns := [1, 0, (ind ((g + 6) % 8 = 7))]) (w := (ind ((g + 6) % 8 = 7))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 681) (ns := [(1 - (g + 6) / 8 % 2), (ind ((g + 6) % 8 = 7))]) (w := (1 - (g + 7) / 8 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 682) (ns := [((g + 7) % 8), 3]) (w := (8 * ((g + 7) % 8))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 683) (ns := [(adr (rk k t.1) 0), (8 * ((g + 7) % 8))]) (w := (adr (rk k t.1) (8 * ((g + 7) % 8)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 684) (ns := [(adr (rk k t.1) (8 * ((g + 7) % 8))), 64]) (w := (adr (rk k t.1) (8 * ((g + 7) % 8) + 64))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.wait (pc := 685) (r := (rk k t.1)) (o := (8 * ((g + 7) % 8) + 64)) (u := (1 - (g + 7) / 8 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.jump (pc := 686) h rfl rfl ?_
  exact Go.mono (Go.exit (n := 0) (pc := 1950) h rfl rfl) (by omega)

end
end Lachesis.GemmListener
