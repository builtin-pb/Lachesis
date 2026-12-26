import Kernels.Gemm.LoadingBase

/-! # The loading warp: between the fillings, the answer read, and the end

Written by `scripts/loading.py`. -/

namespace Lachesis.Gemm
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {a : Nat → Nat} {n m : Nat} {q : St} {F : List Entry}

theorem load_next1 (h : Setup k d) {x10 x23 x194 x199 x204 x207 x211 x212 x213 x241 x242 x300 x323 x324 x325 x330 x331 x333 x341 x342 x346 x348 x349 x350 x351 x352 x354 x355 x373 x375 x377 : Nat} {j g : Nat} (hj : j + 1 < min (steps k) 8)
    (cont : Go k d t a n 448 m 2 q [(10, x10), (23, x23), (194, x194), (199, x199), (204, x204), (207, x207), (211, x211), (212, x212), (213, x213), (241, x241), (242, x242), (300, x300), (323, x323), (324, x324), (325, x325), (330, x330), (331, x331), (333, x333), (340, (min (steps k) 8)), (341, x341), (342, x342), (346, x346), (348, x348), (349, x349), (350, x350), (351, x351), (352, x352), (354, x354), (355, x355), (373, x373), (375, x375), (377, x377), (378, (128 * j + 128)), (379, ((4294967297 - min (steps k) 8 + (j + 1)) % 4294967296)), (380, ((g + 1) % 8))] F) :
    Go k d t a (n + 6) 493 m 2 q [(10, x10), (23, x23), (194, x194), (199, x199), (204, x204), (207, x207), (211, x211), (212, x212), (213, x213), (241, x241), (242, x242), (300, x300), (323, x323), (324, x324), (325, x325), (330, x330), (331, x331), (333, x333), (340, (min (steps k) 8)), (341, x341), (342, x342), (346, x346), (348, x348), (349, x349), (350, x350), (351, x351), (352, x352), (353, ((g + 1) % 8)), (354, x354), (355, x355), (373, x373), (375, x375), (377, x377), (378, (128 * j)), (379, ((4294967297 - min (steps k) 8 + j) % 4294967296))] F := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.alu (pc := 493) (ns := [((4294967297 - min (steps k) 8 + j) % 4294967296), 1]) (w := ((4294967297 - min (steps k) 8 + (j + 1)) % 4294967296)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 494) (ns := [(128 * j), 128]) (w := (128 * j + 128)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 495) (ns := [((4294967297 - min (steps k) 8 + (j + 1)) % 4294967296), 1]) (w := 1) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.alu (pc := 496) (ns := [((g + 1) % 8)]) (w := ((g + 1) % 8)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 497) (ns := [(min (steps k) 8)]) (w := (min (steps k) 8)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 498) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(10, x10), (23, x23), (194, x194), (199, x199), (204, x204), (207, x207), (211, x211), (212, x212), (213, x213), (241, x241), (242, x242), (300, x300), (323, x323), (324, x324), (325, x325), (330, x330), (331, x331), (333, x333), (340, (min (steps k) 8)), (341, x341), (342, x342), (346, x346), (348, x348), (349, x349), (350, x350), (351, x351), (352, x352), (354, x354), (355, x355), (373, x373), (375, x375), (377, x377), (378, (128 * j + 128)), (379, ((4294967297 - min (steps k) 8 + (j + 1)) % 4294967296)), (380, ((g + 1) % 8))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem load_out1 (h : Setup k d) {x10 x23 x194 x199 x204 x207 x211 x212 x213 x241 x242 x300 x325 x330 x331 x333 x341 x342 x346 x348 x349 x350 x351 x352 x354 x355 x373 x375 x377 : Nat} {j g : Nat} (hj : j + 1 = min (steps k) 8) (h8 : steps k ≤ 8)
    (cont : Go k d t a n 552 m 2 q [(10, x10), (23, x23), (194, x194), (199, x199), (204, x204), (207, x207), (211, x211), (212, x212), (213, x213), (241, x241), (242, x242), (300, x300), (323, (steps k)), (324, (min (steps k) 8)), (325, x325), (330, x330), (331, x331), (333, x333), (340, (min (steps k) 8)), (341, x341), (342, x342), (346, x346), (348, x348), (349, x349), (350, x350), (351, x351), (352, x352), (353, ((g + 1) % 8)), (354, x354), (355, x355)] F) :
    Go k d t a (n + 8) 493 m 2 q [(10, x10), (23, x23), (194, x194), (199, x199), (204, x204), (207, x207), (211, x211), (212, x212), (213, x213), (241, x241), (242, x242), (300, x300), (323, (steps k)), (324, (min (steps k) 8)), (325, x325), (330, x330), (331, x331), (333, x333), (340, (min (steps k) 8)), (341, x341), (342, x342), (346, x346), (348, x348), (349, x349), (350, x350), (351, x351), (352, x352), (353, ((g + 1) % 8)), (354, x354), (355, x355), (373, x373), (375, x375), (377, x377), (378, (128 * j)), (379, ((4294967297 - min (steps k) 8 + j) % 4294967296))] F := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.alu (pc := 493) (ns := [((4294967297 - min (steps k) 8 + j) % 4294967296), 1]) (w := ((4294967297 - min (steps k) 8 + (j + 1)) % 4294967296)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 494) (ns := [(128 * j), 128]) (w := (128 * j + 128)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 495) (ns := [((4294967297 - min (steps k) 8 + (j + 1)) % 4294967296), 1]) (w := 0) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 496) (ns := [((g + 1) % 8)]) (w := ((g + 1) % 8)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 497) (ns := [(min (steps k) 8)]) (w := (min (steps k) 8)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 498) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 499) (ns := [(steps k), (min (steps k) 8)]) (w := 1) h rfl rfl rfl rfl rfl ((a_les ..).trans (ind_one (by rw [toInt_small (by omega), toInt_small (by omega)]; omega))) ?_
  refine Go.taken (pc := 500) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(10, x10), (23, x23), (194, x194), (199, x199), (204, x204), (207, x207), (211, x211), (212, x212), (213, x213), (241, x241), (242, x242), (300, x300), (323, (steps k)), (324, (min (steps k) 8)), (325, x325), (330, x330), (331, x331), (333, x333), (340, (min (steps k) 8)), (341, x341), (342, x342), (346, x346), (348, x348), (349, x349), (350, x350), (351, x351), (352, x352), (353, ((g + 1) % 8)), (354, x354), (355, x355)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem load_on (h : Setup k d) {x10 x23 x194 x199 x204 x207 x211 x212 x213 x241 x242 x300 x325 x330 x331 x333 x342 x346 x348 x349 x350 x351 x352 x354 x355 x375 x377 : Nat} {y j g : Nat} (hy : y + 64 < 2 ^ 32) (hj : j + 1 = min (steps k) 8) (h8 : 8 < steps k)
    (cont : Go k d t a n 504 m 2 q [(10, x10), (23, x23), (194, x194), (199, x199), (204, x204), (207, x207), (211, x211), (212, x212), (213, x213), (241, x241), (242, x242), (300, x300), (323, (steps k)), (324, (min (steps k) 8)), (325, x325), (330, x330), (331, x331), (333, x333), (340, (min (steps k) 8)), (341, (steps k - min (steps k) 8)), (342, x342), (346, x346), (348, x348), (349, x349), (350, x350), (351, x351), (352, x352), (354, x354), (355, x355), (373, y), (375, x375), (376, (j + 1)), (416, (steps k)), (417, (y + 64)), (418, ((g + 1) % 8))] F) :
    Go k d t a (n + 11) 493 m 2 q [(10, x10), (23, x23), (194, x194), (199, x199), (204, x204), (207, x207), (211, x211), (212, x212), (213, x213), (241, x241), (242, x242), (300, x300), (323, (steps k)), (324, (min (steps k) 8)), (325, x325), (330, x330), (331, x331), (333, x333), (340, (min (steps k) 8)), (341, (steps k - min (steps k) 8)), (342, x342), (346, x346), (348, x348), (349, x349), (350, x350), (351, x351), (352, x352), (353, ((g + 1) % 8)), (354, x354), (355, x355), (373, y), (375, x375), (377, x377), (378, (128 * j)), (379, ((4294967297 - min (steps k) 8 + j) % 4294967296))] F := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.alu (pc := 493) (ns := [((4294967297 - min (steps k) 8 + j) % 4294967296), 1]) (w := ((4294967297 - min (steps k) 8 + (j + 1)) % 4294967296)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 494) (ns := [(128 * j), 128]) (w := (128 * j + 128)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 495) (ns := [((4294967297 - min (steps k) 8 + (j + 1)) % 4294967296), 1]) (w := 0) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 496) (ns := [((g + 1) % 8)]) (w := ((g + 1) % 8)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 497) (ns := [(min (steps k) 8)]) (w := (j + 1)) h rfl rfl rfl rfl rfl ((a_mov ..).trans hj.symm) ?_
  refine Go.past (pc := 498) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 499) (ns := [(steps k), (min (steps k) 8)]) (w := 0) h rfl rfl rfl rfl rfl ((a_les ..).trans (ind_zero (by rw [toInt_small (by omega), toInt_small (by omega)]; omega))) ?_
  refine Go.past (pc := 500) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 501) (ns := [(steps k - min (steps k) 8), (j + 1)]) (w := (steps k)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 502) (ns := [y, 64]) (w := (y + 64)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 503) (ns := [((g + 1) % 8)]) (w := ((g + 1) % 8)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(10, x10), (23, x23), (194, x194), (199, x199), (204, x204), (207, x207), (211, x211), (212, x212), (213, x213), (241, x241), (242, x242), (300, x300), (323, (steps k)), (324, (min (steps k) 8)), (325, x325), (330, x330), (331, x331), (333, x333), (340, (min (steps k) 8)), (341, (steps k - min (steps k) 8)), (342, x342), (346, x346), (348, x348), (349, x349), (350, x350), (351, x351), (352, x352), (354, x354), (355, x355), (373, y), (375, x375), (376, (j + 1)), (416, (steps k)), (417, (y + 64)), (418, ((g + 1) % 8))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem load_next2 (h : Setup k d) {x10 x23 x194 x199 x204 x207 x211 x212 x213 x241 x242 x300 x323 x324 x325 x330 x331 x333 x340 x341 x342 x346 x348 x349 x350 x351 x352 x354 x355 x373 x375 x417 : Nat} {j g : Nat} (hj : j + 1 < steps k)
    (cont : Go k d t a n 504 m 2 q [(10, x10), (23, x23), (194, x194), (199, x199), (204, x204), (207, x207), (211, x211), (212, x212), (213, x213), (241, x241), (242, x242), (300, x300), (323, x323), (324, x324), (325, x325), (330, x330), (331, x331), (333, x333), (340, x340), (341, x341), (342, x342), (346, x346), (348, x348), (349, x349), (350, x350), (351, x351), (352, x352), (354, x354), (355, x355), (373, x373), (375, x375), (376, (j + 1)), (416, (steps k)), (417, x417), (418, ((g + 1) % 8))] F) :
    Go k d t a (n + 4) 548 m 2 q [(10, x10), (23, x23), (194, x194), (199, x199), (204, x204), (207, x207), (211, x211), (212, x212), (213, x213), (241, x241), (242, x242), (300, x300), (323, x323), (324, x324), (325, x325), (330, x330), (331, x331), (333, x333), (340, x340), (341, x341), (342, x342), (346, x346), (348, x348), (349, x349), (350, x350), (351, x351), (352, x352), (353, ((g + 1) % 8)), (354, x354), (355, x355), (373, x373), (375, x375), (376, j), (416, (steps k)), (417, x417)] F := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.alu (pc := 548) (ns := [j, 1]) (w := (j + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 549) (ns := [(j + 1), (steps k)]) (w := 1) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.alu (pc := 550) (ns := [((g + 1) % 8)]) (w := ((g + 1) % 8)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 551) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(10, x10), (23, x23), (194, x194), (199, x199), (204, x204), (207, x207), (211, x211), (212, x212), (213, x213), (241, x241), (242, x242), (300, x300), (323, x323), (324, x324), (325, x325), (330, x330), (331, x331), (333, x333), (340, x340), (341, x341), (342, x342), (346, x346), (348, x348), (349, x349), (350, x350), (351, x351), (352, x352), (354, x354), (355, x355), (373, x373), (375, x375), (376, (j + 1)), (416, (steps k)), (417, x417), (418, ((g + 1) % 8))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem load_out2 (h : Setup k d) {x10 x23 x194 x199 x204 x207 x211 x212 x213 x241 x242 x300 x323 x324 x325 x330 x331 x333 x340 x341 x342 x346 x348 x349 x350 x351 x352 x354 x355 x373 x375 x417 : Nat} {j g : Nat} (hj : j + 1 = steps k)
    (cont : Go k d t a n 552 m 2 q [(10, x10), (23, x23), (194, x194), (199, x199), (204, x204), (207, x207), (211, x211), (212, x212), (213, x213), (241, x241), (242, x242), (300, x300), (323, x323), (324, x324), (325, x325), (330, x330), (331, x331), (333, x333), (340, x340), (341, x341), (342, x342), (346, x346), (348, x348), (349, x349), (350, x350), (351, x351), (352, x352), (353, ((g + 1) % 8)), (354, x354), (355, x355)] F) :
    Go k d t a (n + 4) 548 m 2 q [(10, x10), (23, x23), (194, x194), (199, x199), (204, x204), (207, x207), (211, x211), (212, x212), (213, x213), (241, x241), (242, x242), (300, x300), (323, x323), (324, x324), (325, x325), (330, x330), (331, x331), (333, x333), (340, x340), (341, x341), (342, x342), (346, x346), (348, x348), (349, x349), (350, x350), (351, x351), (352, x352), (353, ((g + 1) % 8)), (354, x354), (355, x355), (373, x373), (375, x375), (376, j), (416, (steps k)), (417, x417)] F := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.alu (pc := 548) (ns := [j, 1]) (w := (j + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 549) (ns := [(j + 1), (steps k)]) (w := 0) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 550) (ns := [((g + 1) % 8)]) (w := ((g + 1) % 8)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 551) h rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(10, x10), (23, x23), (194, x194), (199, x199), (204, x204), (207, x207), (211, x211), (212, x212), (213, x213), (241, x241), (242, x242), (300, x300), (323, x323), (324, x324), (325, x325), (330, x330), (331, x331), (333, x333), (340, x340), (341, x341), (342, x342), (346, x346), (348, x348), (349, x349), (350, x350), (351, x351), (352, x352), (353, ((g + 1) % 8)), (354, x354), (355, x355)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem load_read1 (h : Setup k d) {x23 x194 x199 x204 x207 x211 x241 x323 x324 x325 x330 x331 x333 x340 x341 x342 x346 x348 x349 x351 x353 x354 x355 : Nat} {S : Nat} {v : Nat} (hr : rk k t.1 < 4) (ht : turned k) (hy : more (a v) = true)
    (cont : Go k d t a n 419 (m + 1) 2 q [(10, 262144), (23, x23), (193, (down2 k t.1 a (v + 1))), (194, x194), (199, x199), (204, x204), (207, x207), (211, x211), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (240, (across2 k t.1 a (v + 1))), (241, (bits (a v) 48 16)), (242, 0), (300, (field k 1968 4)), (323, x323), (324, x324), (325, x325), (330, x330), (331, x331), (333, x333), (340, x340), (341, x341), (342, x342), (346, x346), (348, x348), (349, x349), (350, ((v + 1) % 2)), (351, x351), (352, ((v + 1) / 2 % 2)), (353, x353), (354, x354), (355, x355)] F) :
    Go k d t a (n + 52) 552 m 2 q [(10, 262144), (23, x23), (194, x194), (199, x199), (204, x204), (207, x207), (211, x211), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (241, x241), (242, 0), (300, (field k 1968 4)), (323, x323), (324, x324), (325, x325), (330, x330), (331, x331), (333, x333), (340, x340), (341, x341), (342, x342), (346, x346), (348, x348), (349, x349), (350, (v % 2)), (351, x351), (352, (v / 2 % 2)), (353, x353), (354, x354), (355, x355)] (⟨(v + 1), (S + 1), 552, m, .wbar, false⟩ :: ⟨(v + 1), (S + 1), 558, (m + 1), .wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta, false⟩ :: ⟨(v + 1), (S + 1), 561, (m + 1), .answer (v % 2) v, false⟩ :: ⟨(v + 1), (S + 1), 570, (m + 1), .fence (.proxy (.sp .shared)), false⟩ :: ⟨(v + 1), (S + 1), 571, (m + 1), .fence (.restricted (.sharedCta true)), false⟩ :: ⟨(v + 1), (S + 1), 575, (m + 1), .arrive 0 (backAt (v % 2)) 0 .relaxed .cluster, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ho : field k 1968 4 = 1 := by rw [h.host.order]; simp [ht]
  have hh := h.half
  have hx1 : bits (a v) 0 32 < 4294967296 := bits_lt; have hx2 : bits (a v) 32 16 < 65536 := bits_lt
  refine Go.wbar (pc := 552) h rfl rfl rfl (by omega) rfl ?_
  refine Go.alu (pc := 553) (ns := [(v % 2), 3]) (w := (8 * (v % 2))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 554) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 555) (ns := [(adr (rk k t.1) 0), (8 * (v % 2))]) (w := (adr (rk k t.1) (8 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 556) (ns := [(adr (rk k t.1) (8 * (v % 2))), 208]) (w := (adr (rk k t.1) (8 * (v % 2) + 208))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 557) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 558) (r := (rk k t.1)) (o := (8 * (v % 2) + 208)) (u := (v / 2 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 559) (ns := [(adr (rk k t.1) (8 * (v % 2))), (8 * (v % 2))]) (w := (adr (rk k t.1) (16 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 560) (ns := [(adr (rk k t.1) (16 * (v % 2))), 352]) (w := (adr (rk k t.1) (16 * (v % 2) + 352))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.answer (pc := 561) (s := (v % 2)) (c := v) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) (by unfold respAt; omega)) (by omega) ?_
  refine Go.yes (pc := 562) h rfl rfl rfl ?_
  refine Go.alu (pc := 563) (ns := [1, 0, (ind (more (a v) = true))]) (w := 1) h rfl rfl rfl rfl rfl (selInd (ite_eq_left hy).symm) ?_
  refine Go.overNot (pc := 564) h rfl rfl rfl (ind_ne.2 hy) ?_
  refine Go.overNot (pc := 565) h rfl rfl rfl (ind_ne.2 hy) ?_
  refine Go.overNot (pc := 566) h rfl rfl rfl (ind_ne.2 hy) ?_
  refine Go.field (pc := 567) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
  refine Go.field (pc := 568) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
  refine Go.field (pc := 569) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
  refine Go.fence (pc := 570) h rfl rfl rfl (by omega) nofun ?_
  refine Go.fence (pc := 571) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 572) (ns := [(adr (rk k t.1) (8 * (v % 2))), 224]) (w := (adr (rk k t.1) (8 * (v % 2) + 224))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 573) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 574) (r := (rk k t.1)) (o := (8 * (v % 2) + 224)) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 575) (r := 0) (o := (8 * (v % 2) + 224)) (tx := 0) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v468 =>  ?_
  refine Go.sel (b' := [(10, 262144), (23, x23), (194, x194), (199, x199), (204, x204), (207, x207), (211, x211), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (241, (bits (a v) 48 16)), (242, 0), (300, (field k 1968 4)), (323, x323), (324, x324), (325, x325), (330, x330), (331, x331), (333, x333), (340, x340), (341, x341), (342, x342), (346, x346), (348, x348), (349, x349), (350, (v % 2)), (351, x351), (352, (v / 2 % 2)), (353, x353), (354, x354), (355, x355), (462, 1), (463, (bits (a v) 0 32)), (464, (bits (a v) 32 16))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 576) (ns := [0, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 577) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 630) (ns := [(field k 1968 4), 1]) (w := 0) h rfl rfl rfl rfl rfl (by rw [ho]; rfl) ?_
  refine Go.past (pc := 631) h rfl rfl rfl rfl ?_
  refine Go.known (pc := 632) (o := 1952) (z := 0) h rfl rfl rfl rfl (by decide) (by decide) hh.2.2.2.2.2 ?_
  refine Go.known4 (pc := 633) (o := 1936) (z0 := 2147483648) (z1 := 0) (z2 := 2) (z3 := 2147483648) h rfl rfl rfl rfl (by decide) (by decide) hh.2.1 hh.2.2.1 hh.2.2.2.1 hh.2.2.2.2.1 ?_
  refine Go.known (pc := 634) (o := 1932) (z := 2) h rfl rfl rfl rfl (by decide) (by decide) hh.1 ?_
  refine Go.alu (pc := 635) (ns := [2, 1]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 636) (ns := [(bits (a v) 0 32), 2147483648]) (w := (bits (a v) 0 32 / 2)) h rfl rfl rfl rfl rfl (half (by omega)) ?_
  refine Go.alu (pc := 637) (ns := [(bits (a v) 0 32 / 2), 0]) (w := (bits (a v) 0 32 / 2)) h rfl rfl rfl rfl rfl ((a_shr_div (P := 1) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 638) (ns := [(bits (a v) 0 32), (bits (a v) 0 32 / 2), 0]) (w := (bits (a v) 0 32 / 2)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 639) (ns := [2, 1]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 640) (ns := [(bits (a v) 32 16), 2147483648]) (w := (bits (a v) 32 16 / 2)) h rfl rfl rfl rfl rfl (half (by omega)) ?_
  refine Go.alu (pc := 641) (ns := [(bits (a v) 32 16 / 2), 0]) (w := (bits (a v) 32 16 / 2)) h rfl rfl rfl rfl rfl ((a_shr_div (P := 1) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 642) (ns := [(bits (a v) 32 16), (bits (a v) 32 16 / 2), 0]) (w := (bits (a v) 32 16 / 2)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 643) (ns := [(bits (a v) 32 16 / 2), (bits (a v) 0 32 / 2)]) (w := (ofInt 32 ((bits (a v) 32 16 / 2 : Nat) - (bits (a v) 0 32 / 2 : Nat) : Int))) h rfl rfl rfl rfl rfl (a_sub ..) ?_
  refine Go.alu (pc := 644) (ns := [(ofInt 32 ((bits (a v) 32 16 / 2 : Nat) - (bits (a v) 0 32 / 2 : Nat) : Int)), 2, (bits (a v) 0 32)]) (w := ((2 * (bits (a v) 32 16 / 2) + bits (a v) 0 32 % 2))) h rfl rfl rfl rfl rfl (turnd rfl (by omega)) ?_
  refine Go.alu (pc := 645) (ns := [(bits (a v) 0 32 / 2), (bits (a v) 32 16 / 2)]) (w := (ofInt 32 ((bits (a v) 0 32 / 2 : Nat) - (bits (a v) 32 16 / 2 : Nat) : Int))) h rfl rfl rfl rfl rfl (a_sub ..) ?_
  refine Go.alu (pc := 646) (ns := [(ofInt 32 ((bits (a v) 0 32 / 2 : Nat) - (bits (a v) 32 16 / 2 : Nat) : Int)), 2, (bits (a v) 32 16)]) (w := ((2 * (bits (a v) 0 32 / 2) + bits (a v) 32 16 % 2))) h rfl rfl rfl rfl rfl (turnd rfl (by omega)) ?_
  refine Go.alu (pc := 647) (ns := [1, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 648) (ns := [((2 * (bits (a v) 32 16 / 2) + bits (a v) 0 32 % 2)), (cx k t.1 % 2)]) (w := (down2 k t.1 a (v + 1))) h rfl rfl rfl rfl rfl (by simp only [a_add, down2, corner, ht, ite_true]) ?_
  refine Go.alu (pc := 649) (ns := [((2 * (bits (a v) 0 32 / 2) + bits (a v) 32 16 % 2)), (cy k t.1 % 2)]) (w := (across2 k t.1 a (v + 1))) h rfl rfl rfl rfl rfl (by simp only [a_add, across2, corner, ht, ite_true]) ?_
  refine Go.alu (pc := 650) (ns := [(v % 2), 1]) (w := ((v % 2) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 651) (ns := [((v % 2) + 1), 2]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.sel (b' := [(10, 262144), (23, x23), (193, (down2 k t.1 a (v + 1))), (194, x194), (199, x199), (204, x204), (207, x207), (211, x211), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (240, (across2 k t.1 a (v + 1))), (241, (bits (a v) 48 16)), (242, 0), (300, (field k 1968 4)), (323, x323), (324, x324), (325, x325), (330, x330), (331, x331), (333, x333), (340, x340), (341, x341), (342, x342), (346, x346), (348, x348), (349, x349), (351, x351), (352, (v / 2 % 2)), (353, x353), (354, x354), (355, x355), (463, ((2 * (bits (a v) 32 16 / 2) + bits (a v) 0 32 % 2))), (464, ((2 * (bits (a v) 0 32 / 2) + bits (a v) 32 16 % 2))), (541, 1), (542, ((v % 2) + 1)), (543, (ind (v % 2 = 1)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 652) (ns := [0, ((v % 2) + 1), (ind (v % 2 = 1))]) (w := ((v + 1) % 2)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 653) (ns := [1, 0, (ind (v % 2 = 1))]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 654) (ns := [(v / 2 % 2), (ind (v % 2 = 1))]) (w := ((v + 1) / 2 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.taken (pc := 655) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(10, 262144), (23, x23), (193, (down2 k t.1 a (v + 1))), (194, x194), (199, x199), (204, x204), (207, x207), (211, x211), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (240, (across2 k t.1 a (v + 1))), (241, (bits (a v) 48 16)), (242, 0), (300, (field k 1968 4)), (323, x323), (324, x324), (325, x325), (330, x330), (331, x331), (333, x333), (340, x340), (341, x341), (342, x342), (346, x346), (348, x348), (349, x349), (350, ((v + 1) % 2)), (351, x351), (352, ((v + 1) / 2 % 2)), (353, x353), (354, x354), (355, x355)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem load_last1 (h : Setup k d) {x23 x194 x199 x204 x207 x211 x241 x323 x324 x325 x330 x331 x333 x340 x341 x342 x346 x348 x349 x351 x353 x354 x355 : Nat} {S : Nat} {v : Nat} (hr : rk k t.1 < 4) (ht : turned k) (hy : ¬more (a v) = true)
    (cont : Go k d t a n 656 (m + 1) 2 q [(349, x349), (353, x353)] F) :
    Go k d t a (n + 52) 552 m 2 q [(10, 262144), (23, x23), (194, x194), (199, x199), (204, x204), (207, x207), (211, x211), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (241, x241), (242, 0), (300, (field k 1968 4)), (323, x323), (324, x324), (325, x325), (330, x330), (331, x331), (333, x333), (340, x340), (341, x341), (342, x342), (346, x346), (348, x348), (349, x349), (350, (v % 2)), (351, x351), (352, (v / 2 % 2)), (353, x353), (354, x354), (355, x355)] (⟨(v + 1), (S + 1), 552, m, .wbar, false⟩ :: ⟨(v + 1), (S + 1), 558, (m + 1), .wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta, false⟩ :: ⟨(v + 1), (S + 1), 561, (m + 1), .answer (v % 2) v, false⟩ :: ⟨(v + 1), (S + 1), 570, (m + 1), .fence (.proxy (.sp .shared)), false⟩ :: ⟨(v + 1), (S + 1), 571, (m + 1), .fence (.restricted (.sharedCta true)), false⟩ :: ⟨(v + 1), (S + 1), 575, (m + 1), .arrive 0 (backAt (v % 2)) 0 .relaxed .cluster, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ho : field k 1968 4 = 1 := by rw [h.host.order]; simp [ht]
  have hh := h.half
  refine Go.wbar (pc := 552) h rfl rfl rfl (by omega) rfl ?_
  refine Go.alu (pc := 553) (ns := [(v % 2), 3]) (w := (8 * (v % 2))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 554) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 555) (ns := [(adr (rk k t.1) 0), (8 * (v % 2))]) (w := (adr (rk k t.1) (8 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 556) (ns := [(adr (rk k t.1) (8 * (v % 2))), 208]) (w := (adr (rk k t.1) (8 * (v % 2) + 208))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 557) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 558) (r := (rk k t.1)) (o := (8 * (v % 2) + 208)) (u := (v / 2 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 559) (ns := [(adr (rk k t.1) (8 * (v % 2))), (8 * (v % 2))]) (w := (adr (rk k t.1) (16 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 560) (ns := [(adr (rk k t.1) (16 * (v % 2))), 352]) (w := (adr (rk k t.1) (16 * (v % 2) + 352))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.answer (pc := 561) (s := (v % 2)) (c := v) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) (by unfold respAt; omega)) (by omega) ?_
  refine Go.yes (pc := 562) h rfl rfl rfl ?_
  refine Go.alu (pc := 563) (ns := [1, 0, (ind (more (a v) = true))]) (w := 0) h rfl rfl rfl rfl rfl (selInd (ite_eq_right hy).symm) ?_
  refine Go.movNot (pc := 564) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.movNot (pc := 565) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.movNot (pc := 566) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.past (pc := 567) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.past (pc := 568) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.past (pc := 569) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.fence (pc := 570) h rfl rfl rfl (by omega) nofun ?_
  refine Go.fence (pc := 571) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 572) (ns := [(adr (rk k t.1) (8 * (v % 2))), 224]) (w := (adr (rk k t.1) (8 * (v % 2) + 224))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 573) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 574) (r := (rk k t.1)) (o := (8 * (v % 2) + 224)) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 575) (r := 0) (o := (8 * (v % 2) + 224)) (tx := 0) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v468 =>  ?_
  refine Go.sel (b' := [(10, 262144), (23, x23), (194, x194), (199, x199), (204, x204), (207, x207), (211, x211), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (241, 0), (242, 0), (300, (field k 1968 4)), (323, x323), (324, x324), (325, x325), (330, x330), (331, x331), (333, x333), (340, x340), (341, x341), (342, x342), (346, x346), (348, x348), (349, x349), (350, (v % 2)), (351, x351), (352, (v / 2 % 2)), (353, x353), (354, x354), (355, x355), (462, 0), (463, 0), (464, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 576) (ns := [0, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 577) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 630) (ns := [(field k 1968 4), 1]) (w := 0) h rfl rfl rfl rfl rfl (by rw [ho]; rfl) ?_
  refine Go.past (pc := 631) h rfl rfl rfl rfl ?_
  refine Go.known (pc := 632) (o := 1952) (z := 0) h rfl rfl rfl rfl (by decide) (by decide) hh.2.2.2.2.2 ?_
  refine Go.known4 (pc := 633) (o := 1936) (z0 := 2147483648) (z1 := 0) (z2 := 2) (z3 := 2147483648) h rfl rfl rfl rfl (by decide) (by decide) hh.2.1 hh.2.2.1 hh.2.2.2.1 hh.2.2.2.2.1 ?_
  refine Go.known (pc := 634) (o := 1932) (z := 2) h rfl rfl rfl rfl (by decide) (by decide) hh.1 ?_
  refine Go.alu (pc := 635) (ns := [2, 1]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 636) (ns := [0, 2147483648]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 637) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 638) (ns := [0, 0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 639) (ns := [2, 1]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 640) (ns := [0, 2147483648]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 641) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 642) (ns := [0, 0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 643) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 644) (ns := [0, 2, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 645) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 646) (ns := [0, 2, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 647) (ns := [0, 1]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 648) (ns := [0, (cx k t.1 % 2)]) (w := (cx k t.1 % 2)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 649) (ns := [0, (cy k t.1 % 2)]) (w := (cy k t.1 % 2)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 650) (ns := [(v % 2), 1]) (w := ((v % 2) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 651) (ns := [((v % 2) + 1), 2]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.sel (b' := [(10, 262144), (23, x23), (193, (cx k t.1 % 2)), (194, x194), (199, x199), (204, x204), (207, x207), (211, x211), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (240, (cy k t.1 % 2)), (241, 0), (242, 0), (300, (field k 1968 4)), (323, x323), (324, x324), (325, x325), (330, x330), (331, x331), (333, x333), (340, x340), (341, x341), (342, x342), (346, x346), (348, x348), (349, x349), (351, x351), (352, (v / 2 % 2)), (353, x353), (354, x354), (355, x355), (463, 0), (464, 0), (541, 0), (542, ((v % 2) + 1)), (543, (ind (v % 2 = 1)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 652) (ns := [0, ((v % 2) + 1), (ind (v % 2 = 1))]) (w := ((v + 1) % 2)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 653) (ns := [1, 0, (ind (v % 2 = 1))]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 654) (ns := [(v / 2 % 2), (ind (v % 2 = 1))]) (w := ((v + 1) / 2 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.past (pc := 655) h rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(349, x349), (353, x353)]) ⟨rfl, rfl, trivial⟩ ?_
  exact cont

theorem load_read0 (h : Setup k d) {x23 x194 x199 x204 x207 x211 x241 x323 x324 x325 x330 x331 x333 x340 x341 x342 x346 x348 x349 x351 x353 x354 x355 : Nat} {S : Nat} {v : Nat} (hr : rk k t.1 < 4) (ht : ¬turned k) (hy : more (a v) = true)
    (cont : Go k d t a n 419 (m + 1) 2 q [(10, 262144), (23, x23), (193, (down2 k t.1 a (v + 1))), (194, x194), (199, x199), (204, x204), (207, x207), (211, x211), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (240, (across2 k t.1 a (v + 1))), (241, (bits (a v) 48 16)), (242, 0), (300, (field k 1968 4)), (323, x323), (324, x324), (325, x325), (330, x330), (331, x331), (333, x333), (340, x340), (341, x341), (342, x342), (346, x346), (348, x348), (349, x349), (350, ((v + 1) % 2)), (351, x351), (352, ((v + 1) / 2 % 2)), (353, x353), (354, x354), (355, x355)] F) :
    Go k d t a (n + 37) 552 m 2 q [(10, 262144), (23, x23), (194, x194), (199, x199), (204, x204), (207, x207), (211, x211), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (241, x241), (242, 0), (300, (field k 1968 4)), (323, x323), (324, x324), (325, x325), (330, x330), (331, x331), (333, x333), (340, x340), (341, x341), (342, x342), (346, x346), (348, x348), (349, x349), (350, (v % 2)), (351, x351), (352, (v / 2 % 2)), (353, x353), (354, x354), (355, x355)] (⟨(v + 1), (S + 1), 552, m, .wbar, false⟩ :: ⟨(v + 1), (S + 1), 558, (m + 1), .wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta, false⟩ :: ⟨(v + 1), (S + 1), 561, (m + 1), .answer (v % 2) v, false⟩ :: ⟨(v + 1), (S + 1), 570, (m + 1), .fence (.proxy (.sp .shared)), false⟩ :: ⟨(v + 1), (S + 1), 571, (m + 1), .fence (.restricted (.sharedCta true)), false⟩ :: ⟨(v + 1), (S + 1), 575, (m + 1), .arrive 0 (backAt (v % 2)) 0 .relaxed .cluster, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ho : field k 1968 4 = 0 := by rw [h.host.order]; simp [ht]
  have hh := h.half
  have hx1 : bits (a v) 0 32 < 4294967296 := bits_lt; have hx2 : bits (a v) 32 16 < 65536 := bits_lt
  refine Go.wbar (pc := 552) h rfl rfl rfl (by omega) rfl ?_
  refine Go.alu (pc := 553) (ns := [(v % 2), 3]) (w := (8 * (v % 2))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 554) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 555) (ns := [(adr (rk k t.1) 0), (8 * (v % 2))]) (w := (adr (rk k t.1) (8 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 556) (ns := [(adr (rk k t.1) (8 * (v % 2))), 208]) (w := (adr (rk k t.1) (8 * (v % 2) + 208))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 557) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 558) (r := (rk k t.1)) (o := (8 * (v % 2) + 208)) (u := (v / 2 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 559) (ns := [(adr (rk k t.1) (8 * (v % 2))), (8 * (v % 2))]) (w := (adr (rk k t.1) (16 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 560) (ns := [(adr (rk k t.1) (16 * (v % 2))), 352]) (w := (adr (rk k t.1) (16 * (v % 2) + 352))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.answer (pc := 561) (s := (v % 2)) (c := v) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) (by unfold respAt; omega)) (by omega) ?_
  refine Go.yes (pc := 562) h rfl rfl rfl ?_
  refine Go.alu (pc := 563) (ns := [1, 0, (ind (more (a v) = true))]) (w := 1) h rfl rfl rfl rfl rfl (selInd (ite_eq_left hy).symm) ?_
  refine Go.overNot (pc := 564) h rfl rfl rfl (ind_ne.2 hy) ?_
  refine Go.overNot (pc := 565) h rfl rfl rfl (ind_ne.2 hy) ?_
  refine Go.overNot (pc := 566) h rfl rfl rfl (ind_ne.2 hy) ?_
  refine Go.field (pc := 567) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
  refine Go.field (pc := 568) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
  refine Go.field (pc := 569) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
  refine Go.fence (pc := 570) h rfl rfl rfl (by omega) nofun ?_
  refine Go.fence (pc := 571) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 572) (ns := [(adr (rk k t.1) (8 * (v % 2))), 224]) (w := (adr (rk k t.1) (8 * (v % 2) + 224))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 573) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 574) (r := (rk k t.1)) (o := (8 * (v % 2) + 224)) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 575) (r := 0) (o := (8 * (v % 2) + 224)) (tx := 0) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v468 =>  ?_
  refine Go.sel (b' := [(10, 262144), (23, x23), (194, x194), (199, x199), (204, x204), (207, x207), (211, x211), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (241, (bits (a v) 48 16)), (242, 0), (300, (field k 1968 4)), (323, x323), (324, x324), (325, x325), (330, x330), (331, x331), (333, x333), (340, x340), (341, x341), (342, x342), (346, x346), (348, x348), (349, x349), (350, (v % 2)), (351, x351), (352, (v / 2 % 2)), (353, x353), (354, x354), (355, x355), (462, 1), (463, (bits (a v) 0 32)), (464, (bits (a v) 32 16))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 576) (ns := [0, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 577) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 630) (ns := [(field k 1968 4), 1]) (w := 1) h rfl rfl rfl rfl rfl (by rw [ho]; rfl) ?_
  refine Go.taken (pc := 631) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 647) (ns := [1, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 648) (ns := [(bits (a v) 0 32), (cx k t.1 % 2)]) (w := (down2 k t.1 a (v + 1))) h rfl rfl rfl rfl rfl (by simp only [a_add, down2, corner, ht, ite_false]) ?_
  refine Go.alu (pc := 649) (ns := [(bits (a v) 32 16), (cy k t.1 % 2)]) (w := (across2 k t.1 a (v + 1))) h rfl rfl rfl rfl rfl (by simp only [a_add, across2, corner, ht, ite_false]) ?_
  refine Go.alu (pc := 650) (ns := [(v % 2), 1]) (w := ((v % 2) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 651) (ns := [((v % 2) + 1), 2]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 652) (ns := [0, ((v % 2) + 1), (ind (v % 2 = 1))]) (w := ((v + 1) % 2)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 653) (ns := [1, 0, (ind (v % 2 = 1))]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 654) (ns := [(v / 2 % 2), (ind (v % 2 = 1))]) (w := ((v + 1) / 2 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.taken (pc := 655) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(10, 262144), (23, x23), (193, (down2 k t.1 a (v + 1))), (194, x194), (199, x199), (204, x204), (207, x207), (211, x211), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (240, (across2 k t.1 a (v + 1))), (241, (bits (a v) 48 16)), (242, 0), (300, (field k 1968 4)), (323, x323), (324, x324), (325, x325), (330, x330), (331, x331), (333, x333), (340, x340), (341, x341), (342, x342), (346, x346), (348, x348), (349, x349), (350, ((v + 1) % 2)), (351, x351), (352, ((v + 1) / 2 % 2)), (353, x353), (354, x354), (355, x355)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem load_last0 (h : Setup k d) {x23 x194 x199 x204 x207 x211 x241 x323 x324 x325 x330 x331 x333 x340 x341 x342 x346 x348 x349 x351 x353 x354 x355 : Nat} {S : Nat} {v : Nat} (hr : rk k t.1 < 4) (ht : ¬turned k) (hy : ¬more (a v) = true)
    (cont : Go k d t a n 656 (m + 1) 2 q [(349, x349), (353, x353)] F) :
    Go k d t a (n + 37) 552 m 2 q [(10, 262144), (23, x23), (194, x194), (199, x199), (204, x204), (207, x207), (211, x211), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (241, x241), (242, 0), (300, (field k 1968 4)), (323, x323), (324, x324), (325, x325), (330, x330), (331, x331), (333, x333), (340, x340), (341, x341), (342, x342), (346, x346), (348, x348), (349, x349), (350, (v % 2)), (351, x351), (352, (v / 2 % 2)), (353, x353), (354, x354), (355, x355)] (⟨(v + 1), (S + 1), 552, m, .wbar, false⟩ :: ⟨(v + 1), (S + 1), 558, (m + 1), .wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta, false⟩ :: ⟨(v + 1), (S + 1), 561, (m + 1), .answer (v % 2) v, false⟩ :: ⟨(v + 1), (S + 1), 570, (m + 1), .fence (.proxy (.sp .shared)), false⟩ :: ⟨(v + 1), (S + 1), 571, (m + 1), .fence (.restricted (.sharedCta true)), false⟩ :: ⟨(v + 1), (S + 1), 575, (m + 1), .arrive 0 (backAt (v % 2)) 0 .relaxed .cluster, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ho : field k 1968 4 = 0 := by rw [h.host.order]; simp [ht]
  have hh := h.half
  refine Go.wbar (pc := 552) h rfl rfl rfl (by omega) rfl ?_
  refine Go.alu (pc := 553) (ns := [(v % 2), 3]) (w := (8 * (v % 2))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 554) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 555) (ns := [(adr (rk k t.1) 0), (8 * (v % 2))]) (w := (adr (rk k t.1) (8 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 556) (ns := [(adr (rk k t.1) (8 * (v % 2))), 208]) (w := (adr (rk k t.1) (8 * (v % 2) + 208))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 557) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 558) (r := (rk k t.1)) (o := (8 * (v % 2) + 208)) (u := (v / 2 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 559) (ns := [(adr (rk k t.1) (8 * (v % 2))), (8 * (v % 2))]) (w := (adr (rk k t.1) (16 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 560) (ns := [(adr (rk k t.1) (16 * (v % 2))), 352]) (w := (adr (rk k t.1) (16 * (v % 2) + 352))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.answer (pc := 561) (s := (v % 2)) (c := v) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) (by unfold respAt; omega)) (by omega) ?_
  refine Go.yes (pc := 562) h rfl rfl rfl ?_
  refine Go.alu (pc := 563) (ns := [1, 0, (ind (more (a v) = true))]) (w := 0) h rfl rfl rfl rfl rfl (selInd (ite_eq_right hy).symm) ?_
  refine Go.movNot (pc := 564) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.movNot (pc := 565) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.movNot (pc := 566) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.past (pc := 567) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.past (pc := 568) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.past (pc := 569) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.fence (pc := 570) h rfl rfl rfl (by omega) nofun ?_
  refine Go.fence (pc := 571) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 572) (ns := [(adr (rk k t.1) (8 * (v % 2))), 224]) (w := (adr (rk k t.1) (8 * (v % 2) + 224))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 573) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 574) (r := (rk k t.1)) (o := (8 * (v % 2) + 224)) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 575) (r := 0) (o := (8 * (v % 2) + 224)) (tx := 0) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v468 =>  ?_
  refine Go.sel (b' := [(10, 262144), (23, x23), (194, x194), (199, x199), (204, x204), (207, x207), (211, x211), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (241, 0), (242, 0), (300, (field k 1968 4)), (323, x323), (324, x324), (325, x325), (330, x330), (331, x331), (333, x333), (340, x340), (341, x341), (342, x342), (346, x346), (348, x348), (349, x349), (350, (v % 2)), (351, x351), (352, (v / 2 % 2)), (353, x353), (354, x354), (355, x355), (462, 0), (463, 0), (464, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 576) (ns := [0, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 577) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 630) (ns := [(field k 1968 4), 1]) (w := 1) h rfl rfl rfl rfl rfl (by rw [ho]; rfl) ?_
  refine Go.taken (pc := 631) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 647) (ns := [0, 1]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 648) (ns := [0, (cx k t.1 % 2)]) (w := (cx k t.1 % 2)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 649) (ns := [0, (cy k t.1 % 2)]) (w := (cy k t.1 % 2)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 650) (ns := [(v % 2), 1]) (w := ((v % 2) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 651) (ns := [((v % 2) + 1), 2]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 652) (ns := [0, ((v % 2) + 1), (ind (v % 2 = 1))]) (w := ((v + 1) % 2)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 653) (ns := [1, 0, (ind (v % 2 = 1))]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 654) (ns := [(v / 2 % 2), (ind (v % 2 = 1))]) (w := ((v + 1) / 2 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.past (pc := 655) h rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(349, x349), (353, x353)]) ⟨rfl, rfl, trivial⟩ ?_
  exact cont

theorem load_in01 (h : Setup k d) {x8 x9 : Nat} (hr : rk k t.1 = 0)
    (cont : Go k d t a n 419 m 2 q [(10, 262144), (23, 0), (193, (down2 k t.1 (fun _ => 0) 0)), (194, 0), (199, 16777216), (204, 16777216), (207, 2), (211, 2), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (240, (across2 k t.1 (fun _ => 0) 0)), (241, 0), (242, 0), (300, (field k 1968 4)), (323, (steps k)), (324, (min (steps k) 8)), (325, ((K k) + 254)), (330, 4398046773376), (331, 4398046773632), (333, (adr (mate (rk k t.1)) 0)), (340, (min (steps k) 8)), (341, (steps k - min (steps k) 8)), (342, ((4294967297 - min (steps k) 8) % 4294967296)), (346, 128), (348, 64), (349, 1), (350, 0), (351, 0), (352, 0), (353, 0), (354, 0), (355, 1)] F) :
    Go k d t a (n + 38) 381 m 2 q [(8, x8), (9, x9), (10, 262144), (13, (K k)), (23, 0), (54, 1), (193, (down2 k t.1 (fun _ => 0) 0)), (194, 0), (199, 16777216), (203, 0), (204, 16777216), (207, 2), (211, 2), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (240, (across2 k t.1 (fun _ => 0) 0)), (241, 0), (242, 0), (300, (field k 1968 4)), (318, 0)] F := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hm8 : mate (rk k t.1) = 1 := by rw [hr]; rfl
  have hz := h.sizes
  refine Go.past (pc := 381) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 382) (ns := [(K k), 127]) (w := ((K k) + 127)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 383) (ns := [((K k) + 127), 31]) (w := 0) h rfl rfl rfl rfl rfl (a_sar (P := 2 ^ 31) (by omega) (by decide) (by omega)) ?_
  refine Go.alu (pc := 384) (ns := [0, 25]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 385) (ns := [((K k) + 127), 0]) (w := ((K k) + 127)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 386) (ns := [((K k) + 127), 7]) (w := (steps k)) h rfl rfl rfl rfl rfl (a_sar (P := 128) (by omega) (by decide) (by unfold steps; omega)) ?_
  refine Go.alu (pc := 387) (ns := [(steps k), 8]) (w := (min (steps k) 8)) h rfl rfl rfl rfl rfl ((a_min (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 388) (ns := [(K k), 254]) (w := ((K k) + 254)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 389) (ns := [262144, 0]) (w := 262144) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 390) (ns := [262144, 16777216]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 391) (ns := [262144, 4398046511104]) (w := 4398046773248) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 392) (ns := [4398046773248, 18446744073709551615, 1]) (w := 4398046773248) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 393) (ns := [4398046773248, 128]) (w := 4398046773376) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 394) (ns := [4398046773248, 384]) (w := 4398046773632) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 395) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 396) (ns := [(adr (rk k t.1) 0), 16777216]) (w := (adr (mate (rk k t.1)) 0)) h rfl rfl rfl rfl rfl (sTo (r' := mate (rk k t.1)) (o := 0) (by omega) (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 397) (ns := [x8]) (w := x8) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 398) (ns := [x9]) (w := x9) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 399) (ns := [(K k), 4294967295]) (w := (K k - 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 400) (ns := [(K k - 1), 4294967041]) (w := 1) h rfl rfl rfl rfl rfl ((a_ltu ..).trans (ind_one (by omega))) ?_
  refine Go.alu (pc := 401) (ns := [4294967295, 0, 1]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 402) (ns := [(min (steps k) 8), 4294967295]) (w := (min (steps k) 8 - 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 403) (ns := [(min (steps k) 8 - 1), 1]) (w := (min (steps k) 8)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 404) (ns := [(steps k), (min (steps k) 8)]) (w := (steps k - min (steps k) 8)) h rfl rfl rfl rfl rfl ((a_sub_nat (by omega) (by omega)).trans (by omega)) ?_
  refine Go.sel (b' := [(10, 262144), (23, 0), (54, 1), (193, (down2 k t.1 (fun _ => 0) 0)), (194, 0), (199, 16777216), (203, 0), (204, 16777216), (207, 2), (211, 2), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (240, (across2 k t.1 (fun _ => 0) 0)), (241, 0), (242, 0), (300, (field k 1968 4)), (323, (steps k)), (324, (min (steps k) 8)), (325, ((K k) + 254)), (330, 4398046773376), (331, 4398046773632), (333, (adr (mate (rk k t.1)) 0)), (339, (min (steps k) 8 - 1)), (340, (min (steps k) 8)), (341, (steps k - min (steps k) 8))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 405) (ns := [(min (steps k) 8 - 1)]) (w := ((4294967297 - min (steps k) 8) % 4294967296)) h rfl rfl rfl rfl rfl (a_neg (by omega) (by omega)) ?_
  refine Go.alu (pc := 406) (ns := [0, 7]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 407) (ns := [0, 7]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 408) (ns := [0, 128]) (w := 128) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 409) (ns := [0, 128]) (w := 128) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 410) (ns := [0, 6]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 411) (ns := [0, 64]) (w := 64) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 412) (ns := [1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 413) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 414) (ns := [1]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 415) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 416) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 417) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 418) (ns := [1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(10, 262144), (23, 0), (193, (down2 k t.1 (fun _ => 0) 0)), (194, 0), (199, 16777216), (204, 16777216), (207, 2), (211, 2), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (240, (across2 k t.1 (fun _ => 0) 0)), (241, 0), (242, 0), (300, (field k 1968 4)), (323, (steps k)), (324, (min (steps k) 8)), (325, ((K k) + 254)), (330, 4398046773376), (331, 4398046773632), (333, (adr (mate (rk k t.1)) 0)), (340, (min (steps k) 8)), (341, (steps k - min (steps k) 8)), (342, ((4294967297 - min (steps k) 8) % 4294967296)), (346, 128), (348, 64), (349, 1), (350, 0), (351, 0), (352, 0), (353, 0), (354, 0), (355, 1)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem load_in00 (h : Setup k d) {x8 x9 : Nat} (hr : rk k t.1 = 0)
    (cont : Go k d t a n 419 m 2 q [(10, 262144), (23, 0), (193, (down2 k t.1 (fun _ => 0) 0)), (194, 0), (199, 16777216), (204, 16777216), (207, 2), (211, 2), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (240, (across2 k t.1 (fun _ => 0) 0)), (241, 0), (242, 0), (300, (field k 1968 4)), (323, (steps k)), (324, (min (steps k) 8)), (325, ((K k) + 254)), (330, 4398046773376), (331, 4398046773632), (333, (adr (mate (rk k t.1)) 0)), (340, (min (steps k) 8)), (341, (steps k - min (steps k) 8)), (342, ((4294967297 - min (steps k) 8) % 4294967296)), (346, 128), (348, 64), (349, 1), (350, 0), (351, 1), (352, 0), (353, 0), (354, 0), (355, 1)] F) :
    Go k d t a (n + 38) 381 m 2 q [(8, x8), (9, x9), (10, 262144), (13, (K k)), (23, 0), (54, 0), (193, (down2 k t.1 (fun _ => 0) 0)), (194, 0), (199, 16777216), (203, 0), (204, 16777216), (207, 2), (211, 2), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (240, (across2 k t.1 (fun _ => 0) 0)), (241, 0), (242, 0), (300, (field k 1968 4)), (318, 0)] F := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hm8 : mate (rk k t.1) = 1 := by rw [hr]; rfl
  have hz := h.sizes
  refine Go.past (pc := 381) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 382) (ns := [(K k), 127]) (w := ((K k) + 127)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 383) (ns := [((K k) + 127), 31]) (w := 0) h rfl rfl rfl rfl rfl (a_sar (P := 2 ^ 31) (by omega) (by decide) (by omega)) ?_
  refine Go.alu (pc := 384) (ns := [0, 25]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 385) (ns := [((K k) + 127), 0]) (w := ((K k) + 127)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 386) (ns := [((K k) + 127), 7]) (w := (steps k)) h rfl rfl rfl rfl rfl (a_sar (P := 128) (by omega) (by decide) (by unfold steps; omega)) ?_
  refine Go.alu (pc := 387) (ns := [(steps k), 8]) (w := (min (steps k) 8)) h rfl rfl rfl rfl rfl ((a_min (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 388) (ns := [(K k), 254]) (w := ((K k) + 254)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 389) (ns := [262144, 0]) (w := 262144) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 390) (ns := [262144, 16777216]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 391) (ns := [262144, 4398046511104]) (w := 4398046773248) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 392) (ns := [4398046773248, 18446744073709551615, 1]) (w := 4398046773248) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 393) (ns := [4398046773248, 128]) (w := 4398046773376) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 394) (ns := [4398046773248, 384]) (w := 4398046773632) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 395) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 396) (ns := [(adr (rk k t.1) 0), 16777216]) (w := (adr (mate (rk k t.1)) 0)) h rfl rfl rfl rfl rfl (sTo (r' := mate (rk k t.1)) (o := 0) (by omega) (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 397) (ns := [x8]) (w := x8) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 398) (ns := [x9]) (w := x9) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 399) (ns := [(K k), 4294967295]) (w := (K k - 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 400) (ns := [(K k - 1), 4294967041]) (w := 1) h rfl rfl rfl rfl rfl ((a_ltu ..).trans (ind_one (by omega))) ?_
  refine Go.alu (pc := 401) (ns := [4294967295, 0, 1]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 402) (ns := [(min (steps k) 8), 4294967295]) (w := (min (steps k) 8 - 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 403) (ns := [(min (steps k) 8 - 1), 1]) (w := (min (steps k) 8)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 404) (ns := [(steps k), (min (steps k) 8)]) (w := (steps k - min (steps k) 8)) h rfl rfl rfl rfl rfl ((a_sub_nat (by omega) (by omega)).trans (by omega)) ?_
  refine Go.sel (b' := [(10, 262144), (23, 0), (54, 0), (193, (down2 k t.1 (fun _ => 0) 0)), (194, 0), (199, 16777216), (203, 0), (204, 16777216), (207, 2), (211, 2), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (240, (across2 k t.1 (fun _ => 0) 0)), (241, 0), (242, 0), (300, (field k 1968 4)), (323, (steps k)), (324, (min (steps k) 8)), (325, ((K k) + 254)), (330, 4398046773376), (331, 4398046773632), (333, (adr (mate (rk k t.1)) 0)), (339, (min (steps k) 8 - 1)), (340, (min (steps k) 8)), (341, (steps k - min (steps k) 8))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 405) (ns := [(min (steps k) 8 - 1)]) (w := ((4294967297 - min (steps k) 8) % 4294967296)) h rfl rfl rfl rfl rfl (a_neg (by omega) (by omega)) ?_
  refine Go.alu (pc := 406) (ns := [0, 7]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 407) (ns := [0, 7]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 408) (ns := [0, 128]) (w := 128) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 409) (ns := [0, 128]) (w := 128) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 410) (ns := [0, 6]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 411) (ns := [0, 64]) (w := 64) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 412) (ns := [1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 413) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 414) (ns := [0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 415) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 416) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 417) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 418) (ns := [1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(10, 262144), (23, 0), (193, (down2 k t.1 (fun _ => 0) 0)), (194, 0), (199, 16777216), (204, 16777216), (207, 2), (211, 2), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (240, (across2 k t.1 (fun _ => 0) 0)), (241, 0), (242, 0), (300, (field k 1968 4)), (323, (steps k)), (324, (min (steps k) 8)), (325, ((K k) + 254)), (330, 4398046773376), (331, 4398046773632), (333, (adr (mate (rk k t.1)) 0)), (340, (min (steps k) 8)), (341, (steps k - min (steps k) 8)), (342, ((4294967297 - min (steps k) 8) % 4294967296)), (346, 128), (348, 64), (349, 1), (350, 0), (351, 1), (352, 0), (353, 0), (354, 0), (355, 1)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem load_head0 (h : Setup k d) {x10 x194 x199 x204 x207 x211 x212 x213 x241 x242 x300 x323 x324 x330 x331 x333 x340 x341 x349 x350 x351 x352 : Nat} {v : Nat} (hr : rk k t.1 = 0)
    (cont : Go k d t a n 448 m 2 q [(10, x10), (23, 0), (194, x194), (199, x199), (204, x204), (207, x207), (211, x211), (212, x212), (213, x213), (241, x241), (242, x242), (300, x300), (323, x323), (324, x324), (325, ((K k) + 254)), (330, x330), (331, x331), (333, x333), (340, x340), (341, x341), (342, ((4294967297 - min (steps k) 8) % 4294967296)), (346, 128), (348, 64), (349, x349), (350, x350), (351, x351), (352, x352), (354, ((v + 1) % 2)), (355, (1 - (v + 1) / 2 % 2)), (373, ((firstRow k t.1 a v) + 128)), (375, ((firstCol k t.1 a v) + 64)), (377, ((firstRow k t.1 a v) + 192)), (378, 0), (379, ((4294967297 - min (steps k) 8) % 4294967296)), (380, (g % 8))] F) :
    Go k d t a (n + 29) 419 m 2 q [(10, x10), (23, 0), (193, (down2 k t.1 a v)), (194, x194), (199, x199), (204, x204), (207, x207), (211, x211), (212, x212), (213, x213), (240, (across2 k t.1 a v)), (241, x241), (242, x242), (300, x300), (323, x323), (324, x324), (325, ((K k) + 254)), (330, x330), (331, x331), (333, x333), (340, x340), (341, x341), (342, ((4294967297 - min (steps k) 8) % 4294967296)), (346, 128), (348, 64), (349, x349), (350, x350), (351, x351), (352, x352), (353, (g % 8)), (354, (v % 2)), (355, (1 - v / 2 % 2))] (⟨(v + 1), 0, 426, m, .wait (askedAt (v % 2)) (odd (v / 2)) .acquire .cta, false⟩ :: ⟨(v + 1), 0, 428, m, .arrive 0 (goAt (v % 2)) 0 .release .cta, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  have hfr : firstRow k t.1 a v % 256 = 0 ∧ firstRow k t.1 a v < 4294967296 := first_row
  have hfc : firstCol k t.1 a v % 128 = 0 ∧ firstCol k t.1 a v < 4294967296 := first_col
  have hdv : (down2 k t.1 a v) < 4294967296 := Nat.mod_lt _ (by decide)
  refine Go.alu (pc := 419) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 420) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 421) (ns := [(v % 2), 3]) (w := (8 * (v % 2))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 422) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 423) (ns := [(adr (rk k t.1) 0), (8 * (v % 2))]) (w := (adr (rk k t.1) (8 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 424) (ns := [(adr (rk k t.1) (8 * (v % 2))), 320]) (w := (adr (rk k t.1) (8 * (v % 2) + 320))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 425) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 426) (r := (rk k t.1)) (o := (8 * (v % 2) + 320)) (u := (1 - v / 2 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 427) (ns := [(adr (rk k t.1) (8 * (v % 2))), 304]) (w := (adr (rk k t.1) (8 * (v % 2) + 304))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.arrive (pc := 428) (r := (rk k t.1)) (o := (8 * (v % 2) + 304)) (tx := 0) h rfl rfl rfl (by omega) (.inl ⟨rfl, rfl⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) hr.symm (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v364 =>  ?_
  refine Go.alu (pc := 429) (ns := [(v % 2), 1]) (w := ((v % 2) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 430) (ns := [((v % 2) + 1), 2]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 431) (ns := [0, ((v % 2) + 1), (ind (v % 2 = 1))]) (w := ((v + 1) % 2)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 432) (ns := [1, 0, (ind (v % 2 = 1))]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 433) (ns := [(1 - v / 2 % 2), (ind (v % 2 = 1))]) (w := (1 - (v + 1) / 2 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 434) (ns := [((K k) + 254), 255]) (w := 0) h rfl rfl rfl rfl rfl ((a_ltu ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 435) (ns := [(down2 k t.1 a v), 31]) (w := ((down2 k t.1 a v) / 2 ^ 31)) h rfl rfl rfl rfl rfl ((a_shr_div (P := 2147483648) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 436) (ns := [(down2 k t.1 a v), ((down2 k t.1 a v) / 2 ^ 31)]) (w := (((down2 k t.1 a v) + (down2 k t.1 a v) / 2 ^ 31) % 2 ^ 32)) h rfl rfl rfl rfl rfl (a_add ..) ?_
  refine Go.alu (pc := 437) (ns := [(((down2 k t.1 a v) + (down2 k t.1 a v) / 2 ^ 31) % 2 ^ 32), 7]) (w := ((((down2 k t.1 a v) + (down2 k t.1 a v) / 2 ^ 31) % 2 ^ 32 * 128 % 2 ^ 32))) h rfl rfl rfl rfl rfl (a_shl (P := 128) (by decide)) ?_
  refine Go.alu (pc := 438) (ns := [((((down2 k t.1 a v) + (down2 k t.1 a v) / 2 ^ 31) % 2 ^ 32 * 128 % 2 ^ 32)), 4294967040]) (w := (firstRow k t.1 a v)) h rfl rfl rfl rfl rfl ((highs (by omega)).trans rfl) ?_
  refine Go.alu (pc := 439) (ns := [128, (firstRow k t.1 a v)]) (w := ((firstRow k t.1 a v) + 128)) h rfl rfl rfl rfl rfl (above (j := 8) (by omega) (by decide) rfl (by omega)) ?_
  refine Go.alu (pc := 440) (ns := [(across2 k t.1 a v), 7]) (w := (firstCol k t.1 a v)) h rfl rfl rfl rfl rfl ((a_shl (P := 128) (by decide)).trans rfl) ?_
  refine Go.alu (pc := 441) (ns := [(firstCol k t.1 a v), 64]) (w := ((firstCol k t.1 a v) + 64)) h rfl rfl rfl rfl rfl (below (j := 7) (by omega) (by decide) rfl (by omega)) ?_
  refine Go.alu (pc := 442) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(10, x10), (23, 0), (194, x194), (199, x199), (204, x204), (207, x207), (211, x211), (212, x212), (213, x213), (241, x241), (242, x242), (300, x300), (323, x323), (324, x324), (325, ((K k) + 254)), (330, x330), (331, x331), (333, x333), (340, x340), (341, x341), (342, ((4294967297 - min (steps k) 8) % 4294967296)), (346, 128), (348, 64), (349, x349), (350, x350), (351, x351), (352, x352), (353, (g % 8)), (354, ((v + 1) % 2)), (355, (1 - (v + 1) / 2 % 2)), (368, 0), (373, ((firstRow k t.1 a v) + 128)), (375, ((firstCol k t.1 a v) + 64)), (376, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.past (pc := 443) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 444) (ns := [((firstRow k t.1 a v) + 128), 64]) (w := ((firstRow k t.1 a v) + 192)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 445) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 446) (ns := [((4294967297 - min (steps k) 8) % 4294967296)]) (w := ((4294967297 - min (steps k) 8) % 4294967296)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 447) (ns := [(g % 8)]) (w := (g % 8)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(10, x10), (23, 0), (194, x194), (199, x199), (204, x204), (207, x207), (211, x211), (212, x212), (213, x213), (241, x241), (242, x242), (300, x300), (323, x323), (324, x324), (325, ((K k) + 254)), (330, x330), (331, x331), (333, x333), (340, x340), (341, x341), (342, ((4294967297 - min (steps k) 8) % 4294967296)), (346, 128), (348, 64), (349, x349), (350, x350), (351, x351), (352, x352), (354, ((v + 1) % 2)), (355, (1 - (v + 1) / 2 % 2)), (373, ((firstRow k t.1 a v) + 128)), (375, ((firstCol k t.1 a v) + 64)), (377, ((firstRow k t.1 a v) + 192)), (378, 0), (379, ((4294967297 - min (steps k) 8) % 4294967296)), (380, (g % 8))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem load_in10 (h : Setup k d) {x8 x9 : Nat} (hr : rk k t.1 = 1)
    (cont : Go k d t a n 419 m 2 q [(10, 262144), (23, 1), (193, (down2 k t.1 (fun _ => 0) 0)), (194, 1), (199, 4278190080), (204, 4278190080), (207, 4), (211, 5), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (240, (across2 k t.1 (fun _ => 0) 0)), (241, 0), (242, 0), (300, (field k 1968 4)), (323, (steps k)), (324, (min (steps k) 8)), (325, ((K k) + 254)), (330, 4398046773376), (331, 4398046773632), (333, (adr (mate (rk k t.1)) 0)), (340, (min (steps k) 8)), (341, (steps k - min (steps k) 8)), (342, ((4294967297 - min (steps k) 8) % 4294967296)), (346, 0), (348, 0), (349, 1), (350, 0), (351, 1), (352, 0), (353, 0), (354, 0), (355, 1)] F) :
    Go k d t a (n + 38) 381 m 2 q [(8, x8), (9, x9), (10, 262144), (13, (K k)), (23, 1), (54, 0), (193, (down2 k t.1 (fun _ => 0) 0)), (194, 1), (199, 4278190080), (203, 0), (204, 4278190080), (207, 4), (211, 5), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (240, (across2 k t.1 (fun _ => 0) 0)), (241, 0), (242, 0), (300, (field k 1968 4)), (318, 0)] F := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hm8 : mate (rk k t.1) = 0 := by rw [hr]; rfl
  have hz := h.sizes
  refine Go.past (pc := 381) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 382) (ns := [(K k), 127]) (w := ((K k) + 127)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 383) (ns := [((K k) + 127), 31]) (w := 0) h rfl rfl rfl rfl rfl (a_sar (P := 2 ^ 31) (by omega) (by decide) (by omega)) ?_
  refine Go.alu (pc := 384) (ns := [0, 25]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 385) (ns := [((K k) + 127), 0]) (w := ((K k) + 127)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 386) (ns := [((K k) + 127), 7]) (w := (steps k)) h rfl rfl rfl rfl rfl (a_sar (P := 128) (by omega) (by decide) (by unfold steps; omega)) ?_
  refine Go.alu (pc := 387) (ns := [(steps k), 8]) (w := (min (steps k) 8)) h rfl rfl rfl rfl rfl ((a_min (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 388) (ns := [(K k), 254]) (w := ((K k) + 254)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 389) (ns := [262144, 0]) (w := 262144) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 390) (ns := [262144, 16777216]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 391) (ns := [262144, 4398046511104]) (w := 4398046773248) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 392) (ns := [4398046773248, 18446744073709551615, 1]) (w := 4398046773248) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 393) (ns := [4398046773248, 128]) (w := 4398046773376) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 394) (ns := [4398046773248, 384]) (w := 4398046773632) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 395) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 396) (ns := [(adr (rk k t.1) 0), 4278190080]) (w := (adr (mate (rk k t.1)) 0)) h rfl rfl rfl rfl rfl (sTo (r' := mate (rk k t.1)) (o := 0) (by omega) (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 397) (ns := [x8]) (w := x8) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 398) (ns := [x9]) (w := x9) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 399) (ns := [(K k), 4294967295]) (w := (K k - 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 400) (ns := [(K k - 1), 4294967041]) (w := 1) h rfl rfl rfl rfl rfl ((a_ltu ..).trans (ind_one (by omega))) ?_
  refine Go.alu (pc := 401) (ns := [4294967295, 0, 1]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 402) (ns := [(min (steps k) 8), 4294967295]) (w := (min (steps k) 8 - 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 403) (ns := [(min (steps k) 8 - 1), 1]) (w := (min (steps k) 8)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 404) (ns := [(steps k), (min (steps k) 8)]) (w := (steps k - min (steps k) 8)) h rfl rfl rfl rfl rfl ((a_sub_nat (by omega) (by omega)).trans (by omega)) ?_
  refine Go.sel (b' := [(10, 262144), (23, 1), (54, 0), (193, (down2 k t.1 (fun _ => 0) 0)), (194, 1), (199, 4278190080), (203, 0), (204, 4278190080), (207, 4), (211, 5), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (240, (across2 k t.1 (fun _ => 0) 0)), (241, 0), (242, 0), (300, (field k 1968 4)), (323, (steps k)), (324, (min (steps k) 8)), (325, ((K k) + 254)), (330, 4398046773376), (331, 4398046773632), (333, (adr (mate (rk k t.1)) 0)), (339, (min (steps k) 8 - 1)), (340, (min (steps k) 8)), (341, (steps k - min (steps k) 8))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 405) (ns := [(min (steps k) 8 - 1)]) (w := ((4294967297 - min (steps k) 8) % 4294967296)) h rfl rfl rfl rfl rfl (a_neg (by omega) (by omega)) ?_
  refine Go.alu (pc := 406) (ns := [0, 7]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 407) (ns := [1, 7]) (w := 128) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 408) (ns := [128, 128]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 409) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 410) (ns := [1, 6]) (w := 64) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 411) (ns := [64, 64]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 412) (ns := [1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 413) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 414) (ns := [0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 415) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 416) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 417) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 418) (ns := [1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(10, 262144), (23, 1), (193, (down2 k t.1 (fun _ => 0) 0)), (194, 1), (199, 4278190080), (204, 4278190080), (207, 4), (211, 5), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (240, (across2 k t.1 (fun _ => 0) 0)), (241, 0), (242, 0), (300, (field k 1968 4)), (323, (steps k)), (324, (min (steps k) 8)), (325, ((K k) + 254)), (330, 4398046773376), (331, 4398046773632), (333, (adr (mate (rk k t.1)) 0)), (340, (min (steps k) 8)), (341, (steps k - min (steps k) 8)), (342, ((4294967297 - min (steps k) 8) % 4294967296)), (346, 0), (348, 0), (349, 1), (350, 0), (351, 1), (352, 0), (353, 0), (354, 0), (355, 1)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem load_head1 (h : Setup k d) {x10 x194 x199 x204 x207 x211 x212 x213 x241 x242 x300 x323 x324 x330 x331 x333 x340 x341 x349 x350 x351 x352 x354 x355 : Nat} {v : Nat} (hr : rk k t.1 = 1)
    (cont : Go k d t a n 448 m 2 q [(10, x10), (23, 1), (194, x194), (199, x199), (204, x204), (207, x207), (211, x211), (212, x212), (213, x213), (241, x241), (242, x242), (300, x300), (323, x323), (324, x324), (325, ((K k) + 254)), (330, x330), (331, x331), (333, x333), (340, x340), (341, x341), (342, ((4294967297 - min (steps k) 8) % 4294967296)), (346, 0), (348, 0), (349, x349), (350, x350), (351, x351), (352, x352), (354, x354), (355, x355), (373, (firstRow k t.1 a v)), (375, (firstCol k t.1 a v)), (377, ((firstRow k t.1 a v) + 64)), (378, 0), (379, ((4294967297 - min (steps k) 8) % 4294967296)), (380, (g % 8))] F) :
    Go k d t a (n + 16) 419 m 2 q [(10, x10), (23, 1), (193, (down2 k t.1 a v)), (194, x194), (199, x199), (204, x204), (207, x207), (211, x211), (212, x212), (213, x213), (240, (across2 k t.1 a v)), (241, x241), (242, x242), (300, x300), (323, x323), (324, x324), (325, ((K k) + 254)), (330, x330), (331, x331), (333, x333), (340, x340), (341, x341), (342, ((4294967297 - min (steps k) 8) % 4294967296)), (346, 0), (348, 0), (349, x349), (350, x350), (351, x351), (352, x352), (353, (g % 8)), (354, x354), (355, x355)] F := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  have hfr : firstRow k t.1 a v % 256 = 0 ∧ firstRow k t.1 a v < 4294967296 := first_row
  have hfc : firstCol k t.1 a v % 128 = 0 ∧ firstCol k t.1 a v < 4294967296 := first_col
  have hdv : (down2 k t.1 a v) < 4294967296 := Nat.mod_lt _ (by decide)
  refine Go.alu (pc := 419) (ns := [1, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 420) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 434) (ns := [((K k) + 254), 255]) (w := 0) h rfl rfl rfl rfl rfl ((a_ltu ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 435) (ns := [(down2 k t.1 a v), 31]) (w := ((down2 k t.1 a v) / 2 ^ 31)) h rfl rfl rfl rfl rfl ((a_shr_div (P := 2147483648) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 436) (ns := [(down2 k t.1 a v), ((down2 k t.1 a v) / 2 ^ 31)]) (w := (((down2 k t.1 a v) + (down2 k t.1 a v) / 2 ^ 31) % 2 ^ 32)) h rfl rfl rfl rfl rfl (a_add ..) ?_
  refine Go.alu (pc := 437) (ns := [(((down2 k t.1 a v) + (down2 k t.1 a v) / 2 ^ 31) % 2 ^ 32), 7]) (w := ((((down2 k t.1 a v) + (down2 k t.1 a v) / 2 ^ 31) % 2 ^ 32 * 128 % 2 ^ 32))) h rfl rfl rfl rfl rfl (a_shl (P := 128) (by decide)) ?_
  refine Go.alu (pc := 438) (ns := [((((down2 k t.1 a v) + (down2 k t.1 a v) / 2 ^ 31) % 2 ^ 32 * 128 % 2 ^ 32)), 4294967040]) (w := (firstRow k t.1 a v)) h rfl rfl rfl rfl rfl ((highs (by omega)).trans rfl) ?_
  refine Go.alu (pc := 439) (ns := [0, (firstRow k t.1 a v)]) (w := (firstRow k t.1 a v)) h rfl rfl rfl rfl rfl (above (j := 8) (by omega) (by decide) (Nat.add_zero _) (by omega)) ?_
  refine Go.alu (pc := 440) (ns := [(across2 k t.1 a v), 7]) (w := (firstCol k t.1 a v)) h rfl rfl rfl rfl rfl ((a_shl (P := 128) (by decide)).trans rfl) ?_
  refine Go.alu (pc := 441) (ns := [(firstCol k t.1 a v), 0]) (w := (firstCol k t.1 a v)) h rfl rfl rfl rfl rfl (below (j := 7) (by omega) (by decide) rfl (by omega)) ?_
  refine Go.alu (pc := 442) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 443) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 444) (ns := [(firstRow k t.1 a v), 64]) (w := ((firstRow k t.1 a v) + 64)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 445) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 446) (ns := [((4294967297 - min (steps k) 8) % 4294967296)]) (w := ((4294967297 - min (steps k) 8) % 4294967296)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 447) (ns := [(g % 8)]) (w := (g % 8)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(10, x10), (23, 1), (194, x194), (199, x199), (204, x204), (207, x207), (211, x211), (212, x212), (213, x213), (241, x241), (242, x242), (300, x300), (323, x323), (324, x324), (325, ((K k) + 254)), (330, x330), (331, x331), (333, x333), (340, x340), (341, x341), (342, ((4294967297 - min (steps k) 8) % 4294967296)), (346, 0), (348, 0), (349, x349), (350, x350), (351, x351), (352, x352), (354, x354), (355, x355), (373, (firstRow k t.1 a v)), (375, (firstCol k t.1 a v)), (377, ((firstRow k t.1 a v) + 64)), (378, 0), (379, ((4294967297 - min (steps k) 8) % 4294967296)), (380, (g % 8))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem load_in21 (h : Setup k d) {x8 x9 : Nat} (hr : rk k t.1 = 2)
    (cont : Go k d t a n 419 m 2 q [(10, 262144), (23, 2), (193, (down2 k t.1 (fun _ => 0) 0)), (194, 0), (199, 16777216), (204, 16777216), (207, 8), (211, 8), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (240, (across2 k t.1 (fun _ => 0) 0)), (241, 0), (242, 0), (300, (field k 1968 4)), (323, (steps k)), (324, (min (steps k) 8)), (325, ((K k) + 254)), (330, 4398046773376), (331, 4398046773632), (333, (adr (mate (rk k t.1)) 0)), (340, (min (steps k) 8)), (341, (steps k - min (steps k) 8)), (342, ((4294967297 - min (steps k) 8) % 4294967296)), (346, 128), (348, 64), (349, 1), (350, 0), (351, 0), (352, 0), (353, 0), (354, 0), (355, 1)] F) :
    Go k d t a (n + 38) 381 m 2 q [(8, x8), (9, x9), (10, 262144), (13, (K k)), (23, 2), (54, 1), (193, (down2 k t.1 (fun _ => 0) 0)), (194, 0), (199, 16777216), (203, 0), (204, 16777216), (207, 8), (211, 8), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (240, (across2 k t.1 (fun _ => 0) 0)), (241, 0), (242, 0), (300, (field k 1968 4)), (318, 0)] F := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hm8 : mate (rk k t.1) = 3 := by rw [hr]; rfl
  have hz := h.sizes
  refine Go.past (pc := 381) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 382) (ns := [(K k), 127]) (w := ((K k) + 127)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 383) (ns := [((K k) + 127), 31]) (w := 0) h rfl rfl rfl rfl rfl (a_sar (P := 2 ^ 31) (by omega) (by decide) (by omega)) ?_
  refine Go.alu (pc := 384) (ns := [0, 25]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 385) (ns := [((K k) + 127), 0]) (w := ((K k) + 127)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 386) (ns := [((K k) + 127), 7]) (w := (steps k)) h rfl rfl rfl rfl rfl (a_sar (P := 128) (by omega) (by decide) (by unfold steps; omega)) ?_
  refine Go.alu (pc := 387) (ns := [(steps k), 8]) (w := (min (steps k) 8)) h rfl rfl rfl rfl rfl ((a_min (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 388) (ns := [(K k), 254]) (w := ((K k) + 254)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 389) (ns := [262144, 0]) (w := 262144) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 390) (ns := [262144, 16777216]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 391) (ns := [262144, 4398046511104]) (w := 4398046773248) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 392) (ns := [4398046773248, 18446744073709551615, 1]) (w := 4398046773248) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 393) (ns := [4398046773248, 128]) (w := 4398046773376) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 394) (ns := [4398046773248, 384]) (w := 4398046773632) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 395) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 396) (ns := [(adr (rk k t.1) 0), 16777216]) (w := (adr (mate (rk k t.1)) 0)) h rfl rfl rfl rfl rfl (sTo (r' := mate (rk k t.1)) (o := 0) (by omega) (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 397) (ns := [x8]) (w := x8) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 398) (ns := [x9]) (w := x9) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 399) (ns := [(K k), 4294967295]) (w := (K k - 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 400) (ns := [(K k - 1), 4294967041]) (w := 1) h rfl rfl rfl rfl rfl ((a_ltu ..).trans (ind_one (by omega))) ?_
  refine Go.alu (pc := 401) (ns := [4294967295, 0, 1]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 402) (ns := [(min (steps k) 8), 4294967295]) (w := (min (steps k) 8 - 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 403) (ns := [(min (steps k) 8 - 1), 1]) (w := (min (steps k) 8)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 404) (ns := [(steps k), (min (steps k) 8)]) (w := (steps k - min (steps k) 8)) h rfl rfl rfl rfl rfl ((a_sub_nat (by omega) (by omega)).trans (by omega)) ?_
  refine Go.sel (b' := [(10, 262144), (23, 2), (54, 1), (193, (down2 k t.1 (fun _ => 0) 0)), (194, 0), (199, 16777216), (203, 0), (204, 16777216), (207, 8), (211, 8), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (240, (across2 k t.1 (fun _ => 0) 0)), (241, 0), (242, 0), (300, (field k 1968 4)), (323, (steps k)), (324, (min (steps k) 8)), (325, ((K k) + 254)), (330, 4398046773376), (331, 4398046773632), (333, (adr (mate (rk k t.1)) 0)), (339, (min (steps k) 8 - 1)), (340, (min (steps k) 8)), (341, (steps k - min (steps k) 8))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 405) (ns := [(min (steps k) 8 - 1)]) (w := ((4294967297 - min (steps k) 8) % 4294967296)) h rfl rfl rfl rfl rfl (a_neg (by omega) (by omega)) ?_
  refine Go.alu (pc := 406) (ns := [0, 7]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 407) (ns := [0, 7]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 408) (ns := [0, 128]) (w := 128) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 409) (ns := [0, 128]) (w := 128) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 410) (ns := [0, 6]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 411) (ns := [0, 64]) (w := 64) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 412) (ns := [1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 413) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 414) (ns := [1]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 415) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 416) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 417) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 418) (ns := [1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(10, 262144), (23, 2), (193, (down2 k t.1 (fun _ => 0) 0)), (194, 0), (199, 16777216), (204, 16777216), (207, 8), (211, 8), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (240, (across2 k t.1 (fun _ => 0) 0)), (241, 0), (242, 0), (300, (field k 1968 4)), (323, (steps k)), (324, (min (steps k) 8)), (325, ((K k) + 254)), (330, 4398046773376), (331, 4398046773632), (333, (adr (mate (rk k t.1)) 0)), (340, (min (steps k) 8)), (341, (steps k - min (steps k) 8)), (342, ((4294967297 - min (steps k) 8) % 4294967296)), (346, 128), (348, 64), (349, 1), (350, 0), (351, 0), (352, 0), (353, 0), (354, 0), (355, 1)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem load_in20 (h : Setup k d) {x8 x9 : Nat} (hr : rk k t.1 = 2)
    (cont : Go k d t a n 419 m 2 q [(10, 262144), (23, 2), (193, (down2 k t.1 (fun _ => 0) 0)), (194, 0), (199, 16777216), (204, 16777216), (207, 8), (211, 8), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (240, (across2 k t.1 (fun _ => 0) 0)), (241, 0), (242, 0), (300, (field k 1968 4)), (323, (steps k)), (324, (min (steps k) 8)), (325, ((K k) + 254)), (330, 4398046773376), (331, 4398046773632), (333, (adr (mate (rk k t.1)) 0)), (340, (min (steps k) 8)), (341, (steps k - min (steps k) 8)), (342, ((4294967297 - min (steps k) 8) % 4294967296)), (346, 128), (348, 64), (349, 1), (350, 0), (351, 1), (352, 0), (353, 0), (354, 0), (355, 1)] F) :
    Go k d t a (n + 38) 381 m 2 q [(8, x8), (9, x9), (10, 262144), (13, (K k)), (23, 2), (54, 0), (193, (down2 k t.1 (fun _ => 0) 0)), (194, 0), (199, 16777216), (203, 0), (204, 16777216), (207, 8), (211, 8), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (240, (across2 k t.1 (fun _ => 0) 0)), (241, 0), (242, 0), (300, (field k 1968 4)), (318, 0)] F := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hm8 : mate (rk k t.1) = 3 := by rw [hr]; rfl
  have hz := h.sizes
  refine Go.past (pc := 381) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 382) (ns := [(K k), 127]) (w := ((K k) + 127)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 383) (ns := [((K k) + 127), 31]) (w := 0) h rfl rfl rfl rfl rfl (a_sar (P := 2 ^ 31) (by omega) (by decide) (by omega)) ?_
  refine Go.alu (pc := 384) (ns := [0, 25]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 385) (ns := [((K k) + 127), 0]) (w := ((K k) + 127)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 386) (ns := [((K k) + 127), 7]) (w := (steps k)) h rfl rfl rfl rfl rfl (a_sar (P := 128) (by omega) (by decide) (by unfold steps; omega)) ?_
  refine Go.alu (pc := 387) (ns := [(steps k), 8]) (w := (min (steps k) 8)) h rfl rfl rfl rfl rfl ((a_min (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 388) (ns := [(K k), 254]) (w := ((K k) + 254)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 389) (ns := [262144, 0]) (w := 262144) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 390) (ns := [262144, 16777216]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 391) (ns := [262144, 4398046511104]) (w := 4398046773248) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 392) (ns := [4398046773248, 18446744073709551615, 1]) (w := 4398046773248) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 393) (ns := [4398046773248, 128]) (w := 4398046773376) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 394) (ns := [4398046773248, 384]) (w := 4398046773632) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 395) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 396) (ns := [(adr (rk k t.1) 0), 16777216]) (w := (adr (mate (rk k t.1)) 0)) h rfl rfl rfl rfl rfl (sTo (r' := mate (rk k t.1)) (o := 0) (by omega) (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 397) (ns := [x8]) (w := x8) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 398) (ns := [x9]) (w := x9) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 399) (ns := [(K k), 4294967295]) (w := (K k - 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 400) (ns := [(K k - 1), 4294967041]) (w := 1) h rfl rfl rfl rfl rfl ((a_ltu ..).trans (ind_one (by omega))) ?_
  refine Go.alu (pc := 401) (ns := [4294967295, 0, 1]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 402) (ns := [(min (steps k) 8), 4294967295]) (w := (min (steps k) 8 - 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 403) (ns := [(min (steps k) 8 - 1), 1]) (w := (min (steps k) 8)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 404) (ns := [(steps k), (min (steps k) 8)]) (w := (steps k - min (steps k) 8)) h rfl rfl rfl rfl rfl ((a_sub_nat (by omega) (by omega)).trans (by omega)) ?_
  refine Go.sel (b' := [(10, 262144), (23, 2), (54, 0), (193, (down2 k t.1 (fun _ => 0) 0)), (194, 0), (199, 16777216), (203, 0), (204, 16777216), (207, 8), (211, 8), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (240, (across2 k t.1 (fun _ => 0) 0)), (241, 0), (242, 0), (300, (field k 1968 4)), (323, (steps k)), (324, (min (steps k) 8)), (325, ((K k) + 254)), (330, 4398046773376), (331, 4398046773632), (333, (adr (mate (rk k t.1)) 0)), (339, (min (steps k) 8 - 1)), (340, (min (steps k) 8)), (341, (steps k - min (steps k) 8))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 405) (ns := [(min (steps k) 8 - 1)]) (w := ((4294967297 - min (steps k) 8) % 4294967296)) h rfl rfl rfl rfl rfl (a_neg (by omega) (by omega)) ?_
  refine Go.alu (pc := 406) (ns := [0, 7]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 407) (ns := [0, 7]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 408) (ns := [0, 128]) (w := 128) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 409) (ns := [0, 128]) (w := 128) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 410) (ns := [0, 6]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 411) (ns := [0, 64]) (w := 64) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 412) (ns := [1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 413) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 414) (ns := [0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 415) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 416) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 417) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 418) (ns := [1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(10, 262144), (23, 2), (193, (down2 k t.1 (fun _ => 0) 0)), (194, 0), (199, 16777216), (204, 16777216), (207, 8), (211, 8), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (240, (across2 k t.1 (fun _ => 0) 0)), (241, 0), (242, 0), (300, (field k 1968 4)), (323, (steps k)), (324, (min (steps k) 8)), (325, ((K k) + 254)), (330, 4398046773376), (331, 4398046773632), (333, (adr (mate (rk k t.1)) 0)), (340, (min (steps k) 8)), (341, (steps k - min (steps k) 8)), (342, ((4294967297 - min (steps k) 8) % 4294967296)), (346, 128), (348, 64), (349, 1), (350, 0), (351, 1), (352, 0), (353, 0), (354, 0), (355, 1)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem load_head2 (h : Setup k d) {x10 x194 x199 x204 x207 x211 x212 x213 x241 x242 x300 x323 x324 x330 x331 x333 x340 x341 x349 x350 x351 x352 x354 x355 : Nat} {v : Nat} (hr : rk k t.1 = 2)
    (cont : Go k d t a n 448 m 2 q [(10, x10), (23, 2), (194, x194), (199, x199), (204, x204), (207, x207), (211, x211), (212, x212), (213, x213), (241, x241), (242, x242), (300, x300), (323, x323), (324, x324), (325, ((K k) + 254)), (330, x330), (331, x331), (333, x333), (340, x340), (341, x341), (342, ((4294967297 - min (steps k) 8) % 4294967296)), (346, 128), (348, 64), (349, x349), (350, x350), (351, x351), (352, x352), (354, x354), (355, x355), (373, ((firstRow k t.1 a v) + 128)), (375, ((firstCol k t.1 a v) + 64)), (377, ((firstRow k t.1 a v) + 192)), (378, 0), (379, ((4294967297 - min (steps k) 8) % 4294967296)), (380, (g % 8))] F) :
    Go k d t a (n + 16) 419 m 2 q [(10, x10), (23, 2), (193, (down2 k t.1 a v)), (194, x194), (199, x199), (204, x204), (207, x207), (211, x211), (212, x212), (213, x213), (240, (across2 k t.1 a v)), (241, x241), (242, x242), (300, x300), (323, x323), (324, x324), (325, ((K k) + 254)), (330, x330), (331, x331), (333, x333), (340, x340), (341, x341), (342, ((4294967297 - min (steps k) 8) % 4294967296)), (346, 128), (348, 64), (349, x349), (350, x350), (351, x351), (352, x352), (353, (g % 8)), (354, x354), (355, x355)] F := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  have hfr : firstRow k t.1 a v % 256 = 0 ∧ firstRow k t.1 a v < 4294967296 := first_row
  have hfc : firstCol k t.1 a v % 128 = 0 ∧ firstCol k t.1 a v < 4294967296 := first_col
  have hdv : (down2 k t.1 a v) < 4294967296 := Nat.mod_lt _ (by decide)
  refine Go.alu (pc := 419) (ns := [2, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 420) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 434) (ns := [((K k) + 254), 255]) (w := 0) h rfl rfl rfl rfl rfl ((a_ltu ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 435) (ns := [(down2 k t.1 a v), 31]) (w := ((down2 k t.1 a v) / 2 ^ 31)) h rfl rfl rfl rfl rfl ((a_shr_div (P := 2147483648) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 436) (ns := [(down2 k t.1 a v), ((down2 k t.1 a v) / 2 ^ 31)]) (w := (((down2 k t.1 a v) + (down2 k t.1 a v) / 2 ^ 31) % 2 ^ 32)) h rfl rfl rfl rfl rfl (a_add ..) ?_
  refine Go.alu (pc := 437) (ns := [(((down2 k t.1 a v) + (down2 k t.1 a v) / 2 ^ 31) % 2 ^ 32), 7]) (w := ((((down2 k t.1 a v) + (down2 k t.1 a v) / 2 ^ 31) % 2 ^ 32 * 128 % 2 ^ 32))) h rfl rfl rfl rfl rfl (a_shl (P := 128) (by decide)) ?_
  refine Go.alu (pc := 438) (ns := [((((down2 k t.1 a v) + (down2 k t.1 a v) / 2 ^ 31) % 2 ^ 32 * 128 % 2 ^ 32)), 4294967040]) (w := (firstRow k t.1 a v)) h rfl rfl rfl rfl rfl ((highs (by omega)).trans rfl) ?_
  refine Go.alu (pc := 439) (ns := [128, (firstRow k t.1 a v)]) (w := ((firstRow k t.1 a v) + 128)) h rfl rfl rfl rfl rfl (above (j := 8) (by omega) (by decide) rfl (by omega)) ?_
  refine Go.alu (pc := 440) (ns := [(across2 k t.1 a v), 7]) (w := (firstCol k t.1 a v)) h rfl rfl rfl rfl rfl ((a_shl (P := 128) (by decide)).trans rfl) ?_
  refine Go.alu (pc := 441) (ns := [(firstCol k t.1 a v), 64]) (w := ((firstCol k t.1 a v) + 64)) h rfl rfl rfl rfl rfl (below (j := 7) (by omega) (by decide) rfl (by omega)) ?_
  refine Go.alu (pc := 442) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 443) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 444) (ns := [((firstRow k t.1 a v) + 128), 64]) (w := ((firstRow k t.1 a v) + 192)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 445) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 446) (ns := [((4294967297 - min (steps k) 8) % 4294967296)]) (w := ((4294967297 - min (steps k) 8) % 4294967296)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 447) (ns := [(g % 8)]) (w := (g % 8)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(10, x10), (23, 2), (194, x194), (199, x199), (204, x204), (207, x207), (211, x211), (212, x212), (213, x213), (241, x241), (242, x242), (300, x300), (323, x323), (324, x324), (325, ((K k) + 254)), (330, x330), (331, x331), (333, x333), (340, x340), (341, x341), (342, ((4294967297 - min (steps k) 8) % 4294967296)), (346, 128), (348, 64), (349, x349), (350, x350), (351, x351), (352, x352), (354, x354), (355, x355), (373, ((firstRow k t.1 a v) + 128)), (375, ((firstCol k t.1 a v) + 64)), (377, ((firstRow k t.1 a v) + 192)), (378, 0), (379, ((4294967297 - min (steps k) 8) % 4294967296)), (380, (g % 8))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem load_in30 (h : Setup k d) {x8 x9 : Nat} (hr : rk k t.1 = 3)
    (cont : Go k d t a n 419 m 2 q [(10, 262144), (23, 3), (193, (down2 k t.1 (fun _ => 0) 0)), (194, 1), (199, 4278190080), (204, 4278198272), (207, 16), (211, 5), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (240, (across2 k t.1 (fun _ => 0) 0)), (241, 0), (242, 0), (300, (field k 1968 4)), (323, (steps k)), (324, (min (steps k) 8)), (325, ((K k) + 254)), (330, 4398046773376), (331, 4398046773632), (333, (adr (mate (rk k t.1)) 0)), (340, (min (steps k) 8)), (341, (steps k - min (steps k) 8)), (342, ((4294967297 - min (steps k) 8) % 4294967296)), (346, 64), (348, 0), (349, 1), (350, 0), (351, 1), (352, 0), (353, 0), (354, 0), (355, 1)] F) :
    Go k d t a (n + 38) 381 m 2 q [(8, x8), (9, x9), (10, 262144), (13, (K k)), (23, 3), (54, 0), (193, (down2 k t.1 (fun _ => 0) 0)), (194, 1), (199, 4278190080), (203, 8192), (204, 4278198272), (207, 16), (211, 5), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (240, (across2 k t.1 (fun _ => 0) 0)), (241, 0), (242, 0), (300, (field k 1968 4)), (318, 0)] F := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hm8 : mate (rk k t.1) = 2 := by rw [hr]; rfl
  have hz := h.sizes
  refine Go.past (pc := 381) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 382) (ns := [(K k), 127]) (w := ((K k) + 127)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 383) (ns := [((K k) + 127), 31]) (w := 0) h rfl rfl rfl rfl rfl (a_sar (P := 2 ^ 31) (by omega) (by decide) (by omega)) ?_
  refine Go.alu (pc := 384) (ns := [0, 25]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 385) (ns := [((K k) + 127), 0]) (w := ((K k) + 127)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 386) (ns := [((K k) + 127), 7]) (w := (steps k)) h rfl rfl rfl rfl rfl (a_sar (P := 128) (by omega) (by decide) (by unfold steps; omega)) ?_
  refine Go.alu (pc := 387) (ns := [(steps k), 8]) (w := (min (steps k) 8)) h rfl rfl rfl rfl rfl ((a_min (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 388) (ns := [(K k), 254]) (w := ((K k) + 254)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 389) (ns := [262144, 0]) (w := 262144) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 390) (ns := [262144, 16777216]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 391) (ns := [262144, 4398046511104]) (w := 4398046773248) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 392) (ns := [4398046773248, 18446744073709551615, 1]) (w := 4398046773248) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 393) (ns := [4398046773248, 128]) (w := 4398046773376) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 394) (ns := [4398046773248, 384]) (w := 4398046773632) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 395) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 396) (ns := [(adr (rk k t.1) 0), 4278190080]) (w := (adr (mate (rk k t.1)) 0)) h rfl rfl rfl rfl rfl (sTo (r' := mate (rk k t.1)) (o := 0) (by omega) (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 397) (ns := [x8]) (w := x8) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 398) (ns := [x9]) (w := x9) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 399) (ns := [(K k), 4294967295]) (w := (K k - 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 400) (ns := [(K k - 1), 4294967041]) (w := 1) h rfl rfl rfl rfl rfl ((a_ltu ..).trans (ind_one (by omega))) ?_
  refine Go.alu (pc := 401) (ns := [4294967295, 0, 1]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 402) (ns := [(min (steps k) 8), 4294967295]) (w := (min (steps k) 8 - 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 403) (ns := [(min (steps k) 8 - 1), 1]) (w := (min (steps k) 8)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 404) (ns := [(steps k), (min (steps k) 8)]) (w := (steps k - min (steps k) 8)) h rfl rfl rfl rfl rfl ((a_sub_nat (by omega) (by omega)).trans (by omega)) ?_
  refine Go.sel (b' := [(10, 262144), (23, 3), (54, 0), (193, (down2 k t.1 (fun _ => 0) 0)), (194, 1), (199, 4278190080), (203, 8192), (204, 4278198272), (207, 16), (211, 5), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (240, (across2 k t.1 (fun _ => 0) 0)), (241, 0), (242, 0), (300, (field k 1968 4)), (323, (steps k)), (324, (min (steps k) 8)), (325, ((K k) + 254)), (330, 4398046773376), (331, 4398046773632), (333, (adr (mate (rk k t.1)) 0)), (339, (min (steps k) 8 - 1)), (340, (min (steps k) 8)), (341, (steps k - min (steps k) 8))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 405) (ns := [(min (steps k) 8 - 1)]) (w := ((4294967297 - min (steps k) 8) % 4294967296)) h rfl rfl rfl rfl rfl (a_neg (by omega) (by omega)) ?_
  refine Go.alu (pc := 406) (ns := [8192, 7]) (w := 64) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 407) (ns := [1, 7]) (w := 128) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 408) (ns := [128, 128]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 409) (ns := [64, 0]) (w := 64) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 410) (ns := [1, 6]) (w := 64) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 411) (ns := [64, 64]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 412) (ns := [1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 413) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 414) (ns := [0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 415) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 416) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 417) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 418) (ns := [1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(10, 262144), (23, 3), (193, (down2 k t.1 (fun _ => 0) 0)), (194, 1), (199, 4278190080), (204, 4278198272), (207, 16), (211, 5), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (240, (across2 k t.1 (fun _ => 0) 0)), (241, 0), (242, 0), (300, (field k 1968 4)), (323, (steps k)), (324, (min (steps k) 8)), (325, ((K k) + 254)), (330, 4398046773376), (331, 4398046773632), (333, (adr (mate (rk k t.1)) 0)), (340, (min (steps k) 8)), (341, (steps k - min (steps k) 8)), (342, ((4294967297 - min (steps k) 8) % 4294967296)), (346, 64), (348, 0), (349, 1), (350, 0), (351, 1), (352, 0), (353, 0), (354, 0), (355, 1)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem load_head3 (h : Setup k d) {x10 x194 x199 x204 x207 x211 x212 x213 x241 x242 x300 x323 x324 x330 x331 x333 x340 x341 x349 x350 x351 x352 x354 x355 : Nat} {v : Nat} (hr : rk k t.1 = 3)
    (cont : Go k d t a n 448 m 2 q [(10, x10), (23, 3), (194, x194), (199, x199), (204, x204), (207, x207), (211, x211), (212, x212), (213, x213), (241, x241), (242, x242), (300, x300), (323, x323), (324, x324), (325, ((K k) + 254)), (330, x330), (331, x331), (333, x333), (340, x340), (341, x341), (342, ((4294967297 - min (steps k) 8) % 4294967296)), (346, 64), (348, 0), (349, x349), (350, x350), (351, x351), (352, x352), (354, x354), (355, x355), (373, ((firstRow k t.1 a v) + 64)), (375, (firstCol k t.1 a v)), (377, ((firstRow k t.1 a v) + 128)), (378, 0), (379, ((4294967297 - min (steps k) 8) % 4294967296)), (380, (g % 8))] F) :
    Go k d t a (n + 16) 419 m 2 q [(10, x10), (23, 3), (193, (down2 k t.1 a v)), (194, x194), (199, x199), (204, x204), (207, x207), (211, x211), (212, x212), (213, x213), (240, (across2 k t.1 a v)), (241, x241), (242, x242), (300, x300), (323, x323), (324, x324), (325, ((K k) + 254)), (330, x330), (331, x331), (333, x333), (340, x340), (341, x341), (342, ((4294967297 - min (steps k) 8) % 4294967296)), (346, 64), (348, 0), (349, x349), (350, x350), (351, x351), (352, x352), (353, (g % 8)), (354, x354), (355, x355)] F := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  have hfr : firstRow k t.1 a v % 256 = 0 ∧ firstRow k t.1 a v < 4294967296 := first_row
  have hfc : firstCol k t.1 a v % 128 = 0 ∧ firstCol k t.1 a v < 4294967296 := first_col
  have hdv : (down2 k t.1 a v) < 4294967296 := Nat.mod_lt _ (by decide)
  refine Go.alu (pc := 419) (ns := [3, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 420) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 434) (ns := [((K k) + 254), 255]) (w := 0) h rfl rfl rfl rfl rfl ((a_ltu ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 435) (ns := [(down2 k t.1 a v), 31]) (w := ((down2 k t.1 a v) / 2 ^ 31)) h rfl rfl rfl rfl rfl ((a_shr_div (P := 2147483648) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 436) (ns := [(down2 k t.1 a v), ((down2 k t.1 a v) / 2 ^ 31)]) (w := (((down2 k t.1 a v) + (down2 k t.1 a v) / 2 ^ 31) % 2 ^ 32)) h rfl rfl rfl rfl rfl (a_add ..) ?_
  refine Go.alu (pc := 437) (ns := [(((down2 k t.1 a v) + (down2 k t.1 a v) / 2 ^ 31) % 2 ^ 32), 7]) (w := ((((down2 k t.1 a v) + (down2 k t.1 a v) / 2 ^ 31) % 2 ^ 32 * 128 % 2 ^ 32))) h rfl rfl rfl rfl rfl (a_shl (P := 128) (by decide)) ?_
  refine Go.alu (pc := 438) (ns := [((((down2 k t.1 a v) + (down2 k t.1 a v) / 2 ^ 31) % 2 ^ 32 * 128 % 2 ^ 32)), 4294967040]) (w := (firstRow k t.1 a v)) h rfl rfl rfl rfl rfl ((highs (by omega)).trans rfl) ?_
  refine Go.alu (pc := 439) (ns := [64, (firstRow k t.1 a v)]) (w := ((firstRow k t.1 a v) + 64)) h rfl rfl rfl rfl rfl (above (j := 8) (by omega) (by decide) rfl (by omega)) ?_
  refine Go.alu (pc := 440) (ns := [(across2 k t.1 a v), 7]) (w := (firstCol k t.1 a v)) h rfl rfl rfl rfl rfl ((a_shl (P := 128) (by decide)).trans rfl) ?_
  refine Go.alu (pc := 441) (ns := [(firstCol k t.1 a v), 0]) (w := (firstCol k t.1 a v)) h rfl rfl rfl rfl rfl (below (j := 7) (by omega) (by decide) rfl (by omega)) ?_
  refine Go.alu (pc := 442) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 443) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 444) (ns := [((firstRow k t.1 a v) + 64), 64]) (w := ((firstRow k t.1 a v) + 128)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 445) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 446) (ns := [((4294967297 - min (steps k) 8) % 4294967296)]) (w := ((4294967297 - min (steps k) 8) % 4294967296)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 447) (ns := [(g % 8)]) (w := (g % 8)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(10, x10), (23, 3), (194, x194), (199, x199), (204, x204), (207, x207), (211, x211), (212, x212), (213, x213), (241, x241), (242, x242), (300, x300), (323, x323), (324, x324), (325, ((K k) + 254)), (330, x330), (331, x331), (333, x333), (340, x340), (341, x341), (342, ((4294967297 - min (steps k) 8) % 4294967296)), (346, 64), (348, 0), (349, x349), (350, x350), (351, x351), (352, x352), (354, x354), (355, x355), (373, ((firstRow k t.1 a v) + 64)), (375, (firstCol k t.1 a v)), (377, ((firstRow k t.1 a v) + 128)), (378, 0), (379, ((4294967297 - min (steps k) 8) % 4294967296)), (380, (g % 8))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem load_end (h : Setup k d) {V g : Nat} :
    Go k d t a 72 656 m 2 q [(349, (1 - g / 8 % 2)), (353, (g % 8))] (⟨(V + 1), 0, 661, m, .wait (emptyAt ((g + 0) % 8)) (odd ((g + 0) / 8)) .acquire .cta, false⟩ :: ⟨(V + 1), 0, 670, m, .wait (emptyAt ((g + 1) % 8)) (odd ((g + 1) / 8)) .acquire .cta, false⟩ :: ⟨(V + 1), 0, 679, m, .wait (emptyAt ((g + 2) % 8)) (odd ((g + 2) / 8)) .acquire .cta, false⟩ :: ⟨(V + 1), 0, 688, m, .wait (emptyAt ((g + 3) % 8)) (odd ((g + 3) / 8)) .acquire .cta, false⟩ :: ⟨(V + 1), 0, 697, m, .wait (emptyAt ((g + 4) % 8)) (odd ((g + 4) / 8)) .acquire .cta, false⟩ :: ⟨(V + 1), 0, 706, m, .wait (emptyAt ((g + 5) % 8)) (odd ((g + 5) / 8)) .acquire .cta, false⟩ :: ⟨(V + 1), 0, 715, m, .wait (emptyAt ((g + 6) % 8)) (odd ((g + 6) / 8)) .acquire .cta, false⟩ :: ⟨(V + 1), 0, 724, m, .wait (emptyAt ((g + 7) % 8)) (odd ((g + 7) / 8)) .acquire .cta, false⟩ :: []) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.alu (pc := 656) (ns := [(g % 8), 3]) (w := (8 * (g % 8))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 657) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 658) (ns := [(adr (rk k t.1) 0), (8 * (g % 8))]) (w := (adr (rk k t.1) (8 * (g % 8)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 659) (ns := [(adr (rk k t.1) (8 * (g % 8))), 64]) (w := (adr (rk k t.1) (8 * (g % 8) + 64))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 660) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 661) (r := (rk k t.1)) (o := (8 * (g % 8) + 64)) (u := (1 - g / 8 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 662) (ns := [(g % 8), 1]) (w := ((g % 8) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 663) (ns := [((g % 8) + 1), 8]) (w := (ind ((g + 0) % 8 = 7))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 664) (ns := [0, ((g % 8) + 1), (ind ((g + 0) % 8 = 7))]) (w := ((g + 1) % 8)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 665) (ns := [1, 0, (ind ((g + 0) % 8 = 7))]) (w := (ind ((g + 0) % 8 = 7))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 666) (ns := [(1 - g / 8 % 2), (ind ((g + 0) % 8 = 7))]) (w := (1 - (g + 1) / 8 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 667) (ns := [((g + 1) % 8), 3]) (w := (8 * ((g + 1) % 8))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 668) (ns := [(adr (rk k t.1) 0), (8 * ((g + 1) % 8))]) (w := (adr (rk k t.1) (8 * ((g + 1) % 8)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 669) (ns := [(adr (rk k t.1) (8 * ((g + 1) % 8))), 64]) (w := (adr (rk k t.1) (8 * ((g + 1) % 8) + 64))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.wait (pc := 670) (r := (rk k t.1)) (o := (8 * ((g + 1) % 8) + 64)) (u := (1 - (g + 1) / 8 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 671) (ns := [((g + 1) % 8), 1]) (w := (((g + 1) % 8) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 672) (ns := [(((g + 1) % 8) + 1), 8]) (w := (ind ((g + 1) % 8 = 7))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 673) (ns := [0, (((g + 1) % 8) + 1), (ind ((g + 1) % 8 = 7))]) (w := ((g + 2) % 8)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 674) (ns := [1, 0, (ind ((g + 1) % 8 = 7))]) (w := (ind ((g + 1) % 8 = 7))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 675) (ns := [(1 - (g + 1) / 8 % 2), (ind ((g + 1) % 8 = 7))]) (w := (1 - (g + 2) / 8 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 676) (ns := [((g + 2) % 8), 3]) (w := (8 * ((g + 2) % 8))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 677) (ns := [(adr (rk k t.1) 0), (8 * ((g + 2) % 8))]) (w := (adr (rk k t.1) (8 * ((g + 2) % 8)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 678) (ns := [(adr (rk k t.1) (8 * ((g + 2) % 8))), 64]) (w := (adr (rk k t.1) (8 * ((g + 2) % 8) + 64))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.wait (pc := 679) (r := (rk k t.1)) (o := (8 * ((g + 2) % 8) + 64)) (u := (1 - (g + 2) / 8 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 680) (ns := [((g + 2) % 8), 1]) (w := (((g + 2) % 8) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 681) (ns := [(((g + 2) % 8) + 1), 8]) (w := (ind ((g + 2) % 8 = 7))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 682) (ns := [0, (((g + 2) % 8) + 1), (ind ((g + 2) % 8 = 7))]) (w := ((g + 3) % 8)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 683) (ns := [1, 0, (ind ((g + 2) % 8 = 7))]) (w := (ind ((g + 2) % 8 = 7))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 684) (ns := [(1 - (g + 2) / 8 % 2), (ind ((g + 2) % 8 = 7))]) (w := (1 - (g + 3) / 8 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 685) (ns := [((g + 3) % 8), 3]) (w := (8 * ((g + 3) % 8))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 686) (ns := [(adr (rk k t.1) 0), (8 * ((g + 3) % 8))]) (w := (adr (rk k t.1) (8 * ((g + 3) % 8)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 687) (ns := [(adr (rk k t.1) (8 * ((g + 3) % 8))), 64]) (w := (adr (rk k t.1) (8 * ((g + 3) % 8) + 64))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.wait (pc := 688) (r := (rk k t.1)) (o := (8 * ((g + 3) % 8) + 64)) (u := (1 - (g + 3) / 8 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 689) (ns := [((g + 3) % 8), 1]) (w := (((g + 3) % 8) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 690) (ns := [(((g + 3) % 8) + 1), 8]) (w := (ind ((g + 3) % 8 = 7))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 691) (ns := [0, (((g + 3) % 8) + 1), (ind ((g + 3) % 8 = 7))]) (w := ((g + 4) % 8)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 692) (ns := [1, 0, (ind ((g + 3) % 8 = 7))]) (w := (ind ((g + 3) % 8 = 7))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 693) (ns := [(1 - (g + 3) / 8 % 2), (ind ((g + 3) % 8 = 7))]) (w := (1 - (g + 4) / 8 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 694) (ns := [((g + 4) % 8), 3]) (w := (8 * ((g + 4) % 8))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 695) (ns := [(adr (rk k t.1) 0), (8 * ((g + 4) % 8))]) (w := (adr (rk k t.1) (8 * ((g + 4) % 8)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 696) (ns := [(adr (rk k t.1) (8 * ((g + 4) % 8))), 64]) (w := (adr (rk k t.1) (8 * ((g + 4) % 8) + 64))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.wait (pc := 697) (r := (rk k t.1)) (o := (8 * ((g + 4) % 8) + 64)) (u := (1 - (g + 4) / 8 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 698) (ns := [((g + 4) % 8), 1]) (w := (((g + 4) % 8) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 699) (ns := [(((g + 4) % 8) + 1), 8]) (w := (ind ((g + 4) % 8 = 7))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 700) (ns := [0, (((g + 4) % 8) + 1), (ind ((g + 4) % 8 = 7))]) (w := ((g + 5) % 8)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 701) (ns := [1, 0, (ind ((g + 4) % 8 = 7))]) (w := (ind ((g + 4) % 8 = 7))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 702) (ns := [(1 - (g + 4) / 8 % 2), (ind ((g + 4) % 8 = 7))]) (w := (1 - (g + 5) / 8 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 703) (ns := [((g + 5) % 8), 3]) (w := (8 * ((g + 5) % 8))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 704) (ns := [(adr (rk k t.1) 0), (8 * ((g + 5) % 8))]) (w := (adr (rk k t.1) (8 * ((g + 5) % 8)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 705) (ns := [(adr (rk k t.1) (8 * ((g + 5) % 8))), 64]) (w := (adr (rk k t.1) (8 * ((g + 5) % 8) + 64))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.wait (pc := 706) (r := (rk k t.1)) (o := (8 * ((g + 5) % 8) + 64)) (u := (1 - (g + 5) / 8 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 707) (ns := [((g + 5) % 8), 1]) (w := (((g + 5) % 8) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 708) (ns := [(((g + 5) % 8) + 1), 8]) (w := (ind ((g + 5) % 8 = 7))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 709) (ns := [0, (((g + 5) % 8) + 1), (ind ((g + 5) % 8 = 7))]) (w := ((g + 6) % 8)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 710) (ns := [1, 0, (ind ((g + 5) % 8 = 7))]) (w := (ind ((g + 5) % 8 = 7))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 711) (ns := [(1 - (g + 5) / 8 % 2), (ind ((g + 5) % 8 = 7))]) (w := (1 - (g + 6) / 8 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 712) (ns := [((g + 6) % 8), 3]) (w := (8 * ((g + 6) % 8))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 713) (ns := [(adr (rk k t.1) 0), (8 * ((g + 6) % 8))]) (w := (adr (rk k t.1) (8 * ((g + 6) % 8)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 714) (ns := [(adr (rk k t.1) (8 * ((g + 6) % 8))), 64]) (w := (adr (rk k t.1) (8 * ((g + 6) % 8) + 64))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.wait (pc := 715) (r := (rk k t.1)) (o := (8 * ((g + 6) % 8) + 64)) (u := (1 - (g + 6) / 8 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 716) (ns := [((g + 6) % 8), 1]) (w := (((g + 6) % 8) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 717) (ns := [(((g + 6) % 8) + 1), 8]) (w := (ind ((g + 6) % 8 = 7))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 718) (ns := [0, (((g + 6) % 8) + 1), (ind ((g + 6) % 8 = 7))]) (w := ((g + 7) % 8)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 719) (ns := [1, 0, (ind ((g + 6) % 8 = 7))]) (w := (ind ((g + 6) % 8 = 7))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 720) (ns := [(1 - (g + 6) / 8 % 2), (ind ((g + 6) % 8 = 7))]) (w := (1 - (g + 7) / 8 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 721) (ns := [((g + 7) % 8), 3]) (w := (8 * ((g + 7) % 8))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 722) (ns := [(adr (rk k t.1) 0), (8 * ((g + 7) % 8))]) (w := (adr (rk k t.1) (8 * ((g + 7) % 8)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 723) (ns := [(adr (rk k t.1) (8 * ((g + 7) % 8))), 64]) (w := (adr (rk k t.1) (8 * ((g + 7) % 8) + 64))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.wait (pc := 724) (r := (rk k t.1)) (o := (8 * ((g + 7) % 8) + 64)) (u := (1 - (g + 7) / 8 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.jump (pc := 725) h rfl rfl ?_
  exact Go.mono (Go.exit (n := 0) (pc := 1874) h rfl rfl) (by omega)

end
end Lachesis.Gemm
