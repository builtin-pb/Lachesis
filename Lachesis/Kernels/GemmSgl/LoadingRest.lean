import Kernels.GemmSgl.LoadingBase

/-! # The loading warp: between the fillings, the answer read, and the end

Written by `scripts/loading.py`. -/

namespace Lachesis.GemmSgl
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {a : Nat → Nat} {n m : Nat} {q : St} {F : List Entry}

theorem load_next1 (h : Setup k d) {x10 x23 x189 x191 x192 x193 x209 x210 x265 x288 x289 x290 x295 x296 x304 x305 x309 x311 x312 x314 x315 x316 x317 x318 x336 x338 : Nat} {j g : Nat} (hj : j + 1 < min (steps k) 8)
    (cont : Go k d t a n 410 m 2 q [(10, x10), (23, x23), (189, x189), (191, x191), (192, x192), (193, x193), (209, x209), (210, x210), (265, x265), (288, x288), (289, x289), (290, x290), (295, x295), (296, x296), (303, (min (steps k) 8)), (304, x304), (305, x305), (309, x309), (311, x311), (312, x312), (314, x314), (315, x315), (316, x316), (317, x317), (318, x318), (336, x336), (338, x338), (340, (128 * j + 128)), (341, ((4294967297 - min (steps k) 8 + (j + 1)) % 4294967296)), (342, ((g + 1) % 8))] F) :
    Go k d t a (n + 6) 446 m 2 q [(10, x10), (23, x23), (189, x189), (191, x191), (192, x192), (193, x193), (209, x209), (210, x210), (265, x265), (288, x288), (289, x289), (290, x290), (295, x295), (296, x296), (303, (min (steps k) 8)), (304, x304), (305, x305), (309, x309), (311, x311), (312, x312), (313, ((g + 1) % 8)), (314, x314), (315, x315), (316, x316), (317, x317), (318, x318), (336, x336), (338, x338), (340, (128 * j)), (341, ((4294967297 - min (steps k) 8 + j) % 4294967296))] F := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.alu (pc := 446) (ns := [((4294967297 - min (steps k) 8 + j) % 4294967296), 1]) (w := ((4294967297 - min (steps k) 8 + (j + 1)) % 4294967296)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 447) (ns := [(128 * j), 128]) (w := (128 * j + 128)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 448) (ns := [((4294967297 - min (steps k) 8 + (j + 1)) % 4294967296), 1]) (w := 1) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.alu (pc := 449) (ns := [((g + 1) % 8)]) (w := ((g + 1) % 8)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 450) (ns := [(min (steps k) 8)]) (w := (min (steps k) 8)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 451) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(10, x10), (23, x23), (189, x189), (191, x191), (192, x192), (193, x193), (209, x209), (210, x210), (265, x265), (288, x288), (289, x289), (290, x290), (295, x295), (296, x296), (303, (min (steps k) 8)), (304, x304), (305, x305), (309, x309), (311, x311), (312, x312), (314, x314), (315, x315), (316, x316), (317, x317), (318, x318), (336, x336), (338, x338), (340, (128 * j + 128)), (341, ((4294967297 - min (steps k) 8 + (j + 1)) % 4294967296)), (342, ((g + 1) % 8))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem load_out1 (h : Setup k d) {x10 x23 x189 x191 x192 x193 x209 x265 x290 x295 x296 x304 x305 x309 x311 x312 x314 x315 x316 x317 x318 x336 x338 : Nat} {j g : Nat} (hj : j + 1 = min (steps k) 8) (h8 : steps k ≤ 8)
    (cont : Go k d t a n 498 m 2 q [(10, x10), (23, x23), (189, x189), (191, x191), (192, x192), (193, x193), (209, x209), (210, 0), (265, x265), (288, (steps k)), (289, (min (steps k) 8)), (290, x290), (295, x295), (296, x296), (303, (min (steps k) 8)), (304, x304), (305, x305), (309, x309), (311, x311), (312, x312), (313, ((g + 1) % 8)), (314, x314), (315, x315), (316, x316), (317, x317), (318, x318), (401, 1)] F) :
    Go k d t a (n + 9) 446 m 2 q [(10, x10), (23, x23), (189, x189), (191, x191), (192, x192), (193, x193), (209, x209), (210, 0), (265, x265), (288, (steps k)), (289, (min (steps k) 8)), (290, x290), (295, x295), (296, x296), (303, (min (steps k) 8)), (304, x304), (305, x305), (309, x309), (311, x311), (312, x312), (313, ((g + 1) % 8)), (314, x314), (315, x315), (316, x316), (317, x317), (318, x318), (336, x336), (338, x338), (340, (128 * j)), (341, ((4294967297 - min (steps k) 8 + j) % 4294967296))] F := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.alu (pc := 446) (ns := [((4294967297 - min (steps k) 8 + j) % 4294967296), 1]) (w := ((4294967297 - min (steps k) 8 + (j + 1)) % 4294967296)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 447) (ns := [(128 * j), 128]) (w := (128 * j + 128)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 448) (ns := [((4294967297 - min (steps k) 8 + (j + 1)) % 4294967296), 1]) (w := 0) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 449) (ns := [((g + 1) % 8)]) (w := ((g + 1) % 8)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 450) (ns := [(min (steps k) 8)]) (w := (min (steps k) 8)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 451) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 452) (ns := [(steps k), (min (steps k) 8)]) (w := 1) h rfl rfl rfl rfl rfl ((a_les ..).trans (ind_one (by rw [toInt_small (by omega), toInt_small (by omega)]; omega))) ?_
  refine Go.taken (pc := 453) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 497) (ns := [0, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(10, x10), (23, x23), (189, x189), (191, x191), (192, x192), (193, x193), (209, x209), (210, 0), (265, x265), (288, (steps k)), (289, (min (steps k) 8)), (290, x290), (295, x295), (296, x296), (303, (min (steps k) 8)), (304, x304), (305, x305), (309, x309), (311, x311), (312, x312), (313, ((g + 1) % 8)), (314, x314), (315, x315), (316, x316), (317, x317), (318, x318), (401, 1)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem load_on (h : Setup k d) {x10 x23 x189 x191 x192 x193 x209 x210 x265 x290 x295 x296 x305 x309 x311 x312 x314 x315 x316 x317 x318 x336 x338 : Nat} {j g : Nat} (hj : j + 1 = min (steps k) 8) (h8 : 8 < steps k)
    (cont : Go k d t a n 456 m 2 q [(10, x10), (23, x23), (189, x189), (191, x191), (192, x192), (193, x193), (209, x209), (210, x210), (265, x265), (288, (steps k)), (289, (min (steps k) 8)), (290, x290), (295, x295), (296, x296), (303, (min (steps k) 8)), (304, (steps k - min (steps k) 8)), (305, x305), (309, x309), (311, x311), (312, x312), (314, x314), (315, x315), (316, x316), (317, x317), (318, x318), (336, x336), (338, x338), (339, (j + 1)), (371, (steps k)), (372, ((g + 1) % 8))] F) :
    Go k d t a (n + 10) 446 m 2 q [(10, x10), (23, x23), (189, x189), (191, x191), (192, x192), (193, x193), (209, x209), (210, x210), (265, x265), (288, (steps k)), (289, (min (steps k) 8)), (290, x290), (295, x295), (296, x296), (303, (min (steps k) 8)), (304, (steps k - min (steps k) 8)), (305, x305), (309, x309), (311, x311), (312, x312), (313, ((g + 1) % 8)), (314, x314), (315, x315), (316, x316), (317, x317), (318, x318), (336, x336), (338, x338), (340, (128 * j)), (341, ((4294967297 - min (steps k) 8 + j) % 4294967296))] F := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.alu (pc := 446) (ns := [((4294967297 - min (steps k) 8 + j) % 4294967296), 1]) (w := ((4294967297 - min (steps k) 8 + (j + 1)) % 4294967296)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 447) (ns := [(128 * j), 128]) (w := (128 * j + 128)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 448) (ns := [((4294967297 - min (steps k) 8 + (j + 1)) % 4294967296), 1]) (w := 0) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 449) (ns := [((g + 1) % 8)]) (w := ((g + 1) % 8)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 450) (ns := [(min (steps k) 8)]) (w := (j + 1)) h rfl rfl rfl rfl rfl ((a_mov ..).trans hj.symm) ?_
  refine Go.past (pc := 451) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 452) (ns := [(steps k), (min (steps k) 8)]) (w := 0) h rfl rfl rfl rfl rfl ((a_les ..).trans (ind_zero (by rw [toInt_small (by omega), toInt_small (by omega)]; omega))) ?_
  refine Go.past (pc := 453) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 454) (ns := [(steps k - min (steps k) 8), (j + 1)]) (w := (steps k)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 455) (ns := [((g + 1) % 8)]) (w := ((g + 1) % 8)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(10, x10), (23, x23), (189, x189), (191, x191), (192, x192), (193, x193), (209, x209), (210, x210), (265, x265), (288, (steps k)), (289, (min (steps k) 8)), (290, x290), (295, x295), (296, x296), (303, (min (steps k) 8)), (304, (steps k - min (steps k) 8)), (305, x305), (309, x309), (311, x311), (312, x312), (314, x314), (315, x315), (316, x316), (317, x317), (318, x318), (336, x336), (338, x338), (339, (j + 1)), (371, (steps k)), (372, ((g + 1) % 8))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem load_next2 (h : Setup k d) {x10 x23 x189 x191 x192 x193 x209 x210 x265 x288 x289 x290 x295 x296 x303 x304 x305 x309 x311 x312 x314 x315 x316 x317 x318 x336 x338 : Nat} {j g : Nat} (hj : j + 1 < steps k)
    (cont : Go k d t a n 456 m 2 q [(10, x10), (23, x23), (189, x189), (191, x191), (192, x192), (193, x193), (209, x209), (210, x210), (265, x265), (288, x288), (289, x289), (290, x290), (295, x295), (296, x296), (303, x303), (304, x304), (305, x305), (309, x309), (311, x311), (312, x312), (314, x314), (315, x315), (316, x316), (317, x317), (318, x318), (336, x336), (338, x338), (339, (j + 1)), (371, (steps k)), (372, ((g + 1) % 8))] F) :
    Go k d t a (n + 4) 493 m 2 q [(10, x10), (23, x23), (189, x189), (191, x191), (192, x192), (193, x193), (209, x209), (210, x210), (265, x265), (288, x288), (289, x289), (290, x290), (295, x295), (296, x296), (303, x303), (304, x304), (305, x305), (309, x309), (311, x311), (312, x312), (313, ((g + 1) % 8)), (314, x314), (315, x315), (316, x316), (317, x317), (318, x318), (336, x336), (338, x338), (339, j), (371, (steps k))] F := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.alu (pc := 493) (ns := [j, 1]) (w := (j + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 494) (ns := [(j + 1), (steps k)]) (w := 1) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.alu (pc := 495) (ns := [((g + 1) % 8)]) (w := ((g + 1) % 8)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 496) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(10, x10), (23, x23), (189, x189), (191, x191), (192, x192), (193, x193), (209, x209), (210, x210), (265, x265), (288, x288), (289, x289), (290, x290), (295, x295), (296, x296), (303, x303), (304, x304), (305, x305), (309, x309), (311, x311), (312, x312), (314, x314), (315, x315), (316, x316), (317, x317), (318, x318), (336, x336), (338, x338), (339, (j + 1)), (371, (steps k)), (372, ((g + 1) % 8))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem load_out2 (h : Setup k d) {x10 x23 x189 x191 x192 x193 x209 x265 x288 x289 x290 x295 x296 x303 x304 x305 x309 x311 x312 x314 x315 x316 x317 x318 x336 x338 : Nat} {j g : Nat} (hj : j + 1 = steps k)
    (cont : Go k d t a n 498 m 2 q [(10, x10), (23, x23), (189, x189), (191, x191), (192, x192), (193, x193), (209, x209), (210, 0), (265, x265), (288, x288), (289, x289), (290, x290), (295, x295), (296, x296), (303, x303), (304, x304), (305, x305), (309, x309), (311, x311), (312, x312), (313, ((g + 1) % 8)), (314, x314), (315, x315), (316, x316), (317, x317), (318, x318), (401, 1)] F) :
    Go k d t a (n + 5) 493 m 2 q [(10, x10), (23, x23), (189, x189), (191, x191), (192, x192), (193, x193), (209, x209), (210, 0), (265, x265), (288, x288), (289, x289), (290, x290), (295, x295), (296, x296), (303, x303), (304, x304), (305, x305), (309, x309), (311, x311), (312, x312), (313, ((g + 1) % 8)), (314, x314), (315, x315), (316, x316), (317, x317), (318, x318), (336, x336), (338, x338), (339, j), (371, (steps k))] F := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.alu (pc := 493) (ns := [j, 1]) (w := (j + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 494) (ns := [(j + 1), (steps k)]) (w := 0) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 495) (ns := [((g + 1) % 8)]) (w := ((g + 1) % 8)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 496) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 497) (ns := [0, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(10, x10), (23, x23), (189, x189), (191, x191), (192, x192), (193, x193), (209, x209), (210, 0), (265, x265), (288, x288), (289, x289), (290, x290), (295, x295), (296, x296), (303, x303), (304, x304), (305, x305), (309, x309), (311, x311), (312, x312), (313, ((g + 1) % 8)), (314, x314), (315, x315), (316, x316), (317, x317), (318, x318), (401, 1)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem load_read1 (h : Setup k d) {x23 x189 x191 x209 x288 x289 x290 x295 x296 x303 x304 x305 x309 x311 x312 x313 x314 x317 x318 : Nat} {S v : Nat} (ht : turned k) (hy : more (a v) = true)
    (cont : Go k d t a n 382 (m + 1) 2 q [(10, 262144), (23, x23), (189, x189), (191, x191), (192, (cx k t.1 % 2)), (193, (cy k t.1 % 2)), (208, (across2 k t.1 a (v + 1))), (209, (bits (a v) 48 16)), (210, 0), (212, (down2 k t.1 a (v + 1))), (265, (ind (¬turned k))), (288, x288), (289, x289), (290, x290), (295, x295), (296, x296), (303, x303), (304, x304), (305, x305), (309, x309), (311, x311), (312, x312), (313, x313), (314, x314), (315, ((v + 1) % 2)), (316, ((v + 1) / 2 % 2)), (317, x317), (318, x318)] F) :
    Go k d t a (n + 50) 498 m 2 q [(10, 262144), (23, x23), (189, x189), (191, x191), (192, (cx k t.1 % 2)), (193, (cy k t.1 % 2)), (209, x209), (210, 0), (265, (ind (¬turned k))), (288, x288), (289, x289), (290, x290), (295, x295), (296, x296), (303, x303), (304, x304), (305, x305), (309, x309), (311, x311), (312, x312), (313, x313), (314, x314), (315, (v % 2)), (316, (v / 2 % 2)), (317, x317), (318, x318), (401, 1)] (⟨(v + 1), (S + 1), 498, m, .wbar, false⟩ :: ⟨(v + 1), (S + 1), 504, (m + 1), .wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta, false⟩ :: ⟨(v + 1), (S + 1), 507, (m + 1), .answer (v % 2) v, false⟩ :: ⟨(v + 1), (S + 1), 516, (m + 1), .fence (.proxy (.sp .shared)), false⟩ :: ⟨(v + 1), (S + 1), 517, (m + 1), .fence (.restricted (.sharedCta true)), false⟩ :: ⟨(v + 1), (S + 1), 521, (m + 1), .arrive 0 (backAt (v % 2)) 0 .relaxed .cluster, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hh := h.half
  have hx1 : bits (a v) 0 32 < 4294967296 := bits_lt; have hx2 : bits (a v) 32 16 < 65536 := bits_lt
  refine Go.wbar (pc := 498) h rfl rfl rfl (by omega) rfl ?_
  refine Go.alu (pc := 499) (ns := [(v % 2), 3]) (w := (8 * (v % 2))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 500) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 501) (ns := [(adr (rk k t.1) 0), (8 * (v % 2))]) (w := (adr (rk k t.1) (8 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 502) (ns := [(adr (rk k t.1) (8 * (v % 2))), 208]) (w := (adr (rk k t.1) (8 * (v % 2) + 208))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 503) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 504) (r := (rk k t.1)) (o := (8 * (v % 2) + 208)) (u := (v / 2 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 505) (ns := [(adr (rk k t.1) (8 * (v % 2))), (8 * (v % 2))]) (w := (adr (rk k t.1) (16 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 506) (ns := [(adr (rk k t.1) (16 * (v % 2))), 352]) (w := (adr (rk k t.1) (16 * (v % 2) + 352))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.answer (pc := 507) (s := (v % 2)) (c := v) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) (by unfold respAt; omega)) (by omega) ?_
  refine Go.yes (pc := 508) h rfl rfl rfl ?_
  refine Go.alu (pc := 509) (ns := [1, 0, (ind (more (a v) = true))]) (w := 1) h rfl rfl rfl rfl rfl (selInd (ite_eq_left hy).symm) ?_
  refine Go.overNot (pc := 510) h rfl rfl rfl (ind_ne.2 hy) ?_
  refine Go.overNot (pc := 511) h rfl rfl rfl (ind_ne.2 hy) ?_
  refine Go.overNot (pc := 512) h rfl rfl rfl (ind_ne.2 hy) ?_
  refine Go.field (pc := 513) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
  refine Go.field (pc := 514) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
  refine Go.field (pc := 515) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
  refine Go.fence (pc := 516) h rfl rfl rfl (by omega) nofun ?_
  refine Go.fence (pc := 517) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 518) (ns := [(adr (rk k t.1) (8 * (v % 2))), 224]) (w := (adr (rk k t.1) (8 * (v % 2) + 224))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 519) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 520) (r := (rk k t.1)) (o := (8 * (v % 2) + 224)) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 521) (r := 0) (o := (8 * (v % 2) + 224)) (tx := 0) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v418 =>  ?_
  refine Go.sel (b' := [(10, 262144), (23, x23), (189, x189), (191, x191), (192, (cx k t.1 % 2)), (193, (cy k t.1 % 2)), (209, (bits (a v) 48 16)), (210, 0), (265, (ind (¬turned k))), (288, x288), (289, x289), (290, x290), (295, x295), (296, x296), (303, x303), (304, x304), (305, x305), (309, x309), (311, x311), (312, x312), (313, x313), (314, x314), (315, (v % 2)), (316, (v / 2 % 2)), (317, x317), (318, x318), (401, 1), (412, 1), (413, (bits (a v) 0 32)), (414, (bits (a v) 32 16))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.taken (pc := 522) h rfl rfl rfl (by decide) ?_
  refine Go.past (pc := 571) h rfl rfl rfl (ind_zero (not_not_intro ht)) ?_
  refine Go.known (pc := 572) (o := 1952) (z := 0) h rfl rfl rfl rfl (by decide) (by decide) hh.2.2.2.2.2 ?_
  refine Go.known4 (pc := 573) (o := 1936) (z0 := 2147483648) (z1 := 0) (z2 := 2) (z3 := 2147483648) h rfl rfl rfl rfl (by decide) (by decide) hh.2.1 hh.2.2.1 hh.2.2.2.1 hh.2.2.2.2.1 ?_
  refine Go.known (pc := 574) (o := 1932) (z := 2) h rfl rfl rfl rfl (by decide) (by decide) hh.1 ?_
  refine Go.alu (pc := 575) (ns := [2, 1]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 576) (ns := [(bits (a v) 0 32), 2147483648]) (w := (bits (a v) 0 32 / 2)) h rfl rfl rfl rfl rfl (half (by omega)) ?_
  refine Go.alu (pc := 577) (ns := [(bits (a v) 0 32 / 2), 0]) (w := (bits (a v) 0 32 / 2)) h rfl rfl rfl rfl rfl ((a_shr_div (P := 1) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 578) (ns := [(bits (a v) 0 32), (bits (a v) 0 32 / 2), 0]) (w := (bits (a v) 0 32 / 2)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 579) (ns := [2, 1]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 580) (ns := [(bits (a v) 32 16), 2147483648]) (w := (bits (a v) 32 16 / 2)) h rfl rfl rfl rfl rfl (half (by omega)) ?_
  refine Go.alu (pc := 581) (ns := [(bits (a v) 32 16 / 2), 0]) (w := (bits (a v) 32 16 / 2)) h rfl rfl rfl rfl rfl ((a_shr_div (P := 1) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 582) (ns := [(bits (a v) 32 16), (bits (a v) 32 16 / 2), 0]) (w := (bits (a v) 32 16 / 2)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 583) (ns := [(bits (a v) 32 16 / 2), (bits (a v) 0 32 / 2)]) (w := (ofInt 32 (((bits (a v) 32 16 / 2) : Nat) - ((bits (a v) 0 32 / 2) : Nat) : Int))) h rfl rfl rfl rfl rfl (a_sub ..) ?_
  refine Go.alu (pc := 584) (ns := [(ofInt 32 (((bits (a v) 32 16 / 2) : Nat) - ((bits (a v) 0 32 / 2) : Nat) : Int)), 2, (bits (a v) 0 32)]) (w := ((2 * (bits (a v) 32 16 / 2) + bits (a v) 0 32 % 2))) h rfl rfl rfl rfl rfl (turnd rfl (by omega)) ?_
  refine Go.alu (pc := 585) (ns := [(bits (a v) 0 32 / 2), (bits (a v) 32 16 / 2)]) (w := (ofInt 32 (((bits (a v) 0 32 / 2) : Nat) - ((bits (a v) 32 16 / 2) : Nat) : Int))) h rfl rfl rfl rfl rfl (a_sub ..) ?_
  refine Go.alu (pc := 586) (ns := [(ofInt 32 (((bits (a v) 0 32 / 2) : Nat) - ((bits (a v) 32 16 / 2) : Nat) : Int)), 2, (bits (a v) 32 16)]) (w := ((2 * (bits (a v) 0 32 / 2) + bits (a v) 32 16 % 2))) h rfl rfl rfl rfl rfl (turnd rfl (by omega)) ?_
  refine Go.alu (pc := 587) (ns := [1, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 588) (ns := [((2 * (bits (a v) 32 16 / 2) + bits (a v) 0 32 % 2)), (cx k t.1 % 2)]) (w := (down2 k t.1 a (v + 1))) h rfl rfl rfl rfl rfl (by simp only [a_add, down2, corner, ht, ite_true]) ?_
  refine Go.alu (pc := 589) (ns := [((2 * (bits (a v) 0 32 / 2) + bits (a v) 32 16 % 2)), (cy k t.1 % 2)]) (w := (across2 k t.1 a (v + 1))) h rfl rfl rfl rfl rfl (by simp only [a_add, across2, corner, ht, ite_true]) ?_
  refine Go.alu (pc := 590) (ns := [(v % 2), 1]) (w := ((v % 2) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 591) (ns := [((v % 2) + 1), 2]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 592) (ns := [0, ((v % 2) + 1), (ind (v % 2 = 1))]) (w := ((v + 1) % 2)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 593) (ns := [1, 0, (ind (v % 2 = 1))]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.sel (b' := [(10, 262144), (23, x23), (189, x189), (191, x191), (192, (cx k t.1 % 2)), (193, (cy k t.1 % 2)), (208, (across2 k t.1 a (v + 1))), (209, (bits (a v) 48 16)), (210, 0), (212, (down2 k t.1 a (v + 1))), (265, (ind (¬turned k))), (288, x288), (289, x289), (290, x290), (295, x295), (296, x296), (303, x303), (304, x304), (305, x305), (309, x309), (311, x311), (312, x312), (313, x313), (314, x314), (315, ((v + 1) % 2)), (316, (v / 2 % 2)), (317, x317), (318, x318), (413, ((2 * (bits (a v) 32 16 / 2) + bits (a v) 0 32 % 2))), (414, ((2 * (bits (a v) 0 32 / 2) + bits (a v) 32 16 % 2))), (484, 1), (487, (ind (v % 2 = 1)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 594) (ns := [(v / 2 % 2), (ind (v % 2 = 1))]) (w := ((v + 1) / 2 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.taken (pc := 595) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(10, 262144), (23, x23), (189, x189), (191, x191), (192, (cx k t.1 % 2)), (193, (cy k t.1 % 2)), (208, (across2 k t.1 a (v + 1))), (209, (bits (a v) 48 16)), (210, 0), (212, (down2 k t.1 a (v + 1))), (265, (ind (¬turned k))), (288, x288), (289, x289), (290, x290), (295, x295), (296, x296), (303, x303), (304, x304), (305, x305), (309, x309), (311, x311), (312, x312), (313, x313), (314, x314), (315, ((v + 1) % 2)), (316, ((v + 1) / 2 % 2)), (317, x317), (318, x318)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem load_last1 (h : Setup k d) {x23 x189 x191 x209 x288 x289 x290 x295 x296 x303 x304 x305 x309 x311 x312 x313 x314 x317 x318 : Nat} {S v : Nat} (ht : turned k) (hy : ¬more (a v) = true)
    (cont : Go k d t a n 596 (m + 1) 2 q [(312, x312), (313, x313)] F) :
    Go k d t a (n + 50) 498 m 2 q [(10, 262144), (23, x23), (189, x189), (191, x191), (192, (cx k t.1 % 2)), (193, (cy k t.1 % 2)), (209, x209), (210, 0), (265, (ind (¬turned k))), (288, x288), (289, x289), (290, x290), (295, x295), (296, x296), (303, x303), (304, x304), (305, x305), (309, x309), (311, x311), (312, x312), (313, x313), (314, x314), (315, (v % 2)), (316, (v / 2 % 2)), (317, x317), (318, x318), (401, 1)] (⟨(v + 1), (S + 1), 498, m, .wbar, false⟩ :: ⟨(v + 1), (S + 1), 504, (m + 1), .wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta, false⟩ :: ⟨(v + 1), (S + 1), 507, (m + 1), .answer (v % 2) v, false⟩ :: ⟨(v + 1), (S + 1), 516, (m + 1), .fence (.proxy (.sp .shared)), false⟩ :: ⟨(v + 1), (S + 1), 517, (m + 1), .fence (.restricted (.sharedCta true)), false⟩ :: ⟨(v + 1), (S + 1), 521, (m + 1), .arrive 0 (backAt (v % 2)) 0 .relaxed .cluster, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hh := h.half
  refine Go.wbar (pc := 498) h rfl rfl rfl (by omega) rfl ?_
  refine Go.alu (pc := 499) (ns := [(v % 2), 3]) (w := (8 * (v % 2))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 500) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 501) (ns := [(adr (rk k t.1) 0), (8 * (v % 2))]) (w := (adr (rk k t.1) (8 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 502) (ns := [(adr (rk k t.1) (8 * (v % 2))), 208]) (w := (adr (rk k t.1) (8 * (v % 2) + 208))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 503) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 504) (r := (rk k t.1)) (o := (8 * (v % 2) + 208)) (u := (v / 2 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 505) (ns := [(adr (rk k t.1) (8 * (v % 2))), (8 * (v % 2))]) (w := (adr (rk k t.1) (16 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 506) (ns := [(adr (rk k t.1) (16 * (v % 2))), 352]) (w := (adr (rk k t.1) (16 * (v % 2) + 352))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.answer (pc := 507) (s := (v % 2)) (c := v) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) (by unfold respAt; omega)) (by omega) ?_
  refine Go.yes (pc := 508) h rfl rfl rfl ?_
  refine Go.alu (pc := 509) (ns := [1, 0, (ind (more (a v) = true))]) (w := 0) h rfl rfl rfl rfl rfl (selInd (ite_eq_right hy).symm) ?_
  refine Go.movNot (pc := 510) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.movNot (pc := 511) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.movNot (pc := 512) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.past (pc := 513) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.past (pc := 514) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.past (pc := 515) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.fence (pc := 516) h rfl rfl rfl (by omega) nofun ?_
  refine Go.fence (pc := 517) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 518) (ns := [(adr (rk k t.1) (8 * (v % 2))), 224]) (w := (adr (rk k t.1) (8 * (v % 2) + 224))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 519) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 520) (r := (rk k t.1)) (o := (8 * (v % 2) + 224)) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 521) (r := 0) (o := (8 * (v % 2) + 224)) (tx := 0) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v418 =>  ?_
  refine Go.sel (b' := [(10, 262144), (23, x23), (189, x189), (191, x191), (192, (cx k t.1 % 2)), (193, (cy k t.1 % 2)), (209, 0), (210, 0), (265, (ind (¬turned k))), (288, x288), (289, x289), (290, x290), (295, x295), (296, x296), (303, x303), (304, x304), (305, x305), (309, x309), (311, x311), (312, x312), (313, x313), (314, x314), (315, (v % 2)), (316, (v / 2 % 2)), (317, x317), (318, x318), (401, 1), (412, 0), (413, 0), (414, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.taken (pc := 522) h rfl rfl rfl (by decide) ?_
  refine Go.past (pc := 571) h rfl rfl rfl (ind_zero (not_not_intro ht)) ?_
  refine Go.known (pc := 572) (o := 1952) (z := 0) h rfl rfl rfl rfl (by decide) (by decide) hh.2.2.2.2.2 ?_
  refine Go.known4 (pc := 573) (o := 1936) (z0 := 2147483648) (z1 := 0) (z2 := 2) (z3 := 2147483648) h rfl rfl rfl rfl (by decide) (by decide) hh.2.1 hh.2.2.1 hh.2.2.2.1 hh.2.2.2.2.1 ?_
  refine Go.known (pc := 574) (o := 1932) (z := 2) h rfl rfl rfl rfl (by decide) (by decide) hh.1 ?_
  refine Go.alu (pc := 575) (ns := [2, 1]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 576) (ns := [0, 2147483648]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 577) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 578) (ns := [0, 0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 579) (ns := [2, 1]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 580) (ns := [0, 2147483648]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 581) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 582) (ns := [0, 0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 583) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 584) (ns := [0, 2, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 585) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 586) (ns := [0, 2, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 587) (ns := [0, 1]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 588) (ns := [0, (cx k t.1 % 2)]) (w := (cx k t.1 % 2)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 589) (ns := [0, (cy k t.1 % 2)]) (w := (cy k t.1 % 2)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 590) (ns := [(v % 2), 1]) (w := ((v % 2) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 591) (ns := [((v % 2) + 1), 2]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 592) (ns := [0, ((v % 2) + 1), (ind (v % 2 = 1))]) (w := ((v + 1) % 2)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 593) (ns := [1, 0, (ind (v % 2 = 1))]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.sel (b' := [(10, 262144), (23, x23), (189, x189), (191, x191), (192, (cx k t.1 % 2)), (193, (cy k t.1 % 2)), (208, (cy k t.1 % 2)), (209, 0), (210, 0), (212, (cx k t.1 % 2)), (265, (ind (¬turned k))), (288, x288), (289, x289), (290, x290), (295, x295), (296, x296), (303, x303), (304, x304), (305, x305), (309, x309), (311, x311), (312, x312), (313, x313), (314, x314), (315, ((v + 1) % 2)), (316, (v / 2 % 2)), (317, x317), (318, x318), (413, 0), (414, 0), (484, 0), (487, (ind (v % 2 = 1)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 594) (ns := [(v / 2 % 2), (ind (v % 2 = 1))]) (w := ((v + 1) / 2 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.past (pc := 595) h rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(312, x312), (313, x313)]) ⟨rfl, rfl, trivial⟩ ?_
  exact cont

theorem load_read0 (h : Setup k d) {x23 x189 x191 x209 x288 x289 x290 x295 x296 x303 x304 x305 x309 x311 x312 x313 x314 x317 x318 : Nat} {S v : Nat} (ht : ¬turned k) (hy : more (a v) = true)
    (cont : Go k d t a n 382 (m + 1) 2 q [(10, 262144), (23, x23), (189, x189), (191, x191), (192, (cx k t.1 % 2)), (193, (cy k t.1 % 2)), (208, (across2 k t.1 a (v + 1))), (209, (bits (a v) 48 16)), (210, 0), (212, (down2 k t.1 a (v + 1))), (265, (ind (¬turned k))), (288, x288), (289, x289), (290, x290), (295, x295), (296, x296), (303, x303), (304, x304), (305, x305), (309, x309), (311, x311), (312, x312), (313, x313), (314, x314), (315, ((v + 1) % 2)), (316, ((v + 1) / 2 % 2)), (317, x317), (318, x318)] F) :
    Go k d t a (n + 35) 498 m 2 q [(10, 262144), (23, x23), (189, x189), (191, x191), (192, (cx k t.1 % 2)), (193, (cy k t.1 % 2)), (209, x209), (210, 0), (265, (ind (¬turned k))), (288, x288), (289, x289), (290, x290), (295, x295), (296, x296), (303, x303), (304, x304), (305, x305), (309, x309), (311, x311), (312, x312), (313, x313), (314, x314), (315, (v % 2)), (316, (v / 2 % 2)), (317, x317), (318, x318), (401, 1)] (⟨(v + 1), (S + 1), 498, m, .wbar, false⟩ :: ⟨(v + 1), (S + 1), 504, (m + 1), .wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta, false⟩ :: ⟨(v + 1), (S + 1), 507, (m + 1), .answer (v % 2) v, false⟩ :: ⟨(v + 1), (S + 1), 516, (m + 1), .fence (.proxy (.sp .shared)), false⟩ :: ⟨(v + 1), (S + 1), 517, (m + 1), .fence (.restricted (.sharedCta true)), false⟩ :: ⟨(v + 1), (S + 1), 521, (m + 1), .arrive 0 (backAt (v % 2)) 0 .relaxed .cluster, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hh := h.half
  have hx1 : bits (a v) 0 32 < 4294967296 := bits_lt; have hx2 : bits (a v) 32 16 < 65536 := bits_lt
  refine Go.wbar (pc := 498) h rfl rfl rfl (by omega) rfl ?_
  refine Go.alu (pc := 499) (ns := [(v % 2), 3]) (w := (8 * (v % 2))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 500) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 501) (ns := [(adr (rk k t.1) 0), (8 * (v % 2))]) (w := (adr (rk k t.1) (8 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 502) (ns := [(adr (rk k t.1) (8 * (v % 2))), 208]) (w := (adr (rk k t.1) (8 * (v % 2) + 208))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 503) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 504) (r := (rk k t.1)) (o := (8 * (v % 2) + 208)) (u := (v / 2 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 505) (ns := [(adr (rk k t.1) (8 * (v % 2))), (8 * (v % 2))]) (w := (adr (rk k t.1) (16 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 506) (ns := [(adr (rk k t.1) (16 * (v % 2))), 352]) (w := (adr (rk k t.1) (16 * (v % 2) + 352))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.answer (pc := 507) (s := (v % 2)) (c := v) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) (by unfold respAt; omega)) (by omega) ?_
  refine Go.yes (pc := 508) h rfl rfl rfl ?_
  refine Go.alu (pc := 509) (ns := [1, 0, (ind (more (a v) = true))]) (w := 1) h rfl rfl rfl rfl rfl (selInd (ite_eq_left hy).symm) ?_
  refine Go.overNot (pc := 510) h rfl rfl rfl (ind_ne.2 hy) ?_
  refine Go.overNot (pc := 511) h rfl rfl rfl (ind_ne.2 hy) ?_
  refine Go.overNot (pc := 512) h rfl rfl rfl (ind_ne.2 hy) ?_
  refine Go.field (pc := 513) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
  refine Go.field (pc := 514) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
  refine Go.field (pc := 515) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
  refine Go.fence (pc := 516) h rfl rfl rfl (by omega) nofun ?_
  refine Go.fence (pc := 517) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 518) (ns := [(adr (rk k t.1) (8 * (v % 2))), 224]) (w := (adr (rk k t.1) (8 * (v % 2) + 224))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 519) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 520) (r := (rk k t.1)) (o := (8 * (v % 2) + 224)) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 521) (r := 0) (o := (8 * (v % 2) + 224)) (tx := 0) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v418 =>  ?_
  refine Go.sel (b' := [(10, 262144), (23, x23), (189, x189), (191, x191), (192, (cx k t.1 % 2)), (193, (cy k t.1 % 2)), (209, (bits (a v) 48 16)), (210, 0), (265, (ind (¬turned k))), (288, x288), (289, x289), (290, x290), (295, x295), (296, x296), (303, x303), (304, x304), (305, x305), (309, x309), (311, x311), (312, x312), (313, x313), (314, x314), (315, (v % 2)), (316, (v / 2 % 2)), (317, x317), (318, x318), (401, 1), (412, 1), (413, (bits (a v) 0 32)), (414, (bits (a v) 32 16))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.taken (pc := 522) h rfl rfl rfl (by decide) ?_
  refine Go.taken (pc := 571) h rfl rfl rfl (ind_ne.2 ht) ?_
  refine Go.alu (pc := 587) (ns := [1, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 588) (ns := [(bits (a v) 0 32), (cx k t.1 % 2)]) (w := (down2 k t.1 a (v + 1))) h rfl rfl rfl rfl rfl (by simp only [a_add, down2, corner, ht, ite_false]) ?_
  refine Go.alu (pc := 589) (ns := [(bits (a v) 32 16), (cy k t.1 % 2)]) (w := (across2 k t.1 a (v + 1))) h rfl rfl rfl rfl rfl (by simp only [a_add, across2, corner, ht, ite_false]) ?_
  refine Go.alu (pc := 590) (ns := [(v % 2), 1]) (w := ((v % 2) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 591) (ns := [((v % 2) + 1), 2]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 592) (ns := [0, ((v % 2) + 1), (ind (v % 2 = 1))]) (w := ((v + 1) % 2)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 593) (ns := [1, 0, (ind (v % 2 = 1))]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 594) (ns := [(v / 2 % 2), (ind (v % 2 = 1))]) (w := ((v + 1) / 2 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.taken (pc := 595) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(10, 262144), (23, x23), (189, x189), (191, x191), (192, (cx k t.1 % 2)), (193, (cy k t.1 % 2)), (208, (across2 k t.1 a (v + 1))), (209, (bits (a v) 48 16)), (210, 0), (212, (down2 k t.1 a (v + 1))), (265, (ind (¬turned k))), (288, x288), (289, x289), (290, x290), (295, x295), (296, x296), (303, x303), (304, x304), (305, x305), (309, x309), (311, x311), (312, x312), (313, x313), (314, x314), (315, ((v + 1) % 2)), (316, ((v + 1) / 2 % 2)), (317, x317), (318, x318)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem load_last0 (h : Setup k d) {x23 x189 x191 x209 x288 x289 x290 x295 x296 x303 x304 x305 x309 x311 x312 x313 x314 x317 x318 : Nat} {S v : Nat} (ht : ¬turned k) (hy : ¬more (a v) = true)
    (cont : Go k d t a n 596 (m + 1) 2 q [(312, x312), (313, x313)] F) :
    Go k d t a (n + 35) 498 m 2 q [(10, 262144), (23, x23), (189, x189), (191, x191), (192, (cx k t.1 % 2)), (193, (cy k t.1 % 2)), (209, x209), (210, 0), (265, (ind (¬turned k))), (288, x288), (289, x289), (290, x290), (295, x295), (296, x296), (303, x303), (304, x304), (305, x305), (309, x309), (311, x311), (312, x312), (313, x313), (314, x314), (315, (v % 2)), (316, (v / 2 % 2)), (317, x317), (318, x318), (401, 1)] (⟨(v + 1), (S + 1), 498, m, .wbar, false⟩ :: ⟨(v + 1), (S + 1), 504, (m + 1), .wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta, false⟩ :: ⟨(v + 1), (S + 1), 507, (m + 1), .answer (v % 2) v, false⟩ :: ⟨(v + 1), (S + 1), 516, (m + 1), .fence (.proxy (.sp .shared)), false⟩ :: ⟨(v + 1), (S + 1), 517, (m + 1), .fence (.restricted (.sharedCta true)), false⟩ :: ⟨(v + 1), (S + 1), 521, (m + 1), .arrive 0 (backAt (v % 2)) 0 .relaxed .cluster, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hh := h.half
  refine Go.wbar (pc := 498) h rfl rfl rfl (by omega) rfl ?_
  refine Go.alu (pc := 499) (ns := [(v % 2), 3]) (w := (8 * (v % 2))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 500) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 501) (ns := [(adr (rk k t.1) 0), (8 * (v % 2))]) (w := (adr (rk k t.1) (8 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 502) (ns := [(adr (rk k t.1) (8 * (v % 2))), 208]) (w := (adr (rk k t.1) (8 * (v % 2) + 208))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 503) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 504) (r := (rk k t.1)) (o := (8 * (v % 2) + 208)) (u := (v / 2 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 505) (ns := [(adr (rk k t.1) (8 * (v % 2))), (8 * (v % 2))]) (w := (adr (rk k t.1) (16 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 506) (ns := [(adr (rk k t.1) (16 * (v % 2))), 352]) (w := (adr (rk k t.1) (16 * (v % 2) + 352))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.answer (pc := 507) (s := (v % 2)) (c := v) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) (by unfold respAt; omega)) (by omega) ?_
  refine Go.yes (pc := 508) h rfl rfl rfl ?_
  refine Go.alu (pc := 509) (ns := [1, 0, (ind (more (a v) = true))]) (w := 0) h rfl rfl rfl rfl rfl (selInd (ite_eq_right hy).symm) ?_
  refine Go.movNot (pc := 510) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.movNot (pc := 511) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.movNot (pc := 512) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.past (pc := 513) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.past (pc := 514) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.past (pc := 515) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.fence (pc := 516) h rfl rfl rfl (by omega) nofun ?_
  refine Go.fence (pc := 517) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 518) (ns := [(adr (rk k t.1) (8 * (v % 2))), 224]) (w := (adr (rk k t.1) (8 * (v % 2) + 224))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 519) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 520) (r := (rk k t.1)) (o := (8 * (v % 2) + 224)) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 521) (r := 0) (o := (8 * (v % 2) + 224)) (tx := 0) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v418 =>  ?_
  refine Go.sel (b' := [(10, 262144), (23, x23), (189, x189), (191, x191), (192, (cx k t.1 % 2)), (193, (cy k t.1 % 2)), (209, 0), (210, 0), (265, (ind (¬turned k))), (288, x288), (289, x289), (290, x290), (295, x295), (296, x296), (303, x303), (304, x304), (305, x305), (309, x309), (311, x311), (312, x312), (313, x313), (314, x314), (315, (v % 2)), (316, (v / 2 % 2)), (317, x317), (318, x318), (401, 1), (412, 0), (413, 0), (414, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.taken (pc := 522) h rfl rfl rfl (by decide) ?_
  refine Go.taken (pc := 571) h rfl rfl rfl (ind_ne.2 ht) ?_
  refine Go.alu (pc := 587) (ns := [0, 1]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 588) (ns := [0, (cx k t.1 % 2)]) (w := (cx k t.1 % 2)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 589) (ns := [0, (cy k t.1 % 2)]) (w := (cy k t.1 % 2)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 590) (ns := [(v % 2), 1]) (w := ((v % 2) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 591) (ns := [((v % 2) + 1), 2]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 592) (ns := [0, ((v % 2) + 1), (ind (v % 2 = 1))]) (w := ((v + 1) % 2)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 593) (ns := [1, 0, (ind (v % 2 = 1))]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 594) (ns := [(v / 2 % 2), (ind (v % 2 = 1))]) (w := ((v + 1) / 2 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.past (pc := 595) h rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(312, x312), (313, x313)]) ⟨rfl, rfl, trivial⟩ ?_
  exact cont

theorem load_in1 (h : Setup k d) {x8 x9 : Nat}
    (cont : Go k d t a n 382 m 2 q [(10, 262144), (23, (rk k t.1)), (189, (8192 * (rk k t.1 / 2))), (191, ((5 * 2 ^ (rk k t.1 % 2)))), (192, (cx k t.1 % 2)), (193, (cy k t.1 % 2)), (208, (across2 k t.1 (fun _ => 0) 0)), (209, 0), (210, 0), (212, (down2 k t.1 (fun _ => 0) 0)), (265, (ind (¬turned k))), (288, (steps k)), (289, (min (steps k) 8)), (290, ((K k) + 254)), (295, 4398046773376), (296, 4398046773632), (303, (min (steps k) 8)), (304, (steps k - min (steps k) 8)), (305, ((4294967297 - min (steps k) 8) % 4294967296)), (309, (128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (311, (64 * (rk k t.1 % 2))), (312, 1), (313, 0), (314, 0), (315, 0), (316, 0), (317, 0), (318, 1)] F) :
    Go k d t a (n + 36) 346 m 2 q [(8, x8), (9, x9), (10, 262144), (13, (K k)), (23, (rk k t.1)), (187, (cx k t.1)), (189, (8192 * (rk k t.1 / 2))), (191, ((5 * 2 ^ (rk k t.1 % 2)))), (192, (cx k t.1 % 2)), (193, (cy k t.1 % 2)), (208, (across2 k t.1 (fun _ => 0) 0)), (209, 0), (210, 0), (212, (down2 k t.1 (fun _ => 0) 0)), (265, (ind (¬turned k))), (283, 0), (49, 1)] F := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  have hpl := (h.place t.1.isLt).2.2.2
  refine Go.past (pc := 346) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 347) (ns := [(K k), 127]) (w := ((K k) + 127)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 348) (ns := [((K k) + 127), 31]) (w := 0) h rfl rfl rfl rfl rfl (a_sar (P := 2 ^ 31) (by omega) (by decide) (by omega)) ?_
  refine Go.alu (pc := 349) (ns := [0, 25]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 350) (ns := [((K k) + 127), 0]) (w := ((K k) + 127)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 351) (ns := [((K k) + 127), 7]) (w := (steps k)) h rfl rfl rfl rfl rfl (a_sar (P := 128) (by omega) (by decide) (by unfold steps; omega)) ?_
  refine Go.alu (pc := 352) (ns := [(steps k), 8]) (w := (min (steps k) 8)) h rfl rfl rfl rfl rfl ((a_min (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 353) (ns := [(K k), 254]) (w := ((K k) + 254)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 354) (ns := [262144, 0]) (w := 262144) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 355) (ns := [262144, 16777216]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 356) (ns := [262144, 4398046511104]) (w := 4398046773248) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 357) (ns := [4398046773248, 18446744073709551615, 1]) (w := 4398046773248) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 358) (ns := [4398046773248, 128]) (w := 4398046773376) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 359) (ns := [4398046773248, 384]) (w := 4398046773632) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 360) (ns := [x8]) (w := x8) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 361) (ns := [x9]) (w := x9) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 362) (ns := [(K k), 4294967295]) (w := (K k - 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 363) (ns := [(K k - 1), 4294967041]) (w := 1) h rfl rfl rfl rfl rfl ((a_ltu ..).trans (ind_one (by omega))) ?_
  refine Go.alu (pc := 364) (ns := [4294967295, 0, 1]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 365) (ns := [(min (steps k) 8), 4294967295]) (w := (min (steps k) 8 - 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 366) (ns := [(min (steps k) 8 - 1), 1]) (w := (min (steps k) 8)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 367) (ns := [(steps k), (min (steps k) 8)]) (w := (steps k - min (steps k) 8)) h rfl rfl rfl rfl rfl ((a_sub_nat (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 368) (ns := [(min (steps k) 8 - 1)]) (w := ((4294967297 - min (steps k) 8) % 4294967296)) h rfl rfl rfl rfl rfl (a_neg (by omega) (by omega)) ?_
  refine Go.alu (pc := 369) (ns := [(8192 * (rk k t.1 / 2)), 7]) (w := (64 * (rk k t.1 / 2))) h rfl rfl rfl rfl rfl ((a_shr_div (P := 128) (by decide)).trans (by omega)) ?_
  refine Go.sel (b' := [(10, 262144), (23, (rk k t.1)), (49, 1), (187, (cx k t.1)), (189, (8192 * (rk k t.1 / 2))), (191, ((5 * 2 ^ (rk k t.1 % 2)))), (192, (cx k t.1 % 2)), (193, (cy k t.1 % 2)), (208, (across2 k t.1 (fun _ => 0) 0)), (209, 0), (210, 0), (212, (down2 k t.1 (fun _ => 0) 0)), (265, (ind (¬turned k))), (288, (steps k)), (289, (min (steps k) 8)), (290, ((K k) + 254)), (295, 4398046773376), (296, 4398046773632), (303, (min (steps k) 8)), (304, (steps k - min (steps k) 8)), (305, ((4294967297 - min (steps k) 8) % 4294967296)), (306, (64 * (rk k t.1 / 2)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 370) (ns := [(cx k t.1), 7]) (w := ((cx k t.1 * 128 % 2 ^ 32))) h rfl rfl rfl rfl rfl ((a_shl (P := 128) (by decide)).trans rfl) ?_
  refine Go.alu (pc := 371) (ns := [((cx k t.1 * 128 % 2 ^ 32)), 128]) (w := (128 * (rk k t.1 % 2))) h rfl rfl rfl rfl rfl ((a_bit (k := 7) rfl (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 372) (ns := [(64 * (rk k t.1 / 2)), (128 * (rk k t.1 % 2))]) (w := (128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))) h rfl rfl rfl rfl rfl (above (j := 7) (by omega) (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 373) (ns := [(cx k t.1), 6]) (w := ((cx k t.1 * 64 % 2 ^ 32))) h rfl rfl rfl rfl rfl ((a_shl (P := 64) (by decide)).trans rfl) ?_
  refine Go.alu (pc := 374) (ns := [((cx k t.1 * 64 % 2 ^ 32)), 64]) (w := (64 * (rk k t.1 % 2))) h rfl rfl rfl rfl rfl ((a_bit (k := 6) rfl (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 375) (ns := [1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 376) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 377) (ns := [1]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 378) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 379) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 380) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 381) (ns := [1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(10, 262144), (23, (rk k t.1)), (189, (8192 * (rk k t.1 / 2))), (191, ((5 * 2 ^ (rk k t.1 % 2)))), (192, (cx k t.1 % 2)), (193, (cy k t.1 % 2)), (208, (across2 k t.1 (fun _ => 0) 0)), (209, 0), (210, 0), (212, (down2 k t.1 (fun _ => 0) 0)), (265, (ind (¬turned k))), (288, (steps k)), (289, (min (steps k) 8)), (290, ((K k) + 254)), (295, 4398046773376), (296, 4398046773632), (303, (min (steps k) 8)), (304, (steps k - min (steps k) 8)), (305, ((4294967297 - min (steps k) 8) % 4294967296)), (309, (128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (311, (64 * (rk k t.1 % 2))), (312, 1), (313, 0), (314, 0), (315, 0), (316, 0), (317, 0), (318, 1)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem load_in0 (h : Setup k d) {x8 x9 : Nat}
    (cont : Go k d t a n 382 m 2 q [(10, 262144), (23, (rk k t.1)), (189, (8192 * (rk k t.1 / 2))), (191, ((5 * 2 ^ (rk k t.1 % 2)))), (192, (cx k t.1 % 2)), (193, (cy k t.1 % 2)), (208, (across2 k t.1 (fun _ => 0) 0)), (209, 0), (210, 0), (212, (down2 k t.1 (fun _ => 0) 0)), (265, (ind (¬turned k))), (288, (steps k)), (289, (min (steps k) 8)), (290, ((K k) + 254)), (295, 4398046773376), (296, 4398046773632), (303, (min (steps k) 8)), (304, (steps k - min (steps k) 8)), (305, ((4294967297 - min (steps k) 8) % 4294967296)), (309, (128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (311, (64 * (rk k t.1 % 2))), (312, 1), (313, 0), (314, 1), (315, 0), (316, 0), (317, 0), (318, 1)] F) :
    Go k d t a (n + 36) 346 m 2 q [(8, x8), (9, x9), (10, 262144), (13, (K k)), (23, (rk k t.1)), (187, (cx k t.1)), (189, (8192 * (rk k t.1 / 2))), (191, ((5 * 2 ^ (rk k t.1 % 2)))), (192, (cx k t.1 % 2)), (193, (cy k t.1 % 2)), (208, (across2 k t.1 (fun _ => 0) 0)), (209, 0), (210, 0), (212, (down2 k t.1 (fun _ => 0) 0)), (265, (ind (¬turned k))), (283, 0), (49, 0)] F := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  have hpl := (h.place t.1.isLt).2.2.2
  refine Go.past (pc := 346) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 347) (ns := [(K k), 127]) (w := ((K k) + 127)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 348) (ns := [((K k) + 127), 31]) (w := 0) h rfl rfl rfl rfl rfl (a_sar (P := 2 ^ 31) (by omega) (by decide) (by omega)) ?_
  refine Go.alu (pc := 349) (ns := [0, 25]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 350) (ns := [((K k) + 127), 0]) (w := ((K k) + 127)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 351) (ns := [((K k) + 127), 7]) (w := (steps k)) h rfl rfl rfl rfl rfl (a_sar (P := 128) (by omega) (by decide) (by unfold steps; omega)) ?_
  refine Go.alu (pc := 352) (ns := [(steps k), 8]) (w := (min (steps k) 8)) h rfl rfl rfl rfl rfl ((a_min (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 353) (ns := [(K k), 254]) (w := ((K k) + 254)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 354) (ns := [262144, 0]) (w := 262144) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 355) (ns := [262144, 16777216]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 356) (ns := [262144, 4398046511104]) (w := 4398046773248) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 357) (ns := [4398046773248, 18446744073709551615, 1]) (w := 4398046773248) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 358) (ns := [4398046773248, 128]) (w := 4398046773376) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 359) (ns := [4398046773248, 384]) (w := 4398046773632) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 360) (ns := [x8]) (w := x8) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 361) (ns := [x9]) (w := x9) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 362) (ns := [(K k), 4294967295]) (w := (K k - 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 363) (ns := [(K k - 1), 4294967041]) (w := 1) h rfl rfl rfl rfl rfl ((a_ltu ..).trans (ind_one (by omega))) ?_
  refine Go.alu (pc := 364) (ns := [4294967295, 0, 1]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 365) (ns := [(min (steps k) 8), 4294967295]) (w := (min (steps k) 8 - 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 366) (ns := [(min (steps k) 8 - 1), 1]) (w := (min (steps k) 8)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 367) (ns := [(steps k), (min (steps k) 8)]) (w := (steps k - min (steps k) 8)) h rfl rfl rfl rfl rfl ((a_sub_nat (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 368) (ns := [(min (steps k) 8 - 1)]) (w := ((4294967297 - min (steps k) 8) % 4294967296)) h rfl rfl rfl rfl rfl (a_neg (by omega) (by omega)) ?_
  refine Go.alu (pc := 369) (ns := [(8192 * (rk k t.1 / 2)), 7]) (w := (64 * (rk k t.1 / 2))) h rfl rfl rfl rfl rfl ((a_shr_div (P := 128) (by decide)).trans (by omega)) ?_
  refine Go.sel (b' := [(10, 262144), (23, (rk k t.1)), (49, 0), (187, (cx k t.1)), (189, (8192 * (rk k t.1 / 2))), (191, ((5 * 2 ^ (rk k t.1 % 2)))), (192, (cx k t.1 % 2)), (193, (cy k t.1 % 2)), (208, (across2 k t.1 (fun _ => 0) 0)), (209, 0), (210, 0), (212, (down2 k t.1 (fun _ => 0) 0)), (265, (ind (¬turned k))), (288, (steps k)), (289, (min (steps k) 8)), (290, ((K k) + 254)), (295, 4398046773376), (296, 4398046773632), (303, (min (steps k) 8)), (304, (steps k - min (steps k) 8)), (305, ((4294967297 - min (steps k) 8) % 4294967296)), (306, (64 * (rk k t.1 / 2)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 370) (ns := [(cx k t.1), 7]) (w := ((cx k t.1 * 128 % 2 ^ 32))) h rfl rfl rfl rfl rfl ((a_shl (P := 128) (by decide)).trans rfl) ?_
  refine Go.alu (pc := 371) (ns := [((cx k t.1 * 128 % 2 ^ 32)), 128]) (w := (128 * (rk k t.1 % 2))) h rfl rfl rfl rfl rfl ((a_bit (k := 7) rfl (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 372) (ns := [(64 * (rk k t.1 / 2)), (128 * (rk k t.1 % 2))]) (w := (128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))) h rfl rfl rfl rfl rfl (above (j := 7) (by omega) (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 373) (ns := [(cx k t.1), 6]) (w := ((cx k t.1 * 64 % 2 ^ 32))) h rfl rfl rfl rfl rfl ((a_shl (P := 64) (by decide)).trans rfl) ?_
  refine Go.alu (pc := 374) (ns := [((cx k t.1 * 64 % 2 ^ 32)), 64]) (w := (64 * (rk k t.1 % 2))) h rfl rfl rfl rfl rfl ((a_bit (k := 6) rfl (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 375) (ns := [1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 376) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 377) (ns := [0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 378) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 379) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 380) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 381) (ns := [1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(10, 262144), (23, (rk k t.1)), (189, (8192 * (rk k t.1 / 2))), (191, ((5 * 2 ^ (rk k t.1 % 2)))), (192, (cx k t.1 % 2)), (193, (cy k t.1 % 2)), (208, (across2 k t.1 (fun _ => 0) 0)), (209, 0), (210, 0), (212, (down2 k t.1 (fun _ => 0) 0)), (265, (ind (¬turned k))), (288, (steps k)), (289, (min (steps k) 8)), (290, ((K k) + 254)), (295, 4398046773376), (296, 4398046773632), (303, (min (steps k) 8)), (304, (steps k - min (steps k) 8)), (305, ((4294967297 - min (steps k) 8) % 4294967296)), (309, (128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (311, (64 * (rk k t.1 % 2))), (312, 1), (313, 0), (314, 1), (315, 0), (316, 0), (317, 0), (318, 1)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem load_head1 (h : Setup k d) {x10 x189 x191 x192 x193 x209 x210 x265 x288 x289 x295 x296 x303 x304 x312 x314 x315 x316 : Nat} {v g : Nat} (hr : (rk k t.1) = 0)
    (cont : Go k d t a n 410 m 2 q [(10, x10), (23, (rk k t.1)), (189, x189), (191, x191), (192, x192), (193, x193), (209, x209), (210, x210), (265, x265), (288, x288), (289, x289), (290, ((K k) + 254)), (295, x295), (296, x296), (303, x303), (304, x304), (305, ((4294967297 - min (steps k) 8) % 4294967296)), (309, (128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (311, (64 * (rk k t.1 % 2))), (312, x312), (314, x314), (315, x315), (316, x316), (317, ((v + 1) % 2)), (318, (1 - (v + 1) / 2 % 2)), (336, ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (338, ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2))), (340, 0), (341, ((4294967297 - min (steps k) 8) % 4294967296)), (342, (g % 8))] F) :
    Go k d t a (n + 28) 382 m 2 q [(10, x10), (23, (rk k t.1)), (189, x189), (191, x191), (192, x192), (193, x193), (208, (across2 k t.1 a v)), (209, x209), (210, x210), (212, (down2 k t.1 a v)), (265, x265), (288, x288), (289, x289), (290, ((K k) + 254)), (295, x295), (296, x296), (303, x303), (304, x304), (305, ((4294967297 - min (steps k) 8) % 4294967296)), (309, (128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (311, (64 * (rk k t.1 % 2))), (312, x312), (313, (g % 8)), (314, x314), (315, x315), (316, x316), (317, (v % 2)), (318, (1 - v / 2 % 2))] (⟨(v + 1), 0, 389, m, .wait (askedAt (v % 2)) (odd (v / 2)) .acquire .cta, false⟩ :: ⟨(v + 1), 0, 391, m, .arrive 0 (goAt (v % 2)) 0 .release .cta, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  have hfr : firstRow k t.1 a v % 256 = 0 ∧ firstRow k t.1 a v < 4294967296 := first_row
  have hfc : firstCol k t.1 a v % 128 = 0 ∧ firstCol k t.1 a v < 4294967296 := first_col
  have hdv : (down2 k t.1 a v) < 4294967296 := Nat.mod_lt _ (by decide)
  refine Go.alu (pc := 382) (ns := [(rk k t.1), 0]) (w := (ind (¬(rk k t.1) = 0))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.past (pc := 383) h rfl rfl rfl (ind_zero (not_not_intro hr)) ?_
  refine Go.alu (pc := 384) (ns := [(v % 2), 3]) (w := (8 * (v % 2))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 385) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 386) (ns := [(adr (rk k t.1) 0), (8 * (v % 2))]) (w := (adr (rk k t.1) (8 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 387) (ns := [(adr (rk k t.1) (8 * (v % 2))), 320]) (w := (adr (rk k t.1) (8 * (v % 2) + 320))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 388) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 389) (r := (rk k t.1)) (o := (8 * (v % 2) + 320)) (u := (1 - v / 2 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 390) (ns := [(adr (rk k t.1) (8 * (v % 2))), 304]) (w := (adr (rk k t.1) (8 * (v % 2) + 304))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.arrive (pc := 391) (r := (rk k t.1)) (o := (8 * (v % 2) + 304)) (tx := 0) h rfl rfl rfl (by omega) (.inl ⟨rfl, rfl⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) hr.symm (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v327 =>  ?_
  refine Go.alu (pc := 392) (ns := [(v % 2), 1]) (w := ((v % 2) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 393) (ns := [((v % 2) + 1), 2]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 394) (ns := [0, ((v % 2) + 1), (ind (v % 2 = 1))]) (w := ((v + 1) % 2)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 395) (ns := [1, 0, (ind (v % 2 = 1))]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 396) (ns := [(1 - v / 2 % 2), (ind (v % 2 = 1))]) (w := (1 - (v + 1) / 2 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 397) (ns := [((K k) + 254), 255]) (w := 0) h rfl rfl rfl rfl rfl ((a_ltu ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 398) (ns := [(down2 k t.1 a v), 31]) (w := ((down2 k t.1 a v) / 2 ^ 31)) h rfl rfl rfl rfl rfl ((a_shr_div (P := 2147483648) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 399) (ns := [(down2 k t.1 a v), ((down2 k t.1 a v) / 2 ^ 31)]) (w := (((down2 k t.1 a v) + (down2 k t.1 a v) / 2 ^ 31) % 2 ^ 32)) h rfl rfl rfl rfl rfl (a_add ..) ?_
  refine Go.alu (pc := 400) (ns := [(((down2 k t.1 a v) + (down2 k t.1 a v) / 2 ^ 31) % 2 ^ 32), 7]) (w := (((((down2 k t.1 a v) + (down2 k t.1 a v) / 2 ^ 31) % 2 ^ 32) * 128 % 2 ^ 32))) h rfl rfl rfl rfl rfl (a_shl (P := 128) (by decide)) ?_
  refine Go.alu (pc := 401) (ns := [(((((down2 k t.1 a v) + (down2 k t.1 a v) / 2 ^ 31) % 2 ^ 32) * 128 % 2 ^ 32)), 4294967040]) (w := (firstRow k t.1 a v)) h rfl rfl rfl rfl rfl ((highs (by omega)).trans rfl) ?_
  refine Go.alu (pc := 402) (ns := [(128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2)), (firstRow k t.1 a v)]) (w := ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))) h rfl rfl rfl rfl rfl (above (j := 8) (by omega) (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 403) (ns := [(across2 k t.1 a v), 7]) (w := (firstCol k t.1 a v)) h rfl rfl rfl rfl rfl ((a_shl (P := 128) (by decide)).trans rfl) ?_
  refine Go.alu (pc := 404) (ns := [(firstCol k t.1 a v), (64 * (rk k t.1 % 2))]) (w := ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2))) h rfl rfl rfl rfl rfl (below (j := 7) (by omega) (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 405) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(10, x10), (23, (rk k t.1)), (189, x189), (191, x191), (192, x192), (193, x193), (209, x209), (210, x210), (265, x265), (288, x288), (289, x289), (290, ((K k) + 254)), (295, x295), (296, x296), (303, x303), (304, x304), (305, ((4294967297 - min (steps k) 8) % 4294967296)), (309, (128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (311, (64 * (rk k t.1 % 2))), (312, x312), (313, (g % 8)), (314, x314), (315, x315), (316, x316), (317, ((v + 1) % 2)), (318, (1 - (v + 1) / 2 % 2)), (331, 0), (336, ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (338, ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2))), (339, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.past (pc := 406) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 407) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 408) (ns := [((4294967297 - min (steps k) 8) % 4294967296)]) (w := ((4294967297 - min (steps k) 8) % 4294967296)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 409) (ns := [(g % 8)]) (w := (g % 8)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(10, x10), (23, (rk k t.1)), (189, x189), (191, x191), (192, x192), (193, x193), (209, x209), (210, x210), (265, x265), (288, x288), (289, x289), (290, ((K k) + 254)), (295, x295), (296, x296), (303, x303), (304, x304), (305, ((4294967297 - min (steps k) 8) % 4294967296)), (309, (128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (311, (64 * (rk k t.1 % 2))), (312, x312), (314, x314), (315, x315), (316, x316), (317, ((v + 1) % 2)), (318, (1 - (v + 1) / 2 % 2)), (336, ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (338, ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2))), (340, 0), (341, ((4294967297 - min (steps k) 8) % 4294967296)), (342, (g % 8))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem load_head0 (h : Setup k d) {x10 x189 x191 x192 x193 x209 x210 x265 x288 x289 x295 x296 x303 x304 x312 x314 x315 x316 x317 x318 : Nat} {v g : Nat} (hr : ¬(rk k t.1) = 0)
    (cont : Go k d t a n 410 m 2 q [(10, x10), (23, (rk k t.1)), (189, x189), (191, x191), (192, x192), (193, x193), (209, x209), (210, x210), (265, x265), (288, x288), (289, x289), (290, ((K k) + 254)), (295, x295), (296, x296), (303, x303), (304, x304), (305, ((4294967297 - min (steps k) 8) % 4294967296)), (309, (128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (311, (64 * (rk k t.1 % 2))), (312, x312), (314, x314), (315, x315), (316, x316), (317, x317), (318, x318), (336, ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (338, ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2))), (340, 0), (341, ((4294967297 - min (steps k) 8) % 4294967296)), (342, (g % 8))] F) :
    Go k d t a (n + 15) 382 m 2 q [(10, x10), (23, (rk k t.1)), (189, x189), (191, x191), (192, x192), (193, x193), (208, (across2 k t.1 a v)), (209, x209), (210, x210), (212, (down2 k t.1 a v)), (265, x265), (288, x288), (289, x289), (290, ((K k) + 254)), (295, x295), (296, x296), (303, x303), (304, x304), (305, ((4294967297 - min (steps k) 8) % 4294967296)), (309, (128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (311, (64 * (rk k t.1 % 2))), (312, x312), (313, (g % 8)), (314, x314), (315, x315), (316, x316), (317, x317), (318, x318)] F := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  have hfr : firstRow k t.1 a v % 256 = 0 ∧ firstRow k t.1 a v < 4294967296 := first_row
  have hfc : firstCol k t.1 a v % 128 = 0 ∧ firstCol k t.1 a v < 4294967296 := first_col
  have hdv : (down2 k t.1 a v) < 4294967296 := Nat.mod_lt _ (by decide)
  refine Go.alu (pc := 382) (ns := [(rk k t.1), 0]) (w := (ind (¬(rk k t.1) = 0))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.taken (pc := 383) h rfl rfl rfl (ind_ne.2 hr) ?_
  refine Go.alu (pc := 397) (ns := [((K k) + 254), 255]) (w := 0) h rfl rfl rfl rfl rfl ((a_ltu ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 398) (ns := [(down2 k t.1 a v), 31]) (w := ((down2 k t.1 a v) / 2 ^ 31)) h rfl rfl rfl rfl rfl ((a_shr_div (P := 2147483648) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 399) (ns := [(down2 k t.1 a v), ((down2 k t.1 a v) / 2 ^ 31)]) (w := (((down2 k t.1 a v) + (down2 k t.1 a v) / 2 ^ 31) % 2 ^ 32)) h rfl rfl rfl rfl rfl (a_add ..) ?_
  refine Go.alu (pc := 400) (ns := [(((down2 k t.1 a v) + (down2 k t.1 a v) / 2 ^ 31) % 2 ^ 32), 7]) (w := (((((down2 k t.1 a v) + (down2 k t.1 a v) / 2 ^ 31) % 2 ^ 32) * 128 % 2 ^ 32))) h rfl rfl rfl rfl rfl (a_shl (P := 128) (by decide)) ?_
  refine Go.alu (pc := 401) (ns := [(((((down2 k t.1 a v) + (down2 k t.1 a v) / 2 ^ 31) % 2 ^ 32) * 128 % 2 ^ 32)), 4294967040]) (w := (firstRow k t.1 a v)) h rfl rfl rfl rfl rfl ((highs (by omega)).trans rfl) ?_
  refine Go.alu (pc := 402) (ns := [(128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2)), (firstRow k t.1 a v)]) (w := ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))) h rfl rfl rfl rfl rfl (above (j := 8) (by omega) (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 403) (ns := [(across2 k t.1 a v), 7]) (w := (firstCol k t.1 a v)) h rfl rfl rfl rfl rfl ((a_shl (P := 128) (by decide)).trans rfl) ?_
  refine Go.alu (pc := 404) (ns := [(firstCol k t.1 a v), (64 * (rk k t.1 % 2))]) (w := ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2))) h rfl rfl rfl rfl rfl (below (j := 7) (by omega) (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 405) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 406) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 407) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 408) (ns := [((4294967297 - min (steps k) 8) % 4294967296)]) (w := ((4294967297 - min (steps k) 8) % 4294967296)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 409) (ns := [(g % 8)]) (w := (g % 8)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(10, x10), (23, (rk k t.1)), (189, x189), (191, x191), (192, x192), (193, x193), (209, x209), (210, x210), (265, x265), (288, x288), (289, x289), (290, ((K k) + 254)), (295, x295), (296, x296), (303, x303), (304, x304), (305, ((4294967297 - min (steps k) 8) % 4294967296)), (309, (128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (311, (64 * (rk k t.1 % 2))), (312, x312), (314, x314), (315, x315), (316, x316), (317, x317), (318, x318), (336, ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (338, ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2))), (340, 0), (341, ((4294967297 - min (steps k) 8) % 4294967296)), (342, (g % 8))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem load_end (h : Setup k d) {V g : Nat} :
    Go k d t a 72 596 m 2 q [(312, (1 - g / 8 % 2)), (313, (g % 8))] (⟨(V + 1), 0, 601, m, .wait (emptyAt ((g + 0) % 8)) (odd ((g + 0) / 8)) .relaxed .cluster, false⟩ :: ⟨(V + 1), 0, 610, m, .wait (emptyAt ((g + 1) % 8)) (odd ((g + 1) / 8)) .relaxed .cluster, false⟩ :: ⟨(V + 1), 0, 619, m, .wait (emptyAt ((g + 2) % 8)) (odd ((g + 2) / 8)) .relaxed .cluster, false⟩ :: ⟨(V + 1), 0, 628, m, .wait (emptyAt ((g + 3) % 8)) (odd ((g + 3) / 8)) .relaxed .cluster, false⟩ :: ⟨(V + 1), 0, 637, m, .wait (emptyAt ((g + 4) % 8)) (odd ((g + 4) / 8)) .relaxed .cluster, false⟩ :: ⟨(V + 1), 0, 646, m, .wait (emptyAt ((g + 5) % 8)) (odd ((g + 5) / 8)) .relaxed .cluster, false⟩ :: ⟨(V + 1), 0, 655, m, .wait (emptyAt ((g + 6) % 8)) (odd ((g + 6) / 8)) .relaxed .cluster, false⟩ :: ⟨(V + 1), 0, 664, m, .wait (emptyAt ((g + 7) % 8)) (odd ((g + 7) / 8)) .relaxed .cluster, false⟩ :: []) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.alu (pc := 596) (ns := [(g % 8), 3]) (w := (8 * (g % 8))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 597) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 598) (ns := [(adr (rk k t.1) 0), (8 * (g % 8))]) (w := (adr (rk k t.1) (8 * (g % 8)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 599) (ns := [(adr (rk k t.1) (8 * (g % 8))), 64]) (w := (adr (rk k t.1) (8 * (g % 8) + 64))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 600) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 601) (r := (rk k t.1)) (o := (8 * (g % 8) + 64)) (u := (1 - g / 8 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 602) (ns := [(g % 8), 1]) (w := ((g % 8) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 603) (ns := [((g % 8) + 1), 8]) (w := (ind ((g + 0) % 8 = 7))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 604) (ns := [0, ((g % 8) + 1), (ind ((g + 0) % 8 = 7))]) (w := ((g + 1) % 8)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 605) (ns := [1, 0, (ind ((g + 0) % 8 = 7))]) (w := (ind ((g + 0) % 8 = 7))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 606) (ns := [(1 - g / 8 % 2), (ind ((g + 0) % 8 = 7))]) (w := (1 - (g + 1) / 8 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 607) (ns := [((g + 1) % 8), 3]) (w := (8 * ((g + 1) % 8))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 608) (ns := [(adr (rk k t.1) 0), (8 * ((g + 1) % 8))]) (w := (adr (rk k t.1) (8 * ((g + 1) % 8)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 609) (ns := [(adr (rk k t.1) (8 * ((g + 1) % 8))), 64]) (w := (adr (rk k t.1) (8 * ((g + 1) % 8) + 64))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.wait (pc := 610) (r := (rk k t.1)) (o := (8 * ((g + 1) % 8) + 64)) (u := (1 - (g + 1) / 8 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 611) (ns := [((g + 1) % 8), 1]) (w := (((g + 1) % 8) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 612) (ns := [(((g + 1) % 8) + 1), 8]) (w := (ind ((g + 1) % 8 = 7))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 613) (ns := [0, (((g + 1) % 8) + 1), (ind ((g + 1) % 8 = 7))]) (w := ((g + 2) % 8)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 614) (ns := [1, 0, (ind ((g + 1) % 8 = 7))]) (w := (ind ((g + 1) % 8 = 7))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 615) (ns := [(1 - (g + 1) / 8 % 2), (ind ((g + 1) % 8 = 7))]) (w := (1 - (g + 2) / 8 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 616) (ns := [((g + 2) % 8), 3]) (w := (8 * ((g + 2) % 8))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 617) (ns := [(adr (rk k t.1) 0), (8 * ((g + 2) % 8))]) (w := (adr (rk k t.1) (8 * ((g + 2) % 8)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 618) (ns := [(adr (rk k t.1) (8 * ((g + 2) % 8))), 64]) (w := (adr (rk k t.1) (8 * ((g + 2) % 8) + 64))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.wait (pc := 619) (r := (rk k t.1)) (o := (8 * ((g + 2) % 8) + 64)) (u := (1 - (g + 2) / 8 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 620) (ns := [((g + 2) % 8), 1]) (w := (((g + 2) % 8) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 621) (ns := [(((g + 2) % 8) + 1), 8]) (w := (ind ((g + 2) % 8 = 7))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 622) (ns := [0, (((g + 2) % 8) + 1), (ind ((g + 2) % 8 = 7))]) (w := ((g + 3) % 8)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 623) (ns := [1, 0, (ind ((g + 2) % 8 = 7))]) (w := (ind ((g + 2) % 8 = 7))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 624) (ns := [(1 - (g + 2) / 8 % 2), (ind ((g + 2) % 8 = 7))]) (w := (1 - (g + 3) / 8 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 625) (ns := [((g + 3) % 8), 3]) (w := (8 * ((g + 3) % 8))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 626) (ns := [(adr (rk k t.1) 0), (8 * ((g + 3) % 8))]) (w := (adr (rk k t.1) (8 * ((g + 3) % 8)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 627) (ns := [(adr (rk k t.1) (8 * ((g + 3) % 8))), 64]) (w := (adr (rk k t.1) (8 * ((g + 3) % 8) + 64))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.wait (pc := 628) (r := (rk k t.1)) (o := (8 * ((g + 3) % 8) + 64)) (u := (1 - (g + 3) / 8 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 629) (ns := [((g + 3) % 8), 1]) (w := (((g + 3) % 8) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 630) (ns := [(((g + 3) % 8) + 1), 8]) (w := (ind ((g + 3) % 8 = 7))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 631) (ns := [0, (((g + 3) % 8) + 1), (ind ((g + 3) % 8 = 7))]) (w := ((g + 4) % 8)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 632) (ns := [1, 0, (ind ((g + 3) % 8 = 7))]) (w := (ind ((g + 3) % 8 = 7))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 633) (ns := [(1 - (g + 3) / 8 % 2), (ind ((g + 3) % 8 = 7))]) (w := (1 - (g + 4) / 8 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 634) (ns := [((g + 4) % 8), 3]) (w := (8 * ((g + 4) % 8))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 635) (ns := [(adr (rk k t.1) 0), (8 * ((g + 4) % 8))]) (w := (adr (rk k t.1) (8 * ((g + 4) % 8)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 636) (ns := [(adr (rk k t.1) (8 * ((g + 4) % 8))), 64]) (w := (adr (rk k t.1) (8 * ((g + 4) % 8) + 64))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.wait (pc := 637) (r := (rk k t.1)) (o := (8 * ((g + 4) % 8) + 64)) (u := (1 - (g + 4) / 8 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 638) (ns := [((g + 4) % 8), 1]) (w := (((g + 4) % 8) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 639) (ns := [(((g + 4) % 8) + 1), 8]) (w := (ind ((g + 4) % 8 = 7))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 640) (ns := [0, (((g + 4) % 8) + 1), (ind ((g + 4) % 8 = 7))]) (w := ((g + 5) % 8)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 641) (ns := [1, 0, (ind ((g + 4) % 8 = 7))]) (w := (ind ((g + 4) % 8 = 7))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 642) (ns := [(1 - (g + 4) / 8 % 2), (ind ((g + 4) % 8 = 7))]) (w := (1 - (g + 5) / 8 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 643) (ns := [((g + 5) % 8), 3]) (w := (8 * ((g + 5) % 8))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 644) (ns := [(adr (rk k t.1) 0), (8 * ((g + 5) % 8))]) (w := (adr (rk k t.1) (8 * ((g + 5) % 8)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 645) (ns := [(adr (rk k t.1) (8 * ((g + 5) % 8))), 64]) (w := (adr (rk k t.1) (8 * ((g + 5) % 8) + 64))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.wait (pc := 646) (r := (rk k t.1)) (o := (8 * ((g + 5) % 8) + 64)) (u := (1 - (g + 5) / 8 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 647) (ns := [((g + 5) % 8), 1]) (w := (((g + 5) % 8) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 648) (ns := [(((g + 5) % 8) + 1), 8]) (w := (ind ((g + 5) % 8 = 7))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 649) (ns := [0, (((g + 5) % 8) + 1), (ind ((g + 5) % 8 = 7))]) (w := ((g + 6) % 8)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 650) (ns := [1, 0, (ind ((g + 5) % 8 = 7))]) (w := (ind ((g + 5) % 8 = 7))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 651) (ns := [(1 - (g + 5) / 8 % 2), (ind ((g + 5) % 8 = 7))]) (w := (1 - (g + 6) / 8 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 652) (ns := [((g + 6) % 8), 3]) (w := (8 * ((g + 6) % 8))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 653) (ns := [(adr (rk k t.1) 0), (8 * ((g + 6) % 8))]) (w := (adr (rk k t.1) (8 * ((g + 6) % 8)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 654) (ns := [(adr (rk k t.1) (8 * ((g + 6) % 8))), 64]) (w := (adr (rk k t.1) (8 * ((g + 6) % 8) + 64))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.wait (pc := 655) (r := (rk k t.1)) (o := (8 * ((g + 6) % 8) + 64)) (u := (1 - (g + 6) / 8 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 656) (ns := [((g + 6) % 8), 1]) (w := (((g + 6) % 8) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 657) (ns := [(((g + 6) % 8) + 1), 8]) (w := (ind ((g + 6) % 8 = 7))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 658) (ns := [0, (((g + 6) % 8) + 1), (ind ((g + 6) % 8 = 7))]) (w := ((g + 7) % 8)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 659) (ns := [1, 0, (ind ((g + 6) % 8 = 7))]) (w := (ind ((g + 6) % 8 = 7))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 660) (ns := [(1 - (g + 6) / 8 % 2), (ind ((g + 6) % 8 = 7))]) (w := (1 - (g + 7) / 8 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 661) (ns := [((g + 7) % 8), 3]) (w := (8 * ((g + 7) % 8))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 662) (ns := [(adr (rk k t.1) 0), (8 * ((g + 7) % 8))]) (w := (adr (rk k t.1) (8 * ((g + 7) % 8)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 663) (ns := [(adr (rk k t.1) (8 * ((g + 7) % 8))), 64]) (w := (adr (rk k t.1) (8 * ((g + 7) % 8) + 64))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.wait (pc := 664) (r := (rk k t.1)) (o := (8 * ((g + 7) % 8) + 64)) (u := (1 - (g + 7) / 8 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.jump (pc := 665) h rfl rfl ?_
  exact Go.mono (Go.exit (n := 0) (pc := 1781) h rfl rfl) (by omega)

end
end Lachesis.GemmSgl
