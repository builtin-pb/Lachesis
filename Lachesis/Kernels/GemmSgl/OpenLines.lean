import Kernels.GemmSgl.OpenBase

/-! # The opening, line by line

Written by `scripts/opening.py`. -/

namespace Lachesis.GemmSgl
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {a : Nat → Nat} {n m : Nat} {q : St} {F : List Entry}

theorem open_a0 (h : Setup k d) (hl : ¬ln t = el t)
    (cont : Go k d t a n 31 (m + 2) 0 { q with fl := decide (ln t = el t) } [(1, (rk k t.1)), (2, (cx k t.1)), (3, (cx k t.1 % 2)), (4, (cy k t.1 % 2)), (5, 0), (6, (cy k t.1)), (7, 0), (8, k.grid.1), (9, k.grid.2.1), (10, 262144), (11, (field k 4 4)), (12, (field k 8 4)), (13, (field k 12 4)), (14, t.2.val), (15, (wp t)), (16, (wp t)), (20, 0), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (26, (field k 1280 8)), (27, (field k 1288 4)), (28, (field k 1296 8)), (29, (field k 1304 4)), (31, 1)] F) :
    Go k d t a (n + 23) 0 m 0 q [(0, t.2.val), (1, (rk k t.1)), (2, (cx k t.1)), (3, (cx k t.1 % 2)), (4, (cy k t.1 % 2)), (5, 0), (6, (cy k t.1)), (7, 0), (8, k.grid.1), (9, k.grid.2.1)] (⟨0, 0, 5, m, .shfl, false⟩ :: ⟨0, 0, 9, (m + 1), .elect, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.alu (pc := 0) (ns := [262144]) (w := 262144) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.param (pc := 1) (o := 4) h rfl rfl rfl rfl (by decide) (by decide) (by decide) ?_
  refine Go.param2 (pc := 2) (o := 8) h rfl rfl rfl rfl (by decide) (by decide) ?_
  refine Go.alu (pc := 3) (ns := [t.2.val]) (w := t.2.val) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 4) (ns := [t.2.val, 5]) (w := (wp t)) h rfl rfl rfl rfl rfl ((a_shr_div (P := 32) (by decide)).trans (by omega)) ?_
  refine Go.shfl (pc := 5) h rfl rfl rfl (by omega) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 6) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 7) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 8) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect0 (pc := 9) h rfl rfl rfl (by omega) rfl ?_
  refine Go.past (pc := 10) h rfl rfl rfl (ind_zero hl) ?_
  refine Go.alu (pc := 11) (ns := [(el t)]) (w := (el t)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 12) (ns := [(rk k t.1)]) (w := (rk k t.1)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 13) (ns := [(rk k t.1), 1]) (w := ((rk k t.1) % 2)) h rfl rfl rfl rfl rfl ((a_low (k := 1) rfl (by decide)).trans rfl) ?_
  refine Go.alu (pc := 14) (ns := [(rk k t.1), 1]) (w := (mate (rk k t.1))) h rfl rfl rfl rfl rfl (mate_xor hrk) ?_
  refine Go.param (pc := 15) (o := 1280) h rfl rfl rfl rfl (by decide) (by decide) (by decide) ?_
  refine Go.param (pc := 16) (o := 1288) h rfl rfl rfl rfl (by decide) (by decide) (by decide) ?_
  refine Go.param (pc := 17) (o := 1296) h rfl rfl rfl rfl (by decide) (by decide) (by decide) ?_
  refine Go.param (pc := 18) (o := 1304) h rfl rfl rfl rfl (by decide) (by decide) (by decide) ?_
  refine Go.alu (pc := 19) (ns := [(wp t), 1]) (w := (ind (¬wp t = 1))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.alu (pc := 20) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 21) (ns := [(ind (¬wp t = 1)), 1]) (w := 1) h rfl rfl rfl rfl rfl indOr1 ?_
  refine Go.taken (pc := 22) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(1, (rk k t.1)), (2, (cx k t.1)), (3, (cx k t.1 % 2)), (4, (cy k t.1 % 2)), (5, 0), (6, (cy k t.1)), (7, 0), (8, k.grid.1), (9, k.grid.2.1), (10, 262144), (11, (field k 4 4)), (12, (field k 8 4)), (13, (field k 12 4)), (14, t.2.val), (15, (wp t)), (16, (wp t)), (20, 0), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (26, (field k 1280 8)), (27, (field k 1288 4)), (28, (field k 1296 8)), (29, (field k 1304 4)), (31, 1)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_a10 (h : Setup k d) (hl : ln t = el t) (hw : ¬wp t = 1)
    (cont : Go k d t a n 31 (m + 2) 0 { q with fl := decide (ln t = el t) } [(1, (rk k t.1)), (2, (cx k t.1)), (3, (cx k t.1 % 2)), (4, (cy k t.1 % 2)), (5, 0), (6, (cy k t.1)), (7, 0), (8, k.grid.1), (9, k.grid.2.1), (10, 262144), (11, (field k 4 4)), (12, (field k 8 4)), (13, (field k 12 4)), (14, t.2.val), (15, (wp t)), (16, (wp t)), (20, 1), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (26, (field k 1280 8)), (27, (field k 1288 4)), (28, (field k 1296 8)), (29, (field k 1304 4)), (31, 0)] F) :
    Go k d t a (n + 23) 0 m 0 q [(0, t.2.val), (1, (rk k t.1)), (2, (cx k t.1)), (3, (cx k t.1 % 2)), (4, (cy k t.1 % 2)), (5, 0), (6, (cy k t.1)), (7, 0), (8, k.grid.1), (9, k.grid.2.1)] (⟨0, 0, 5, m, .shfl, false⟩ :: ⟨0, 0, 9, (m + 1), .elect, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.alu (pc := 0) (ns := [262144]) (w := 262144) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.param (pc := 1) (o := 4) h rfl rfl rfl rfl (by decide) (by decide) (by decide) ?_
  refine Go.param2 (pc := 2) (o := 8) h rfl rfl rfl rfl (by decide) (by decide) ?_
  refine Go.alu (pc := 3) (ns := [t.2.val]) (w := t.2.val) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 4) (ns := [t.2.val, 5]) (w := (wp t)) h rfl rfl rfl rfl rfl ((a_shr_div (P := 32) (by decide)).trans (by omega)) ?_
  refine Go.shfl (pc := 5) h rfl rfl rfl (by omega) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 6) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 7) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 8) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect0 (pc := 9) h rfl rfl rfl (by omega) rfl ?_
  refine Go.aluYes (pc := 10) (ns := [1]) (v := 1) h rfl rfl rfl rfl rfl rfl rfl (ind_ne.2 hl) ?_
  refine Go.alu (pc := 11) (ns := [(el t)]) (w := (el t)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 12) (ns := [(rk k t.1)]) (w := (rk k t.1)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 13) (ns := [(rk k t.1), 1]) (w := ((rk k t.1) % 2)) h rfl rfl rfl rfl rfl ((a_low (k := 1) rfl (by decide)).trans rfl) ?_
  refine Go.alu (pc := 14) (ns := [(rk k t.1), 1]) (w := (mate (rk k t.1))) h rfl rfl rfl rfl rfl (mate_xor hrk) ?_
  refine Go.param (pc := 15) (o := 1280) h rfl rfl rfl rfl (by decide) (by decide) (by decide) ?_
  refine Go.param (pc := 16) (o := 1288) h rfl rfl rfl rfl (by decide) (by decide) (by decide) ?_
  refine Go.param (pc := 17) (o := 1296) h rfl rfl rfl rfl (by decide) (by decide) (by decide) ?_
  refine Go.param (pc := 18) (o := 1304) h rfl rfl rfl rfl (by decide) (by decide) (by decide) ?_
  refine Go.alu (pc := 19) (ns := [(wp t), 1]) (w := (ind (¬wp t = 1))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.alu (pc := 20) (ns := [1, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 21) (ns := [(ind (¬wp t = 1)), 0]) (w := (ind (¬wp t = 1))) h rfl rfl rfl rfl rfl indOr0 ?_
  refine Go.taken (pc := 22) h rfl rfl rfl (ind_ne.2 hw) ?_
  refine Go.sel (b' := [(1, (rk k t.1)), (2, (cx k t.1)), (3, (cx k t.1 % 2)), (4, (cy k t.1 % 2)), (5, 0), (6, (cy k t.1)), (7, 0), (8, k.grid.1), (9, k.grid.2.1), (10, 262144), (11, (field k 4 4)), (12, (field k 8 4)), (13, (field k 12 4)), (14, t.2.val), (15, (wp t)), (16, (wp t)), (20, 1), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (26, (field k 1280 8)), (27, (field k 1288 4)), (28, (field k 1296 8)), (29, (field k 1304 4)), (31, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_a11 (h : Setup k d) (hl : ln t = el t) (hw : wp t = 1)
    (cont : Go k d t a n 31 (m + 2) 0 { q with fl := decide (ln t = el t) } [(1, (rk k t.1)), (2, (cx k t.1)), (3, (cx k t.1 % 2)), (4, (cy k t.1 % 2)), (5, 0), (6, (cy k t.1)), (7, 0), (8, k.grid.1), (9, k.grid.2.1), (10, 262144), (11, (field k 4 4)), (12, (field k 8 4)), (13, (field k 12 4)), (14, t.2.val), (15, (wp t)), (16, (wp t)), (20, 1), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (26, (field k 1280 8)), (27, (field k 1288 4)), (28, (field k 1296 8)), (29, (field k 1304 4)), (31, 0)] F) :
    Go k d t a (n + 31) 0 m 0 q [(0, t.2.val), (1, (rk k t.1)), (2, (cx k t.1)), (3, (cx k t.1 % 2)), (4, (cy k t.1 % 2)), (5, 0), (6, (cy k t.1)), (7, 0), (8, k.grid.1), (9, k.grid.2.1)] (⟨0, 0, 5, m, .shfl, false⟩ :: ⟨0, 0, 9, (m + 1), .elect, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.alu (pc := 0) (ns := [262144]) (w := 262144) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.param (pc := 1) (o := 4) h rfl rfl rfl rfl (by decide) (by decide) (by decide) ?_
  refine Go.param2 (pc := 2) (o := 8) h rfl rfl rfl rfl (by decide) (by decide) ?_
  refine Go.alu (pc := 3) (ns := [t.2.val]) (w := t.2.val) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 4) (ns := [t.2.val, 5]) (w := (wp t)) h rfl rfl rfl rfl rfl ((a_shr_div (P := 32) (by decide)).trans (by omega)) ?_
  refine Go.shfl (pc := 5) h rfl rfl rfl (by omega) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 6) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 7) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 8) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect0 (pc := 9) h rfl rfl rfl (by omega) rfl ?_
  refine Go.aluYes (pc := 10) (ns := [1]) (v := 1) h rfl rfl rfl rfl rfl rfl rfl (ind_ne.2 hl) ?_
  refine Go.alu (pc := 11) (ns := [(el t)]) (w := (el t)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 12) (ns := [(rk k t.1)]) (w := (rk k t.1)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 13) (ns := [(rk k t.1), 1]) (w := ((rk k t.1) % 2)) h rfl rfl rfl rfl rfl ((a_low (k := 1) rfl (by decide)).trans rfl) ?_
  refine Go.alu (pc := 14) (ns := [(rk k t.1), 1]) (w := (mate (rk k t.1))) h rfl rfl rfl rfl rfl (mate_xor hrk) ?_
  refine Go.param (pc := 15) (o := 1280) h rfl rfl rfl rfl (by decide) (by decide) (by decide) ?_
  refine Go.param (pc := 16) (o := 1288) h rfl rfl rfl rfl (by decide) (by decide) (by decide) ?_
  refine Go.param (pc := 17) (o := 1296) h rfl rfl rfl rfl (by decide) (by decide) (by decide) ?_
  refine Go.param (pc := 18) (o := 1304) h rfl rfl rfl rfl (by decide) (by decide) (by decide) ?_
  refine Go.alu (pc := 19) (ns := [(wp t), 1]) (w := (ind (¬wp t = 1))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.alu (pc := 20) (ns := [1, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 21) (ns := [(ind (¬wp t = 1)), 0]) (w := (ind (¬wp t = 1))) h rfl rfl rfl rfl rfl indOr0 ?_
  refine Go.past (pc := 22) h rfl rfl rfl (ind_zero (not_not_intro hw)) ?_
  refine Go.alu (pc := 23) (ns := [262144, 0]) (w := 262144) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(1, (rk k t.1)), (2, (cx k t.1)), (3, (cx k t.1 % 2)), (4, (cy k t.1 % 2)), (5, 0), (6, (cy k t.1)), (7, 0), (8, k.grid.1), (9, k.grid.2.1), (10, 262144), (11, (field k 4 4)), (12, (field k 8 4)), (13, (field k 12 4)), (14, t.2.val), (15, (wp t)), (16, (wp t)), (20, 1), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (26, (field k 1280 8)), (27, (field k 1288 4)), (28, (field k 1296 8)), (29, (field k 1304 4)), (31, 0), (33, 262144)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 24) (ns := [262144, 16777216]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 25) (ns := [262144, 4398046511104]) (w := 4398046773248) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 26) (ns := [4398046773248, 18446744073709551615, 1]) (w := 4398046773248) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 27) (ns := [4398046773248, 128]) (w := 4398046773376) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.prefetch (pc := 28) (o := 128) h rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 29) (ns := [4398046773248, 384]) (w := 4398046773632) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.prefetch (pc := 30) (o := 384) h rfl rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(1, (rk k t.1)), (2, (cx k t.1)), (3, (cx k t.1 % 2)), (4, (cy k t.1 % 2)), (5, 0), (6, (cy k t.1)), (7, 0), (8, k.grid.1), (9, k.grid.2.1), (10, 262144), (11, (field k 4 4)), (12, (field k 8 4)), (13, (field k 12 4)), (14, t.2.val), (15, (wp t)), (16, (wp t)), (20, 1), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (26, (field k 1280 8)), (27, (field k 1288 4)), (28, (field k 1296 8)), (29, (field k 1304 4)), (31, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_b0 (h : Setup k d) {x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x23 x24 x25 x26 x27 x28 x29 : Nat} 
    (cont : Go k d t a n 42 m 0 q [(1, x1), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, 262144), (11, x11), (12, x12), (13, x13), (14, x14), (15, x15), (16, (wp t)), (20, 0), (23, x23), (24, x24), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (31, 1)] F) :
    Go k d t a (n + 3) 31 m 0 q [(1, x1), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, 262144), (11, x11), (12, x12), (13, x13), (14, x14), (15, x15), (16, (wp t)), (20, 0), (23, x23), (24, x24), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (31, 1)] F := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.alu (pc := 31) (ns := [(wp t), 3]) (w := (ind (¬wp t = 3))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.alu (pc := 32) (ns := [(ind (¬wp t = 3)), 1]) (w := 1) h rfl rfl rfl rfl rfl indOr1 ?_
  refine Go.taken (pc := 33) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(1, x1), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, 262144), (11, x11), (12, x12), (13, x13), (14, x14), (15, x15), (16, (wp t)), (20, 0), (23, x23), (24, x24), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (31, 1)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_b10 (h : Setup k d) {x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x23 x24 x25 x26 x27 x28 x29 : Nat} (hw : ¬wp t = 3)
    (cont : Go k d t a n 42 m 0 q [(1, x1), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, 262144), (11, x11), (12, x12), (13, x13), (14, x14), (15, x15), (16, (wp t)), (20, 1), (23, x23), (24, x24), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (31, 0)] F) :
    Go k d t a (n + 3) 31 m 0 q [(1, x1), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, 262144), (11, x11), (12, x12), (13, x13), (14, x14), (15, x15), (16, (wp t)), (20, 1), (23, x23), (24, x24), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (31, 0)] F := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.alu (pc := 31) (ns := [(wp t), 3]) (w := (ind (¬wp t = 3))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.alu (pc := 32) (ns := [(ind (¬wp t = 3)), 0]) (w := (ind (¬wp t = 3))) h rfl rfl rfl rfl rfl indOr0 ?_
  refine Go.taken (pc := 33) h rfl rfl rfl (ind_ne.2 hw) ?_
  refine Go.sel (b' := [(1, x1), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, 262144), (11, x11), (12, x12), (13, x13), (14, x14), (15, x15), (16, (wp t)), (20, 1), (23, x23), (24, x24), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (31, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_b11 (h : Setup k d) {x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x23 x24 x25 x26 x27 x28 x29 : Nat} (hw : wp t = 3)
    (cont : Go k d t a n 42 m 0 q [(1, x1), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, 262144), (11, x11), (12, x12), (13, x13), (14, x14), (15, x15), (16, (wp t)), (20, 1), (23, x23), (24, x24), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (31, 0)] F) :
    Go k d t a (n + 11) 31 m 0 q [(1, x1), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, 262144), (11, x11), (12, x12), (13, x13), (14, x14), (15, x15), (16, (wp t)), (20, 1), (23, x23), (24, x24), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (31, 0)] F := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.alu (pc := 31) (ns := [(wp t), 3]) (w := (ind (¬wp t = 3))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.alu (pc := 32) (ns := [(ind (¬wp t = 3)), 0]) (w := (ind (¬wp t = 3))) h rfl rfl rfl rfl rfl indOr0 ?_
  refine Go.past (pc := 33) h rfl rfl rfl (ind_zero (not_not_intro hw)) ?_
  refine Go.alu (pc := 34) (ns := [262144, 0]) (w := 262144) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 35) (ns := [262144, 16777216]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 36) (ns := [262144, 4398046511104]) (w := 4398046773248) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 37) (ns := [4398046773248, 18446744073709551615, 1]) (w := 4398046773248) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 38) (ns := [4398046773248, 1408]) (w := 4398046774656) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.prefetch (pc := 39) (o := 1408) h rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 40) (ns := [4398046773248, 1664]) (w := 4398046774912) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.prefetch (pc := 41) (o := 1664) h rfl rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(1, x1), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, 262144), (11, x11), (12, x12), (13, x13), (14, x14), (15, x15), (16, (wp t)), (20, 1), (23, x23), (24, x24), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (31, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_c00 (h : Setup k d) {x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x23 x25 x26 x27 x28 x29 x31 : Nat} (hw : ¬wp t = 0) (hl : ¬ln t = el t)
    (cont : Go k d t a n 99 (m + 3) 0 { q with fl := decide (ln t = el t) } [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (23, x23), (24, ((rk k t.1) % 2)), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (31, x31), (49, 0)] F) :
    Go k d t a (n + 13) 42 m 0 q [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (20, 0), (23, x23), (24, ((rk k t.1) % 2)), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (31, x31)] (⟨0, 0, 45, m, .shfl, false⟩ :: ⟨0, 0, 49, (m + 1), .elect, false⟩ :: ⟨0, 0, 52, (m + 2), .shfl, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.alu (pc := 42) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 43) (ns := [(wp t), 2]) (w := (ind (wp t = 2))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 44) (ns := [0, (ind (wp t = 2))]) (w := 0) h rfl rfl rfl rfl rfl and0Ind ?_
  refine Go.shfl (pc := 45) h rfl rfl rfl (by omega) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 46) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 47) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 48) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect0 (pc := 49) h rfl rfl rfl (by omega) rfl ?_
  refine Go.past (pc := 50) h rfl rfl rfl (ind_zero hl) ?_
  refine Go.alu (pc := 51) (ns := [(el t)]) (w := (el t)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.shfl (pc := 52) h rfl rfl rfl (by omega) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 53) (ns := [(wp t), 0]) (w := (ind (¬wp t = 0))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.taken (pc := 54) h rfl rfl rfl (ind_ne.2 hw) ?_
  refine Go.sel (b' := [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (23, x23), (24, ((rk k t.1) % 2)), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (31, x31), (49, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_c01 (h : Setup k d) {x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x23 x25 x26 x27 x28 x29 x31 : Nat} (hw : ¬wp t = 0) (hl : ln t = el t)
    (cont : Go k d t a n 99 (m + 3) 0 { q with fl := decide (ln t = el t) } [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (23, x23), (24, ((rk k t.1) % 2)), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (31, x31), (49, (ind (wp t = 2)))] F) :
    Go k d t a (n + 13) 42 m 0 q [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (20, 1), (23, x23), (24, ((rk k t.1) % 2)), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (31, x31)] (⟨0, 0, 45, m, .shfl, false⟩ :: ⟨0, 0, 49, (m + 1), .elect, false⟩ :: ⟨0, 0, 52, (m + 2), .shfl, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.alu (pc := 42) (ns := [1, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 43) (ns := [(wp t), 2]) (w := (ind (wp t = 2))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 44) (ns := [1, (ind (wp t = 2))]) (w := (ind (wp t = 2))) h rfl rfl rfl rfl rfl and1Ind ?_
  refine Go.shfl (pc := 45) h rfl rfl rfl (by omega) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 46) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 47) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 48) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect0 (pc := 49) h rfl rfl rfl (by omega) rfl ?_
  refine Go.aluYes (pc := 50) (ns := [1]) (v := 1) h rfl rfl rfl rfl rfl rfl rfl (ind_ne.2 hl) ?_
  refine Go.alu (pc := 51) (ns := [(el t)]) (w := (el t)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.shfl (pc := 52) h rfl rfl rfl (by omega) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 53) (ns := [(wp t), 0]) (w := (ind (¬wp t = 0))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.taken (pc := 54) h rfl rfl rfl (ind_ne.2 hw) ?_
  refine Go.sel (b' := [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (23, x23), (24, ((rk k t.1) % 2)), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (31, x31), (49, (ind (wp t = 2)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_c10 (h : Setup k d) {x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x23 x25 x26 x27 x28 x29 x31 : Nat} (hw : wp t = 0) (hl : ¬ln t = el t)
    (cont : Go k d t a n 99 (m + 4) 0 { q with fl := decide (ln t = el t) } [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (23, x23), (24, ((rk k t.1) % 2)), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (31, x31), (49, 0)] F) :
    Go k d t a (n + 38) 42 m 0 q [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (20, 0), (23, x23), (24, ((rk k t.1) % 2)), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (31, x31)] (⟨0, 0, 45, m, .shfl, false⟩ :: ⟨0, 0, 49, (m + 1), .elect, false⟩ :: ⟨0, 0, 52, (m + 2), .shfl, false⟩ :: ⟨0, 0, 59, (m + 3), .elect, false⟩ :: ⟨0, 0, 67, (m + 4), .init (fullAt 0) (2 - rk k t.1 % 2), true⟩ :: ⟨0, 0, 70, (m + 4), .init (emptyAt 0) 4, true⟩ :: ⟨0, 0, 72, (m + 4), .init (fullAt 1) (2 - rk k t.1 % 2), true⟩ :: ⟨0, 0, 74, (m + 4), .init (emptyAt 1) 4, true⟩ :: ⟨0, 0, 76, (m + 4), .init (fullAt 2) (2 - rk k t.1 % 2), true⟩ :: ⟨0, 0, 78, (m + 4), .init (emptyAt 2) 4, true⟩ :: ⟨0, 0, 80, (m + 4), .init (fullAt 3) (2 - rk k t.1 % 2), true⟩ :: ⟨0, 0, 82, (m + 4), .init (emptyAt 3) 4, true⟩ :: ⟨0, 0, 84, (m + 4), .init (fullAt 4) (2 - rk k t.1 % 2), true⟩ :: ⟨0, 0, 86, (m + 4), .init (emptyAt 4) 4, true⟩ :: ⟨0, 0, 88, (m + 4), .init (fullAt 5) (2 - rk k t.1 % 2), true⟩ :: ⟨0, 0, 90, (m + 4), .init (emptyAt 5) 4, true⟩ :: ⟨0, 0, 92, (m + 4), .init (fullAt 6) (2 - rk k t.1 % 2), true⟩ :: ⟨0, 0, 94, (m + 4), .init (emptyAt 6) 4, true⟩ :: ⟨0, 0, 96, (m + 4), .init (fullAt 7) (2 - rk k t.1 % 2), true⟩ :: ⟨0, 0, 98, (m + 4), .init (emptyAt 7) 4, true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.alu (pc := 42) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 43) (ns := [(wp t), 2]) (w := (ind (wp t = 2))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 44) (ns := [0, (ind (wp t = 2))]) (w := 0) h rfl rfl rfl rfl rfl and0Ind ?_
  refine Go.shfl (pc := 45) h rfl rfl rfl (by omega) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 46) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 47) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 48) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect0 (pc := 49) h rfl rfl rfl (by omega) rfl ?_
  refine Go.past (pc := 50) h rfl rfl rfl (ind_zero hl) ?_
  refine Go.alu (pc := 51) (ns := [(el t)]) (w := (el t)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.shfl (pc := 52) h rfl rfl rfl (by omega) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 53) (ns := [(wp t), 0]) (w := (ind (¬wp t = 0))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.past (pc := 54) h rfl rfl rfl (ind_zero (not_not_intro hw)) ?_
  refine Go.alu (pc := 55) (ns := [(rk k t.1)]) (w := (rk k t.1)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 56) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 57) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 58) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect0 (pc := 59) h rfl rfl rfl (by omega) rfl ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.past (pc := 60) h rfl rfl rfl (ind_zero hl) ?_
  refine Go.alu (pc := 61) (ns := [(el t)]) (w := (el t)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 62) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 63) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (23, x23), (24, ((rk k t.1) % 2)), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (31, x31), (49, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_c11 (h : Setup k d) {x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x23 x25 x26 x27 x28 x29 x31 : Nat} (hw : wp t = 0) (hl : ln t = el t)
    (cont : Go k d t a n 99 (m + 4) 0 { q with fl := decide (ln t = el t) } [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (23, x23), (24, ((rk k t.1) % 2)), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (31, x31), (49, (ind (wp t = 2)))] F) :
    Go k d t a (n + 57) 42 m 0 q [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (20, 1), (23, x23), (24, ((rk k t.1) % 2)), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (31, x31)] (⟨0, 0, 45, m, .shfl, false⟩ :: ⟨0, 0, 49, (m + 1), .elect, false⟩ :: ⟨0, 0, 52, (m + 2), .shfl, false⟩ :: ⟨0, 0, 59, (m + 3), .elect, false⟩ :: ⟨0, 0, 67, (m + 4), .init (fullAt 0) (2 - rk k t.1 % 2), true⟩ :: ⟨0, 0, 70, (m + 4), .init (emptyAt 0) 4, true⟩ :: ⟨0, 0, 72, (m + 4), .init (fullAt 1) (2 - rk k t.1 % 2), true⟩ :: ⟨0, 0, 74, (m + 4), .init (emptyAt 1) 4, true⟩ :: ⟨0, 0, 76, (m + 4), .init (fullAt 2) (2 - rk k t.1 % 2), true⟩ :: ⟨0, 0, 78, (m + 4), .init (emptyAt 2) 4, true⟩ :: ⟨0, 0, 80, (m + 4), .init (fullAt 3) (2 - rk k t.1 % 2), true⟩ :: ⟨0, 0, 82, (m + 4), .init (emptyAt 3) 4, true⟩ :: ⟨0, 0, 84, (m + 4), .init (fullAt 4) (2 - rk k t.1 % 2), true⟩ :: ⟨0, 0, 86, (m + 4), .init (emptyAt 4) 4, true⟩ :: ⟨0, 0, 88, (m + 4), .init (fullAt 5) (2 - rk k t.1 % 2), true⟩ :: ⟨0, 0, 90, (m + 4), .init (emptyAt 5) 4, true⟩ :: ⟨0, 0, 92, (m + 4), .init (fullAt 6) (2 - rk k t.1 % 2), true⟩ :: ⟨0, 0, 94, (m + 4), .init (emptyAt 6) 4, true⟩ :: ⟨0, 0, 96, (m + 4), .init (fullAt 7) (2 - rk k t.1 % 2), true⟩ :: ⟨0, 0, 98, (m + 4), .init (emptyAt 7) 4, true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.alu (pc := 42) (ns := [1, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 43) (ns := [(wp t), 2]) (w := (ind (wp t = 2))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 44) (ns := [1, (ind (wp t = 2))]) (w := (ind (wp t = 2))) h rfl rfl rfl rfl rfl and1Ind ?_
  refine Go.shfl (pc := 45) h rfl rfl rfl (by omega) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 46) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 47) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 48) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect0 (pc := 49) h rfl rfl rfl (by omega) rfl ?_
  refine Go.aluYes (pc := 50) (ns := [1]) (v := 1) h rfl rfl rfl rfl rfl rfl rfl (ind_ne.2 hl) ?_
  refine Go.alu (pc := 51) (ns := [(el t)]) (w := (el t)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.shfl (pc := 52) h rfl rfl rfl (by omega) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 53) (ns := [(wp t), 0]) (w := (ind (¬wp t = 0))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.past (pc := 54) h rfl rfl rfl (ind_zero (not_not_intro hw)) ?_
  refine Go.alu (pc := 55) (ns := [(rk k t.1)]) (w := (rk k t.1)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 56) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 57) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 58) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect0 (pc := 59) h rfl rfl rfl (by omega) rfl ?_
  refine Go.aluYes (pc := 60) (ns := [1]) (v := 1) h rfl rfl rfl rfl rfl rfl rfl (ind_ne.2 hl) ?_
  refine Go.alu (pc := 61) (ns := [(el t)]) (w := (el t)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 62) (ns := [1, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 63) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 64) (ns := [(rk k t.1), 1]) (w := ((rk k t.1) % 2)) h rfl rfl rfl rfl rfl ((a_low (k := 1) rfl (by decide)).trans rfl) ?_
  refine Go.alu (pc := 65) (ns := [2, ((rk k t.1) % 2)]) (w := (2 - (rk k t.1) % 2)) h rfl rfl rfl rfl rfl ((a_sub_nat (by omega) (by omega)).trans (by omega)) ?_
  refine Go.sel (b' := [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (23, x23), (24, ((rk k t.1) % 2)), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (31, x31), (49, (ind (wp t = 2))), (68, (2 - (rk k t.1) % 2))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 66) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.init (pc := 67) (o := 0) (cnt := (2 - (rk k t.1) % 2)) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 68) (ns := [(adr (rk k t.1) 0), 64]) (w := (adr (rk k t.1) 64)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 69) (ns := [4]) (w := 4) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.init (pc := 70) (o := 64) (cnt := 4) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 71) (ns := [(adr (rk k t.1) 0), 8]) (w := (adr (rk k t.1) 8)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 72) (o := 8) (cnt := (2 - (rk k t.1) % 2)) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 73) (ns := [(adr (rk k t.1) 0), 72]) (w := (adr (rk k t.1) 72)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 74) (o := 72) (cnt := 4) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 75) (ns := [(adr (rk k t.1) 0), 16]) (w := (adr (rk k t.1) 16)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 76) (o := 16) (cnt := (2 - (rk k t.1) % 2)) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 77) (ns := [(adr (rk k t.1) 0), 80]) (w := (adr (rk k t.1) 80)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 78) (o := 80) (cnt := 4) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 79) (ns := [(adr (rk k t.1) 0), 24]) (w := (adr (rk k t.1) 24)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 80) (o := 24) (cnt := (2 - (rk k t.1) % 2)) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 81) (ns := [(adr (rk k t.1) 0), 88]) (w := (adr (rk k t.1) 88)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 82) (o := 88) (cnt := 4) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 83) (ns := [(adr (rk k t.1) 0), 32]) (w := (adr (rk k t.1) 32)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 84) (o := 32) (cnt := (2 - (rk k t.1) % 2)) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 85) (ns := [(adr (rk k t.1) 0), 96]) (w := (adr (rk k t.1) 96)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 86) (o := 96) (cnt := 4) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 87) (ns := [(adr (rk k t.1) 0), 40]) (w := (adr (rk k t.1) 40)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 88) (o := 40) (cnt := (2 - (rk k t.1) % 2)) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 89) (ns := [(adr (rk k t.1) 0), 104]) (w := (adr (rk k t.1) 104)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.sel (b' := [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (23, x23), (24, ((rk k t.1) % 2)), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (31, x31), (49, (ind (wp t = 2))), (68, (2 - (rk k t.1) % 2)), (69, (adr (rk k t.1) 0)), (71, 4), (81, (adr (rk k t.1) 104))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.init (pc := 90) (o := 104) (cnt := 4) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 91) (ns := [(adr (rk k t.1) 0), 48]) (w := (adr (rk k t.1) 48)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 92) (o := 48) (cnt := (2 - (rk k t.1) % 2)) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 93) (ns := [(adr (rk k t.1) 0), 112]) (w := (adr (rk k t.1) 112)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 94) (o := 112) (cnt := 4) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 95) (ns := [(adr (rk k t.1) 0), 56]) (w := (adr (rk k t.1) 56)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 96) (o := 56) (cnt := (2 - (rk k t.1) % 2)) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 97) (ns := [(adr (rk k t.1) 0), 120]) (w := (adr (rk k t.1) 120)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 98) (o := 120) (cnt := 4) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.sel (b' := [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (23, x23), (24, ((rk k t.1) % 2)), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (31, x31), (49, (ind (wp t = 2)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_d00 (h : Setup k d) {x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x23 x24 x25 x26 x27 x28 x29 x31 x49 : Nat} (hw : ¬wp t = 1) (hl : ¬ln t = el t)
    (cont : Go k d t a n 138 (m + 3) 0 { q with fl := decide (ln t = el t) } [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (23, x23), (24, x24), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (31, x31), (49, x49)] F) :
    Go k d t a (n + 12) 99 m 0 q [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (23, x23), (24, x24), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (31, x31), (49, x49)] (⟨0, 0, 99, m, .fence (.restricted .mbarInit), false⟩ :: ⟨0, 0, 101, m, .shfl, false⟩ :: ⟨0, 0, 105, (m + 1), .elect, false⟩ :: ⟨0, 0, 108, (m + 2), .shfl, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.fence (pc := 99) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 100) (ns := [(rk k t.1)]) (w := (rk k t.1)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.shfl (pc := 101) h rfl rfl rfl (by omega) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 102) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 103) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 104) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect0 (pc := 105) h rfl rfl rfl (by omega) rfl ?_
  refine Go.past (pc := 106) h rfl rfl rfl (ind_zero hl) ?_
  refine Go.alu (pc := 107) (ns := [(el t)]) (w := (el t)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.shfl (pc := 108) h rfl rfl rfl (by omega) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 109) (ns := [(wp t), 1]) (w := (ind (¬wp t = 1))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.taken (pc := 110) h rfl rfl rfl (ind_ne.2 hw) ?_
  refine Go.sel (b' := [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (23, x23), (24, x24), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (31, x31), (49, x49)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_d01 (h : Setup k d) {x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x23 x24 x25 x26 x27 x28 x29 x31 x49 : Nat} (hw : ¬wp t = 1) (hl : ln t = el t)
    (cont : Go k d t a n 138 (m + 3) 0 { q with fl := decide (ln t = el t) } [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (23, x23), (24, x24), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (31, x31), (49, x49)] F) :
    Go k d t a (n + 12) 99 m 0 q [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (23, x23), (24, x24), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (31, x31), (49, x49)] (⟨0, 0, 99, m, .fence (.restricted .mbarInit), false⟩ :: ⟨0, 0, 101, m, .shfl, false⟩ :: ⟨0, 0, 105, (m + 1), .elect, false⟩ :: ⟨0, 0, 108, (m + 2), .shfl, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.fence (pc := 99) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 100) (ns := [(rk k t.1)]) (w := (rk k t.1)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.shfl (pc := 101) h rfl rfl rfl (by omega) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 102) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 103) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 104) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect0 (pc := 105) h rfl rfl rfl (by omega) rfl ?_
  refine Go.aluYes (pc := 106) (ns := [1]) (v := 1) h rfl rfl rfl rfl rfl rfl rfl (ind_ne.2 hl) ?_
  refine Go.alu (pc := 107) (ns := [(el t)]) (w := (el t)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.shfl (pc := 108) h rfl rfl rfl (by omega) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 109) (ns := [(wp t), 1]) (w := (ind (¬wp t = 1))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.taken (pc := 110) h rfl rfl rfl (ind_ne.2 hw) ?_
  refine Go.sel (b' := [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (23, x23), (24, x24), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (31, x31), (49, x49)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_d10 (h : Setup k d) {x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x23 x24 x25 x26 x27 x28 x29 x31 x49 : Nat} (hw : wp t = 1) (hl : ¬ln t = el t)
    (cont : Go k d t a n 138 (m + 4) 0 { q with fl := decide (ln t = el t) } [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (23, x23), (24, x24), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (31, x31), (49, x49)] F) :
    Go k d t a (n + 28) 99 m 0 q [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (23, x23), (24, x24), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (31, x31), (49, x49)] (⟨0, 0, 99, m, .fence (.restricted .mbarInit), false⟩ :: ⟨0, 0, 101, m, .shfl, false⟩ :: ⟨0, 0, 105, (m + 1), .elect, false⟩ :: ⟨0, 0, 108, (m + 2), .shfl, false⟩ :: ⟨0, 0, 114, (m + 3), .elect, false⟩ :: ⟨0, 0, 122, (m + 4), .init 128 32, true⟩ :: ⟨0, 0, 125, (m + 4), .init 160 128, true⟩ :: ⟨0, 0, 127, (m + 4), .init 136 32, true⟩ :: ⟨0, 0, 129, (m + 4), .init 168 128, true⟩ :: ⟨0, 0, 131, (m + 4), .init 144 32, true⟩ :: ⟨0, 0, 133, (m + 4), .init 176 128, true⟩ :: ⟨0, 0, 135, (m + 4), .init 152 32, true⟩ :: ⟨0, 0, 137, (m + 4), .init 184 128, true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.fence (pc := 99) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 100) (ns := [(rk k t.1)]) (w := (rk k t.1)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.shfl (pc := 101) h rfl rfl rfl (by omega) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 102) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 103) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 104) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect0 (pc := 105) h rfl rfl rfl (by omega) rfl ?_
  refine Go.past (pc := 106) h rfl rfl rfl (ind_zero hl) ?_
  refine Go.alu (pc := 107) (ns := [(el t)]) (w := (el t)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.shfl (pc := 108) h rfl rfl rfl (by omega) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 109) (ns := [(wp t), 1]) (w := (ind (¬wp t = 1))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.past (pc := 110) h rfl rfl rfl (ind_zero (not_not_intro hw)) ?_
  refine Go.alu (pc := 111) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 112) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 113) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect0 (pc := 114) h rfl rfl rfl (by omega) rfl ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.past (pc := 115) h rfl rfl rfl (ind_zero hl) ?_
  refine Go.alu (pc := 116) (ns := [(el t)]) (w := (el t)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 117) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 118) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (23, x23), (24, x24), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (31, x31), (49, x49)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_d11 (h : Setup k d) {x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x23 x24 x25 x26 x27 x28 x29 x31 x49 : Nat} (hw : wp t = 1) (hl : ln t = el t)
    (cont : Go k d t a n 138 (m + 4) 0 { q with fl := decide (ln t = el t) } [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (23, x23), (24, x24), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (31, x31), (49, x49)] F) :
    Go k d t a (n + 39) 99 m 0 q [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (23, x23), (24, x24), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (31, x31), (49, x49)] (⟨0, 0, 99, m, .fence (.restricted .mbarInit), false⟩ :: ⟨0, 0, 101, m, .shfl, false⟩ :: ⟨0, 0, 105, (m + 1), .elect, false⟩ :: ⟨0, 0, 108, (m + 2), .shfl, false⟩ :: ⟨0, 0, 114, (m + 3), .elect, false⟩ :: ⟨0, 0, 122, (m + 4), .init 128 32, true⟩ :: ⟨0, 0, 125, (m + 4), .init 160 128, true⟩ :: ⟨0, 0, 127, (m + 4), .init 136 32, true⟩ :: ⟨0, 0, 129, (m + 4), .init 168 128, true⟩ :: ⟨0, 0, 131, (m + 4), .init 144 32, true⟩ :: ⟨0, 0, 133, (m + 4), .init 176 128, true⟩ :: ⟨0, 0, 135, (m + 4), .init 152 32, true⟩ :: ⟨0, 0, 137, (m + 4), .init 184 128, true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.fence (pc := 99) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 100) (ns := [(rk k t.1)]) (w := (rk k t.1)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.shfl (pc := 101) h rfl rfl rfl (by omega) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 102) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 103) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 104) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect0 (pc := 105) h rfl rfl rfl (by omega) rfl ?_
  refine Go.aluYes (pc := 106) (ns := [1]) (v := 1) h rfl rfl rfl rfl rfl rfl rfl (ind_ne.2 hl) ?_
  refine Go.alu (pc := 107) (ns := [(el t)]) (w := (el t)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.shfl (pc := 108) h rfl rfl rfl (by omega) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 109) (ns := [(wp t), 1]) (w := (ind (¬wp t = 1))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.past (pc := 110) h rfl rfl rfl (ind_zero (not_not_intro hw)) ?_
  refine Go.alu (pc := 111) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 112) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 113) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect0 (pc := 114) h rfl rfl rfl (by omega) rfl ?_
  refine Go.aluYes (pc := 115) (ns := [1]) (v := 1) h rfl rfl rfl rfl rfl rfl rfl (ind_ne.2 hl) ?_
  refine Go.alu (pc := 116) (ns := [(el t)]) (w := (el t)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 117) (ns := [1, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 118) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 119) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 120) (ns := [(adr (rk k t.1) 0), 128]) (w := (adr (rk k t.1) 128)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 121) (ns := [32]) (w := 32) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.init (pc := 122) (o := 128) (cnt := 32) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.sel (b' := [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (23, x23), (24, x24), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (31, x31), (49, x49), (103, (adr (rk k t.1) 0)), (105, 32)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 123) (ns := [(adr (rk k t.1) 0), 160]) (w := (adr (rk k t.1) 160)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 124) (ns := [128]) (w := 128) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.init (pc := 125) (o := 160) (cnt := 128) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 126) (ns := [(adr (rk k t.1) 0), 136]) (w := (adr (rk k t.1) 136)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 127) (o := 136) (cnt := 32) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 128) (ns := [(adr (rk k t.1) 0), 168]) (w := (adr (rk k t.1) 168)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 129) (o := 168) (cnt := 128) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 130) (ns := [(adr (rk k t.1) 0), 144]) (w := (adr (rk k t.1) 144)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 131) (o := 144) (cnt := 32) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 132) (ns := [(adr (rk k t.1) 0), 176]) (w := (adr (rk k t.1) 176)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 133) (o := 176) (cnt := 128) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 134) (ns := [(adr (rk k t.1) 0), 152]) (w := (adr (rk k t.1) 152)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 135) (o := 152) (cnt := 32) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 136) (ns := [(adr (rk k t.1) 0), 184]) (w := (adr (rk k t.1) 184)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 137) (o := 184) (cnt := 128) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.sel (b' := [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (23, x23), (24, x24), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (31, x31), (49, x49)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_e0 (h : Setup k d) {x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x23 x24 x25 x26 x27 x28 x29 x31 x49 : Nat} (hw : ¬wp t = 3)
    (cont : Go k d t a n 156 (m + 1) 0 q [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (23, x23), (24, x24), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (31, x31), (49, x49)] F) :
    Go k d t a (n + 4) 138 m 0 q [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (23, x23), (24, x24), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (31, x31), (49, x49)] (⟨0, 0, 138, m, .fence (.restricted .mbarInit), false⟩ :: ⟨0, 0, 139, m, .shfl, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.fence (pc := 138) h rfl rfl rfl (by omega) nofun ?_
  refine Go.shfl (pc := 139) h rfl rfl rfl (by omega) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 140) (ns := [(wp t), 3]) (w := (ind (¬wp t = 3))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.taken (pc := 141) h rfl rfl rfl (ind_ne.2 hw) ?_
  refine Go.sel (b' := [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (23, x23), (24, x24), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (31, x31), (49, x49)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_e10 (h : Setup k d) {x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x23 x24 x25 x26 x27 x28 x29 x31 x49 : Nat} (hw : wp t = 3) (hl : ¬ln t = el t)
    (cont : Go k d t a n 156 (m + 2) 0 { q with fl := decide (ln t = el t) } [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (23, x23), (24, x24), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (31, x31), (49, x49)] F) :
    Go k d t a (n + 14) 138 m 0 q [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (23, x23), (24, x24), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (31, x31), (49, x49)] (⟨0, 0, 138, m, .fence (.restricted .mbarInit), false⟩ :: ⟨0, 0, 139, m, .shfl, false⟩ :: ⟨0, 0, 145, (m + 1), .elect, false⟩ :: ⟨0, 0, 153, (m + 2), .init 192 32, true⟩ :: ⟨0, 0, 155, (m + 2), .init 200 32, true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.fence (pc := 138) h rfl rfl rfl (by omega) nofun ?_
  refine Go.shfl (pc := 139) h rfl rfl rfl (by omega) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 140) (ns := [(wp t), 3]) (w := (ind (¬wp t = 3))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.past (pc := 141) h rfl rfl rfl (ind_zero (not_not_intro hw)) ?_
  refine Go.alu (pc := 142) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 143) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 144) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect0 (pc := 145) h rfl rfl rfl (by omega) rfl ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.past (pc := 146) h rfl rfl rfl (ind_zero hl) ?_
  refine Go.alu (pc := 147) (ns := [(el t)]) (w := (el t)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 148) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 149) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (23, x23), (24, x24), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (31, x31), (49, x49)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_e11 (h : Setup k d) {x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x23 x24 x25 x26 x27 x28 x29 x31 x49 : Nat} (hw : wp t = 3) (hl : ln t = el t)
    (cont : Go k d t a n 156 (m + 2) 0 { q with fl := decide (ln t = el t) } [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (23, x23), (24, x24), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (31, x31), (49, x49)] F) :
    Go k d t a (n + 18) 138 m 0 q [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (23, x23), (24, x24), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (31, x31), (49, x49)] (⟨0, 0, 138, m, .fence (.restricted .mbarInit), false⟩ :: ⟨0, 0, 139, m, .shfl, false⟩ :: ⟨0, 0, 145, (m + 1), .elect, false⟩ :: ⟨0, 0, 153, (m + 2), .init 192 32, true⟩ :: ⟨0, 0, 155, (m + 2), .init 200 32, true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.fence (pc := 138) h rfl rfl rfl (by omega) nofun ?_
  refine Go.shfl (pc := 139) h rfl rfl rfl (by omega) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 140) (ns := [(wp t), 3]) (w := (ind (¬wp t = 3))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.past (pc := 141) h rfl rfl rfl (ind_zero (not_not_intro hw)) ?_
  refine Go.alu (pc := 142) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 143) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 144) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect0 (pc := 145) h rfl rfl rfl (by omega) rfl ?_
  refine Go.aluYes (pc := 146) (ns := [1]) (v := 1) h rfl rfl rfl rfl rfl rfl rfl (ind_ne.2 hl) ?_
  refine Go.alu (pc := 147) (ns := [(el t)]) (w := (el t)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 148) (ns := [1, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 149) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 150) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 151) (ns := [(adr (rk k t.1) 0), 192]) (w := (adr (rk k t.1) 192)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 152) (ns := [32]) (w := 32) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.init (pc := 153) (o := 192) (cnt := 32) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 154) (ns := [(adr (rk k t.1) 0), 200]) (w := (adr (rk k t.1) 200)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 155) (o := 200) (cnt := 32) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.sel (b' := [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (23, x23), (24, x24), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (31, x31), (49, x49)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_f0 (h : Setup k d) {x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x23 x24 x25 x26 x27 x28 x29 x31 x49 : Nat} (hw : ¬wp t = 4)
    (cont : Go k d t a n 180 (m + 1) 0 q [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (23, x23), (24, x24), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (31, x31), (49, x49), (127, (ln t))] F) :
    Go k d t a (n + 5) 156 m 0 q [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (23, x23), (24, x24), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (31, x31), (49, x49)] (⟨0, 0, 156, m, .fence (.restricted .mbarInit), false⟩ :: ⟨0, 0, 158, m, .shfl, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.fence (pc := 156) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 157) (ns := [t.2.val, 31]) (w := (ln t)) h rfl rfl rfl rfl rfl ((a_low (k := 5) rfl (by decide)).trans rfl) ?_
  refine Go.shfl (pc := 158) h rfl rfl rfl (by omega) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 159) (ns := [(wp t), 4]) (w := (ind (¬wp t = 4))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.taken (pc := 160) h rfl rfl rfl (ind_ne.2 hw) ?_
  refine Go.sel (b' := [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (23, x23), (24, x24), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (31, x31), (49, x49), (127, (ln t))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_f10 (h : Setup k d) {x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x23 x24 x25 x26 x27 x28 x29 x31 x49 : Nat} (hw : wp t = 4) (hl : ¬ln t = el t)
    (cont : Go k d t a n 180 (m + 2) 0 { q with fl := decide (ln t = el t) } [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (23, x23), (24, x24), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (31, x31), (49, x49), (127, (ln t))] F) :
    Go k d t a (n + 17) 156 m 0 q [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (23, x23), (24, x24), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (31, x31), (49, x49)] (⟨0, 0, 156, m, .fence (.restricted .mbarInit), false⟩ :: ⟨0, 0, 158, m, .shfl, false⟩ :: ⟨0, 0, 164, (m + 1), .elect, false⟩ :: ⟨0, 0, 172, (m + 2), .init (ansAt 0) 1, true⟩ :: ⟨0, 0, 175, (m + 2), .init (backAt 0) 928, true⟩ :: ⟨0, 0, 177, (m + 2), .init (ansAt 1) 1, true⟩ :: ⟨0, 0, 179, (m + 2), .init (backAt 1) 928, true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.fence (pc := 156) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 157) (ns := [t.2.val, 31]) (w := (ln t)) h rfl rfl rfl rfl rfl ((a_low (k := 5) rfl (by decide)).trans rfl) ?_
  refine Go.shfl (pc := 158) h rfl rfl rfl (by omega) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 159) (ns := [(wp t), 4]) (w := (ind (¬wp t = 4))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.past (pc := 160) h rfl rfl rfl (ind_zero (not_not_intro hw)) ?_
  refine Go.alu (pc := 161) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 162) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 163) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect0 (pc := 164) h rfl rfl rfl (by omega) rfl ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.past (pc := 165) h rfl rfl rfl (ind_zero hl) ?_
  refine Go.alu (pc := 166) (ns := [(el t)]) (w := (el t)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 167) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 168) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (23, x23), (24, x24), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (31, x31), (49, x49), (127, (ln t))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_f11 (h : Setup k d) {x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x23 x24 x25 x26 x27 x28 x29 x31 x49 : Nat} (hw : wp t = 4) (hl : ln t = el t)
    (cont : Go k d t a n 180 (m + 2) 0 { q with fl := decide (ln t = el t) } [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (23, x23), (24, x24), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (31, x31), (49, x49), (127, (ln t))] F) :
    Go k d t a (n + 24) 156 m 0 q [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (23, x23), (24, x24), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (31, x31), (49, x49)] (⟨0, 0, 156, m, .fence (.restricted .mbarInit), false⟩ :: ⟨0, 0, 158, m, .shfl, false⟩ :: ⟨0, 0, 164, (m + 1), .elect, false⟩ :: ⟨0, 0, 172, (m + 2), .init (ansAt 0) 1, true⟩ :: ⟨0, 0, 175, (m + 2), .init (backAt 0) 928, true⟩ :: ⟨0, 0, 177, (m + 2), .init (ansAt 1) 1, true⟩ :: ⟨0, 0, 179, (m + 2), .init (backAt 1) 928, true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.fence (pc := 156) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 157) (ns := [t.2.val, 31]) (w := (ln t)) h rfl rfl rfl rfl rfl ((a_low (k := 5) rfl (by decide)).trans rfl) ?_
  refine Go.shfl (pc := 158) h rfl rfl rfl (by omega) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 159) (ns := [(wp t), 4]) (w := (ind (¬wp t = 4))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.past (pc := 160) h rfl rfl rfl (ind_zero (not_not_intro hw)) ?_
  refine Go.alu (pc := 161) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 162) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 163) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect0 (pc := 164) h rfl rfl rfl (by omega) rfl ?_
  refine Go.aluYes (pc := 165) (ns := [1]) (v := 1) h rfl rfl rfl rfl rfl rfl rfl (ind_ne.2 hl) ?_
  refine Go.alu (pc := 166) (ns := [(el t)]) (w := (el t)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 167) (ns := [1, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 168) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 169) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 170) (ns := [(adr (rk k t.1) 0), 208]) (w := (adr (rk k t.1) 208)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 171) (ns := [1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.init (pc := 172) (o := 208) (cnt := 1) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 173) (ns := [(adr (rk k t.1) 0), 224]) (w := (adr (rk k t.1) 224)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 174) (ns := [928]) (w := 928) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.init (pc := 175) (o := 224) (cnt := 928) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 176) (ns := [(adr (rk k t.1) 0), 216]) (w := (adr (rk k t.1) 216)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 177) (o := 216) (cnt := 1) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 178) (ns := [(adr (rk k t.1) 0), 232]) (w := (adr (rk k t.1) 232)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 179) (o := 232) (cnt := 928) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.sel (b' := [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (23, x23), (24, x24), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (31, x31), (49, x49), (127, (ln t))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_g0 (h : Setup k d) {x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x23 x24 x25 x26 x27 x28 x29 x31 x49 x127 : Nat} (hw : ¬wp t = 5)
    (cont : Go k d t a n 212 (m + 1) 0 q [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (23, x23), (24, x24), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (31, x31), (49, x49), (127, x127)] F) :
    Go k d t a (n + 5) 180 m 0 q [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (23, x23), (24, x24), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (31, x31), (49, x49), (127, x127)] (⟨0, 0, 180, m, .fence (.restricted .mbarInit), false⟩ :: ⟨0, 0, 182, m, .shfl, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.fence (pc := 180) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 181) (ns := [(rk k t.1)]) (w := (rk k t.1)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.shfl (pc := 182) h rfl rfl rfl (by omega) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 183) (ns := [(wp t), 5]) (w := (ind (¬wp t = 5))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.taken (pc := 184) h rfl rfl rfl (ind_ne.2 hw) ?_
  refine Go.sel (b' := [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (23, x23), (24, x24), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (31, x31), (49, x49), (127, x127)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_g10 (h : Setup k d) {x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x23 x24 x25 x26 x27 x28 x29 x31 x49 x127 : Nat} (hw : wp t = 5) (hl : ¬ln t = el t)
    (cont : Go k d t a n 212 (m + 2) 0 { q with fl := decide (ln t = el t) } [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (23, x23), (24, x24), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (31, x31), (49, x49), (127, x127)] F) :
    Go k d t a (n + 21) 180 m 0 q [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (23, x23), (24, x24), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (31, x31), (49, x49), (127, x127)] (⟨0, 0, 180, m, .fence (.restricted .mbarInit), false⟩ :: ⟨0, 0, 182, m, .shfl, false⟩ :: ⟨0, 0, 188, (m + 1), .elect, false⟩ :: ⟨0, 0, 196, (m + 2), .init (tfullAt 0) 1, true⟩ :: ⟨0, 0, 199, (m + 2), .init (temptyAt 0) 256, true⟩ :: ⟨0, 0, 201, (m + 2), .init (tfullAt 1) 1, true⟩ :: ⟨0, 0, 203, (m + 2), .init (temptyAt 1) 256, true⟩ :: ⟨0, 0, 205, (m + 2), .init (tfullAt 2) 1, true⟩ :: ⟨0, 0, 207, (m + 2), .init (temptyAt 2) 256, true⟩ :: ⟨0, 0, 209, (m + 2), .init (tfullAt 3) 1, true⟩ :: ⟨0, 0, 211, (m + 2), .init (temptyAt 3) 256, true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.fence (pc := 180) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 181) (ns := [(rk k t.1)]) (w := (rk k t.1)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.shfl (pc := 182) h rfl rfl rfl (by omega) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 183) (ns := [(wp t), 5]) (w := (ind (¬wp t = 5))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.past (pc := 184) h rfl rfl rfl (ind_zero (not_not_intro hw)) ?_
  refine Go.alu (pc := 185) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 186) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 187) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect0 (pc := 188) h rfl rfl rfl (by omega) rfl ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.past (pc := 189) h rfl rfl rfl (ind_zero hl) ?_
  refine Go.alu (pc := 190) (ns := [(el t)]) (w := (el t)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 191) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 192) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (23, x23), (24, x24), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (31, x31), (49, x49), (127, x127)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_g11 (h : Setup k d) {x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x23 x24 x25 x26 x27 x28 x29 x31 x49 x127 : Nat} (hw : wp t = 5) (hl : ln t = el t)
    (cont : Go k d t a n 212 (m + 2) 0 { q with fl := decide (ln t = el t) } [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (23, x23), (24, x24), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (31, x31), (49, x49), (127, x127)] F) :
    Go k d t a (n + 32) 180 m 0 q [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (23, x23), (24, x24), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (31, x31), (49, x49), (127, x127)] (⟨0, 0, 180, m, .fence (.restricted .mbarInit), false⟩ :: ⟨0, 0, 182, m, .shfl, false⟩ :: ⟨0, 0, 188, (m + 1), .elect, false⟩ :: ⟨0, 0, 196, (m + 2), .init (tfullAt 0) 1, true⟩ :: ⟨0, 0, 199, (m + 2), .init (temptyAt 0) 256, true⟩ :: ⟨0, 0, 201, (m + 2), .init (tfullAt 1) 1, true⟩ :: ⟨0, 0, 203, (m + 2), .init (temptyAt 1) 256, true⟩ :: ⟨0, 0, 205, (m + 2), .init (tfullAt 2) 1, true⟩ :: ⟨0, 0, 207, (m + 2), .init (temptyAt 2) 256, true⟩ :: ⟨0, 0, 209, (m + 2), .init (tfullAt 3) 1, true⟩ :: ⟨0, 0, 211, (m + 2), .init (temptyAt 3) 256, true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.fence (pc := 180) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 181) (ns := [(rk k t.1)]) (w := (rk k t.1)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.shfl (pc := 182) h rfl rfl rfl (by omega) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 183) (ns := [(wp t), 5]) (w := (ind (¬wp t = 5))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.past (pc := 184) h rfl rfl rfl (ind_zero (not_not_intro hw)) ?_
  refine Go.alu (pc := 185) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 186) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 187) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect0 (pc := 188) h rfl rfl rfl (by omega) rfl ?_
  refine Go.aluYes (pc := 189) (ns := [1]) (v := 1) h rfl rfl rfl rfl rfl rfl rfl (ind_ne.2 hl) ?_
  refine Go.alu (pc := 190) (ns := [(el t)]) (w := (el t)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 191) (ns := [1, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 192) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 193) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 194) (ns := [(adr (rk k t.1) 0), 240]) (w := (adr (rk k t.1) 240)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 195) (ns := [1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.init (pc := 196) (o := 240) (cnt := 1) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 197) (ns := [(adr (rk k t.1) 0), 272]) (w := (adr (rk k t.1) 272)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 198) (ns := [256]) (w := 256) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.init (pc := 199) (o := 272) (cnt := 256) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 200) (ns := [(adr (rk k t.1) 0), 248]) (w := (adr (rk k t.1) 248)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 201) (o := 248) (cnt := 1) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 202) (ns := [(adr (rk k t.1) 0), 280]) (w := (adr (rk k t.1) 280)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 203) (o := 280) (cnt := 256) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.sel (b' := [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (23, x23), (24, x24), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (31, x31), (49, x49), (127, x127), (154, (adr (rk k t.1) 0)), (156, 1), (158, 256)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 204) (ns := [(adr (rk k t.1) 0), 256]) (w := (adr (rk k t.1) 256)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 205) (o := 256) (cnt := 1) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 206) (ns := [(adr (rk k t.1) 0), 288]) (w := (adr (rk k t.1) 288)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 207) (o := 288) (cnt := 256) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 208) (ns := [(adr (rk k t.1) 0), 264]) (w := (adr (rk k t.1) 264)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 209) (o := 264) (cnt := 1) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 210) (ns := [(adr (rk k t.1) 0), 296]) (w := (adr (rk k t.1) 296)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 211) (o := 296) (cnt := 256) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.sel (b' := [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (23, x23), (24, x24), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (31, x31), (49, x49), (127, x127)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_h0 (h : Setup k d) {x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x23 x24 x25 x26 x27 x28 x29 x31 x49 x127 : Nat} (hw : ¬wp t = 3)
    (cont : Go k d t a n 235 (m + 1) 0 q [(2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (16, (wp t)), (23, x23), (24, x24), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (31, x31), (49, x49), (127, x127)] F) :
    Go k d t a (n + 5) 212 m 0 q [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (23, x23), (24, x24), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (31, x31), (49, x49), (127, x127)] (⟨0, 0, 212, m, .fence (.restricted .mbarInit), false⟩ :: ⟨0, 0, 214, m, .shfl, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.fence (pc := 212) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 213) (ns := [(rk k t.1)]) (w := (rk k t.1)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.shfl (pc := 214) h rfl rfl rfl (by omega) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 215) (ns := [(wp t), 3]) (w := (ind (¬wp t = 3))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.taken (pc := 216) h rfl rfl rfl (ind_ne.2 hw) ?_
  refine Go.sel (b' := [(2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (16, (wp t)), (23, x23), (24, x24), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (31, x31), (49, x49), (127, x127)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_h10 (h : Setup k d) {x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x23 x24 x25 x26 x27 x28 x29 x31 x49 x127 : Nat} (hw : wp t = 3) (hl : ¬ln t = el t)
    (cont : Go k d t a n 235 (m + 2) 0 { q with fl := decide (ln t = el t) } [(2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (16, (wp t)), (23, x23), (24, x24), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (31, x31), (49, x49), (127, x127)] F) :
    Go k d t a (n + 17) 212 m 0 q [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (23, x23), (24, x24), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (31, x31), (49, x49), (127, x127)] (⟨0, 0, 212, m, .fence (.restricted .mbarInit), false⟩ :: ⟨0, 0, 214, m, .shfl, false⟩ :: ⟨0, 0, 220, (m + 1), .elect, false⟩ :: ⟨0, 0, 228, (m + 2), .init (goAt 0) 32, true⟩ :: ⟨0, 0, 230, (m + 2), .init (askedAt 0) 32, true⟩ :: ⟨0, 0, 232, (m + 2), .init (goAt 1) 32, true⟩ :: ⟨0, 0, 234, (m + 2), .init (askedAt 1) 32, true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.fence (pc := 212) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 213) (ns := [(rk k t.1)]) (w := (rk k t.1)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.shfl (pc := 214) h rfl rfl rfl (by omega) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 215) (ns := [(wp t), 3]) (w := (ind (¬wp t = 3))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.past (pc := 216) h rfl rfl rfl (ind_zero (not_not_intro hw)) ?_
  refine Go.alu (pc := 217) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 218) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 219) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect0 (pc := 220) h rfl rfl rfl (by omega) rfl ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.past (pc := 221) h rfl rfl rfl (ind_zero hl) ?_
  refine Go.alu (pc := 222) (ns := [(el t)]) (w := (el t)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 223) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 224) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (16, (wp t)), (23, x23), (24, x24), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (31, x31), (49, x49), (127, x127)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_h11 (h : Setup k d) {x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x23 x24 x25 x26 x27 x28 x29 x31 x49 x127 : Nat} (hw : wp t = 3) (hl : ln t = el t)
    (cont : Go k d t a n 235 (m + 2) 0 { q with fl := decide (ln t = el t) } [(2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (16, (wp t)), (23, x23), (24, x24), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (31, x31), (49, x49), (127, x127)] F) :
    Go k d t a (n + 23) 212 m 0 q [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (23, x23), (24, x24), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (31, x31), (49, x49), (127, x127)] (⟨0, 0, 212, m, .fence (.restricted .mbarInit), false⟩ :: ⟨0, 0, 214, m, .shfl, false⟩ :: ⟨0, 0, 220, (m + 1), .elect, false⟩ :: ⟨0, 0, 228, (m + 2), .init (goAt 0) 32, true⟩ :: ⟨0, 0, 230, (m + 2), .init (askedAt 0) 32, true⟩ :: ⟨0, 0, 232, (m + 2), .init (goAt 1) 32, true⟩ :: ⟨0, 0, 234, (m + 2), .init (askedAt 1) 32, true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.fence (pc := 212) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 213) (ns := [(rk k t.1)]) (w := (rk k t.1)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.shfl (pc := 214) h rfl rfl rfl (by omega) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 215) (ns := [(wp t), 3]) (w := (ind (¬wp t = 3))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.past (pc := 216) h rfl rfl rfl (ind_zero (not_not_intro hw)) ?_
  refine Go.alu (pc := 217) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 218) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 219) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect0 (pc := 220) h rfl rfl rfl (by omega) rfl ?_
  refine Go.aluYes (pc := 221) (ns := [1]) (v := 1) h rfl rfl rfl rfl rfl rfl rfl (ind_ne.2 hl) ?_
  refine Go.alu (pc := 222) (ns := [(el t)]) (w := (el t)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 223) (ns := [1, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 224) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 225) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 226) (ns := [(adr (rk k t.1) 0), 304]) (w := (adr (rk k t.1) 304)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 227) (ns := [32]) (w := 32) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.init (pc := 228) (o := 304) (cnt := 32) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 229) (ns := [(adr (rk k t.1) 0), 320]) (w := (adr (rk k t.1) 320)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 230) (o := 320) (cnt := 32) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 231) (ns := [(adr (rk k t.1) 0), 312]) (w := (adr (rk k t.1) 312)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 232) (o := 312) (cnt := 32) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 233) (ns := [(adr (rk k t.1) 0), 328]) (w := (adr (rk k t.1) 328)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 234) (o := 328) (cnt := 32) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.sel (b' := [(2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (16, (wp t)), (23, x23), (24, x24), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (31, x31), (49, x49), (127, x127)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_i00 (h : Setup k d) {x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x23 x24 x25 x26 x27 x28 x29 x49 x127 : Nat} (hw : ¬wp t = 0)
    (cont : Go k d t a n 245 m 0 q [(2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, x23), (24, x24), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (49, x49), (127, x127), (186, (ind (wp t = 2)))] F) :
    Go k d t a (n + 6) 235 m 0 q [(2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, x23), (24, x24), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (31, 1), (49, x49), (127, x127)] (⟨0, 0, 236, m, .fence (.restricted .mbarInit), false⟩ :: ⟨0, 0, 244, m, .fence (.restricted .mbarInit), false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.alu (pc := 235) (ns := [(wp t), 0]) (w := (ind (¬wp t = 0))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.fence (pc := 236) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 237) (ns := [(ind (¬wp t = 0)), 1]) (w := 1) h rfl rfl rfl rfl rfl indOr1 ?_
  refine Go.taken (pc := 238) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 243) (ns := [(wp t), 2]) (w := (ind (wp t = 2))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.fence (pc := 244) h rfl rfl rfl (by omega) nofun ?_
  refine Go.sel (b' := [(2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, x23), (24, x24), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (49, x49), (127, x127), (186, (ind (wp t = 2)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_i01 (h : Setup k d) {x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x23 x24 x25 x26 x27 x28 x29 x49 x127 : Nat} (hw : ¬wp t = 0)
    (cont : Go k d t a n 245 m 0 q [(2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, x23), (24, x24), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (49, x49), (127, x127), (186, (ind (wp t = 2)))] F) :
    Go k d t a (n + 6) 235 m 0 q [(2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, x23), (24, x24), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (31, 0), (49, x49), (127, x127)] (⟨0, 0, 236, m, .fence (.restricted .mbarInit), false⟩ :: ⟨0, 0, 244, m, .fence (.restricted .mbarInit), false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.alu (pc := 235) (ns := [(wp t), 0]) (w := (ind (¬wp t = 0))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.fence (pc := 236) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 237) (ns := [(ind (¬wp t = 0)), 0]) (w := (ind (¬wp t = 0))) h rfl rfl rfl rfl rfl indOr0 ?_
  refine Go.taken (pc := 238) h rfl rfl rfl (ind_ne.2 hw) ?_
  refine Go.alu (pc := 243) (ns := [(wp t), 2]) (w := (ind (wp t = 2))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.fence (pc := 244) h rfl rfl rfl (by omega) nofun ?_
  refine Go.sel (b' := [(2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, x23), (24, x24), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (49, x49), (127, x127), (186, (ind (wp t = 2)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_i10 (h : Setup k d) {x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x23 x24 x25 x26 x27 x28 x29 x49 x127 : Nat} (hw : wp t = 0)
    (cont : Go k d t a n 245 m 0 q [(2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, x23), (24, x24), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (49, x49), (127, x127), (186, (ind (wp t = 2)))] F) :
    Go k d t a (n + 6) 235 m 0 q [(2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, x23), (24, x24), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (31, 1), (49, x49), (127, x127)] (⟨0, 0, 236, m, .fence (.restricted .mbarInit), false⟩ :: ⟨0, 0, 244, m, .fence (.restricted .mbarInit), false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.alu (pc := 235) (ns := [(wp t), 0]) (w := (ind (¬wp t = 0))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.fence (pc := 236) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 237) (ns := [(ind (¬wp t = 0)), 1]) (w := 1) h rfl rfl rfl rfl rfl indOr1 ?_
  refine Go.taken (pc := 238) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 243) (ns := [(wp t), 2]) (w := (ind (wp t = 2))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.fence (pc := 244) h rfl rfl rfl (by omega) nofun ?_
  refine Go.sel (b' := [(2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, x23), (24, x24), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (49, x49), (127, x127), (186, (ind (wp t = 2)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_i11 (h : Setup k d) {x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x23 x24 x25 x26 x27 x28 x29 x49 x127 : Nat} (hw : wp t = 0)
    (cont : Go k d t a n 245 m 0 q [(2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, x23), (24, x24), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (49, x49), (127, x127), (186, (ind (wp t = 2)))] F) :
    Go k d t a (n + 10) 235 m 0 q [(2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, x23), (24, x24), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (31, 0), (49, x49), (127, x127)] (⟨0, 0, 236, m, .fence (.restricted .mbarInit), false⟩ :: ⟨0, 0, 242, m, .init doneAt 32, false⟩ :: ⟨0, 0, 244, m, .fence (.restricted .mbarInit), false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.alu (pc := 235) (ns := [(wp t), 0]) (w := (ind (¬wp t = 0))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.fence (pc := 236) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 237) (ns := [(ind (¬wp t = 0)), 0]) (w := (ind (¬wp t = 0))) h rfl rfl rfl rfl rfl indOr0 ?_
  refine Go.past (pc := 238) h rfl rfl rfl (ind_zero (not_not_intro hw)) ?_
  refine Go.alu (pc := 239) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 240) (ns := [(adr (rk k t.1) 0), 336]) (w := (adr (rk k t.1) 336)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 241) (ns := [32]) (w := 32) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.init (pc := 242) (o := 336) (cnt := 32) h rfl rfl rfl (by omega) nofun (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 243) (ns := [(wp t), 2]) (w := (ind (wp t = 2))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.fence (pc := 244) h rfl rfl rfl (by omega) nofun ?_
  refine Go.sel (b' := [(2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, x23), (24, x24), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (49, x49), (127, x127), (186, (ind (wp t = 2)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_j00 (h : Setup k d) {x6 x7 x8 x9 x10 x11 x12 x13 x14 x26 x27 x28 x29 x49 x127 : Nat} (hw : wp t ≠ 2) (hr : rk k t.1 = 0) (hx : cx k t.1 % 2 = 0) (hy : cy k t.1 % 2 = 0)
    (cont : Go k d t a n 269 (m + 1) 1 q [(6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (26, x26), (27, x27), (28, x28), (29, x29), (49, x49), (127, x127), (187, (cx k t.1)), (189, ((8192 * ((rk k t.1) / 2)))), (191, 5), (192, (cx k t.1 % 2)), (193, (cy k t.1 % 2)), (195, 15)] F) :
    Go k d t a (n + 24) 245 m 0 q [(2, (cx k t.1)), (3, (cx k t.1 % 2)), (4, (cy k t.1 % 2)), (5, 0), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (26, x26), (27, x27), (28, x28), (29, x29), (49, x49), (127, x127), (186, (ind (wp t = 2)))] (⟨0, 0, 245, m, .clu true, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.cluArr (pc := 245) h rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 246) (ns := [(cx k t.1)]) (w := (cx k t.1)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 247) (ns := [(rk k t.1), 12]) (w := (4096 * (rk k t.1))) h rfl rfl rfl rfl rfl ((a_shl (P := 4096) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 248) (ns := [(4096 * (rk k t.1)), 8192]) (w := ((8192 * ((rk k t.1) / 2)))) h rfl rfl rfl rfl rfl ((a_bit (k := 13) rfl (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 249) (ns := [5]) (w := 5) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 250) (ns := [5, ((rk k t.1) % 2)]) (w := 5) h rfl rfl rfl rfl rfl (by rw [hr]; rfl) ?_
  refine Go.alu (pc := 251) (ns := [(cx k t.1 % 2)]) (w := (cx k t.1 % 2)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 252) (ns := [(cy k t.1 % 2)]) (w := (cy k t.1 % 2)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 253) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 254) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 255) h rfl rfl rfl (ind_zero hw) ?_
  refine Go.alu (pc := 256) (ns := [(cx k t.1 % 2), 1]) (w := 0) h rfl rfl rfl rfl rfl ((a_gtu ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 257) (ns := [(cy k t.1 % 2), 0]) (w := 0) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 258) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 259) (ns := [0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 260) (ns := [1, 0, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 261) (ns := [(cy k t.1 % 2), 1]) (w := 1) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.alu (pc := 262) (ns := [0, 1]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 263) (ns := [0, 4, 0]) (w := 4) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 264) (ns := [4, 1]) (w := 5) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 265) (ns := [0, 2, 0]) (w := 2) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 266) (ns := [2, 5]) (w := 7) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 267) (ns := [0, 8, 0]) (w := 8) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 268) (ns := [8, 7]) (w := 15) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (26, x26), (27, x27), (28, x28), (29, x29), (49, x49), (127, x127), (187, (cx k t.1)), (189, ((8192 * ((rk k t.1) / 2)))), (191, 5), (192, (cx k t.1 % 2)), (193, (cy k t.1 % 2)), (195, 15)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_j01 (h : Setup k d) {x6 x7 x8 x9 x10 x11 x12 x13 x14 x26 x27 x28 x29 x49 x127 : Nat} (hw : wp t ≠ 2) (hr : rk k t.1 = 1) (hx : cx k t.1 % 2 = 1) (hy : cy k t.1 % 2 = 0)
    (cont : Go k d t a n 269 (m + 1) 1 q [(6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (26, x26), (27, x27), (28, x28), (29, x29), (49, x49), (127, x127), (187, (cx k t.1)), (189, ((8192 * ((rk k t.1) / 2)))), (191, 10), (192, (cx k t.1 % 2)), (193, (cy k t.1 % 2)), (195, 15)] F) :
    Go k d t a (n + 24) 245 m 0 q [(2, (cx k t.1)), (3, (cx k t.1 % 2)), (4, (cy k t.1 % 2)), (5, 0), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (26, x26), (27, x27), (28, x28), (29, x29), (49, x49), (127, x127), (186, (ind (wp t = 2)))] (⟨0, 0, 245, m, .clu true, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.cluArr (pc := 245) h rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 246) (ns := [(cx k t.1)]) (w := (cx k t.1)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 247) (ns := [(rk k t.1), 12]) (w := (4096 * (rk k t.1))) h rfl rfl rfl rfl rfl ((a_shl (P := 4096) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 248) (ns := [(4096 * (rk k t.1)), 8192]) (w := ((8192 * ((rk k t.1) / 2)))) h rfl rfl rfl rfl rfl ((a_bit (k := 13) rfl (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 249) (ns := [5]) (w := 5) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 250) (ns := [5, ((rk k t.1) % 2)]) (w := 10) h rfl rfl rfl rfl rfl (by rw [hr]; rfl) ?_
  refine Go.alu (pc := 251) (ns := [(cx k t.1 % 2)]) (w := (cx k t.1 % 2)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 252) (ns := [(cy k t.1 % 2)]) (w := (cy k t.1 % 2)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 253) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 254) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 255) h rfl rfl rfl (ind_zero hw) ?_
  refine Go.alu (pc := 256) (ns := [(cx k t.1 % 2), 1]) (w := 0) h rfl rfl rfl rfl rfl ((a_gtu ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 257) (ns := [(cy k t.1 % 2), 0]) (w := 0) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 258) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 259) (ns := [0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 260) (ns := [1, 0, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 261) (ns := [(cy k t.1 % 2), 1]) (w := 1) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.alu (pc := 262) (ns := [0, 1]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 263) (ns := [0, 4, 0]) (w := 4) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 264) (ns := [4, 1]) (w := 5) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 265) (ns := [0, 2, 0]) (w := 2) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 266) (ns := [2, 5]) (w := 7) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 267) (ns := [0, 8, 0]) (w := 8) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 268) (ns := [8, 7]) (w := 15) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (26, x26), (27, x27), (28, x28), (29, x29), (49, x49), (127, x127), (187, (cx k t.1)), (189, ((8192 * ((rk k t.1) / 2)))), (191, 10), (192, (cx k t.1 % 2)), (193, (cy k t.1 % 2)), (195, 15)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_j02 (h : Setup k d) {x6 x7 x8 x9 x10 x11 x12 x13 x14 x26 x27 x28 x29 x49 x127 : Nat} (hw : wp t ≠ 2) (hr : rk k t.1 = 2) (hx : cx k t.1 % 2 = 0) (hy : cy k t.1 % 2 = 1)
    (cont : Go k d t a n 269 (m + 1) 1 q [(6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (26, x26), (27, x27), (28, x28), (29, x29), (49, x49), (127, x127), (187, (cx k t.1)), (189, ((8192 * ((rk k t.1) / 2)))), (191, 5), (192, (cx k t.1 % 2)), (193, (cy k t.1 % 2)), (195, 15)] F) :
    Go k d t a (n + 24) 245 m 0 q [(2, (cx k t.1)), (3, (cx k t.1 % 2)), (4, (cy k t.1 % 2)), (5, 0), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (26, x26), (27, x27), (28, x28), (29, x29), (49, x49), (127, x127), (186, (ind (wp t = 2)))] (⟨0, 0, 245, m, .clu true, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.cluArr (pc := 245) h rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 246) (ns := [(cx k t.1)]) (w := (cx k t.1)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 247) (ns := [(rk k t.1), 12]) (w := (4096 * (rk k t.1))) h rfl rfl rfl rfl rfl ((a_shl (P := 4096) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 248) (ns := [(4096 * (rk k t.1)), 8192]) (w := ((8192 * ((rk k t.1) / 2)))) h rfl rfl rfl rfl rfl ((a_bit (k := 13) rfl (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 249) (ns := [5]) (w := 5) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 250) (ns := [5, ((rk k t.1) % 2)]) (w := 5) h rfl rfl rfl rfl rfl (by rw [hr]; rfl) ?_
  refine Go.alu (pc := 251) (ns := [(cx k t.1 % 2)]) (w := (cx k t.1 % 2)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 252) (ns := [(cy k t.1 % 2)]) (w := (cy k t.1 % 2)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 253) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 254) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 255) h rfl rfl rfl (ind_zero hw) ?_
  refine Go.alu (pc := 256) (ns := [(cx k t.1 % 2), 1]) (w := 0) h rfl rfl rfl rfl rfl ((a_gtu ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 257) (ns := [(cy k t.1 % 2), 0]) (w := 1) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.alu (pc := 258) (ns := [0, 1]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 259) (ns := [0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 260) (ns := [1, 0, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 261) (ns := [(cy k t.1 % 2), 1]) (w := 0) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 262) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 263) (ns := [0, 4, 0]) (w := 4) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 264) (ns := [4, 1]) (w := 5) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 265) (ns := [0, 2, 0]) (w := 2) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 266) (ns := [2, 5]) (w := 7) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 267) (ns := [0, 8, 0]) (w := 8) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 268) (ns := [8, 7]) (w := 15) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (26, x26), (27, x27), (28, x28), (29, x29), (49, x49), (127, x127), (187, (cx k t.1)), (189, ((8192 * ((rk k t.1) / 2)))), (191, 5), (192, (cx k t.1 % 2)), (193, (cy k t.1 % 2)), (195, 15)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_j03 (h : Setup k d) {x6 x7 x8 x9 x10 x11 x12 x13 x14 x26 x27 x28 x29 x49 x127 : Nat} (hw : wp t ≠ 2) (hr : rk k t.1 = 3) (hx : cx k t.1 % 2 = 1) (hy : cy k t.1 % 2 = 1)
    (cont : Go k d t a n 269 (m + 1) 1 q [(6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (26, x26), (27, x27), (28, x28), (29, x29), (49, x49), (127, x127), (187, (cx k t.1)), (189, ((8192 * ((rk k t.1) / 2)))), (191, 10), (192, (cx k t.1 % 2)), (193, (cy k t.1 % 2)), (195, 15)] F) :
    Go k d t a (n + 24) 245 m 0 q [(2, (cx k t.1)), (3, (cx k t.1 % 2)), (4, (cy k t.1 % 2)), (5, 0), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (26, x26), (27, x27), (28, x28), (29, x29), (49, x49), (127, x127), (186, (ind (wp t = 2)))] (⟨0, 0, 245, m, .clu true, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.cluArr (pc := 245) h rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 246) (ns := [(cx k t.1)]) (w := (cx k t.1)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 247) (ns := [(rk k t.1), 12]) (w := (4096 * (rk k t.1))) h rfl rfl rfl rfl rfl ((a_shl (P := 4096) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 248) (ns := [(4096 * (rk k t.1)), 8192]) (w := ((8192 * ((rk k t.1) / 2)))) h rfl rfl rfl rfl rfl ((a_bit (k := 13) rfl (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 249) (ns := [5]) (w := 5) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 250) (ns := [5, ((rk k t.1) % 2)]) (w := 10) h rfl rfl rfl rfl rfl (by rw [hr]; rfl) ?_
  refine Go.alu (pc := 251) (ns := [(cx k t.1 % 2)]) (w := (cx k t.1 % 2)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 252) (ns := [(cy k t.1 % 2)]) (w := (cy k t.1 % 2)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 253) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 254) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 255) h rfl rfl rfl (ind_zero hw) ?_
  refine Go.alu (pc := 256) (ns := [(cx k t.1 % 2), 1]) (w := 0) h rfl rfl rfl rfl rfl ((a_gtu ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 257) (ns := [(cy k t.1 % 2), 0]) (w := 1) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.alu (pc := 258) (ns := [0, 1]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 259) (ns := [0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 260) (ns := [1, 0, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 261) (ns := [(cy k t.1 % 2), 1]) (w := 0) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 262) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 263) (ns := [0, 4, 0]) (w := 4) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 264) (ns := [4, 1]) (w := 5) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 265) (ns := [0, 2, 0]) (w := 2) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 266) (ns := [2, 5]) (w := 7) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 267) (ns := [0, 8, 0]) (w := 8) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 268) (ns := [8, 7]) (w := 15) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (26, x26), (27, x27), (28, x28), (29, x29), (49, x49), (127, x127), (187, (cx k t.1)), (189, ((8192 * ((rk k t.1) / 2)))), (191, 10), (192, (cx k t.1 % 2)), (193, (cy k t.1 % 2)), (195, 15)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_j10 (h : Setup k d) {x6 x7 x8 x9 x10 x11 x12 x13 x14 x26 x27 x28 x29 x49 x127 : Nat} (hw : wp t = 2) (hr : rk k t.1 = 0) (hx : cx k t.1 % 2 = 0) (hy : cy k t.1 % 2 = 0)
    (cont : Go k d t a n 269 (m + 1) 1 q [(6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (26, x26), (27, x27), (28, x28), (29, x29), (49, x49), (127, x127), (187, (cx k t.1)), (189, ((8192 * ((rk k t.1) / 2)))), (191, 5), (192, (cx k t.1 % 2)), (193, (cy k t.1 % 2)), (195, 0)] F) :
    Go k d t a (n + 11) 245 m 0 q [(2, (cx k t.1)), (3, (cx k t.1 % 2)), (4, (cy k t.1 % 2)), (5, 0), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (26, x26), (27, x27), (28, x28), (29, x29), (49, x49), (127, x127), (186, (ind (wp t = 2)))] (⟨0, 0, 245, m, .clu true, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.cluArr (pc := 245) h rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 246) (ns := [(cx k t.1)]) (w := (cx k t.1)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 247) (ns := [(rk k t.1), 12]) (w := (4096 * (rk k t.1))) h rfl rfl rfl rfl rfl ((a_shl (P := 4096) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 248) (ns := [(4096 * (rk k t.1)), 8192]) (w := ((8192 * ((rk k t.1) / 2)))) h rfl rfl rfl rfl rfl ((a_bit (k := 13) rfl (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 249) (ns := [5]) (w := 5) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 250) (ns := [5, ((rk k t.1) % 2)]) (w := 5) h rfl rfl rfl rfl rfl (by rw [hr]; rfl) ?_
  refine Go.alu (pc := 251) (ns := [(cx k t.1 % 2)]) (w := (cx k t.1 % 2)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 252) (ns := [(cy k t.1 % 2)]) (w := (cy k t.1 % 2)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 253) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 254) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 255) h rfl rfl rfl (ind_ne.2 hw) ?_
  refine Go.sel (b' := [(6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (26, x26), (27, x27), (28, x28), (29, x29), (49, x49), (127, x127), (187, (cx k t.1)), (189, ((8192 * ((rk k t.1) / 2)))), (191, 5), (192, (cx k t.1 % 2)), (193, (cy k t.1 % 2)), (195, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_j11 (h : Setup k d) {x6 x7 x8 x9 x10 x11 x12 x13 x14 x26 x27 x28 x29 x49 x127 : Nat} (hw : wp t = 2) (hr : rk k t.1 = 1) (hx : cx k t.1 % 2 = 1) (hy : cy k t.1 % 2 = 0)
    (cont : Go k d t a n 269 (m + 1) 1 q [(6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (26, x26), (27, x27), (28, x28), (29, x29), (49, x49), (127, x127), (187, (cx k t.1)), (189, ((8192 * ((rk k t.1) / 2)))), (191, 10), (192, (cx k t.1 % 2)), (193, (cy k t.1 % 2)), (195, 0)] F) :
    Go k d t a (n + 11) 245 m 0 q [(2, (cx k t.1)), (3, (cx k t.1 % 2)), (4, (cy k t.1 % 2)), (5, 0), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (26, x26), (27, x27), (28, x28), (29, x29), (49, x49), (127, x127), (186, (ind (wp t = 2)))] (⟨0, 0, 245, m, .clu true, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.cluArr (pc := 245) h rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 246) (ns := [(cx k t.1)]) (w := (cx k t.1)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 247) (ns := [(rk k t.1), 12]) (w := (4096 * (rk k t.1))) h rfl rfl rfl rfl rfl ((a_shl (P := 4096) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 248) (ns := [(4096 * (rk k t.1)), 8192]) (w := ((8192 * ((rk k t.1) / 2)))) h rfl rfl rfl rfl rfl ((a_bit (k := 13) rfl (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 249) (ns := [5]) (w := 5) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 250) (ns := [5, ((rk k t.1) % 2)]) (w := 10) h rfl rfl rfl rfl rfl (by rw [hr]; rfl) ?_
  refine Go.alu (pc := 251) (ns := [(cx k t.1 % 2)]) (w := (cx k t.1 % 2)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 252) (ns := [(cy k t.1 % 2)]) (w := (cy k t.1 % 2)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 253) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 254) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 255) h rfl rfl rfl (ind_ne.2 hw) ?_
  refine Go.sel (b' := [(6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (26, x26), (27, x27), (28, x28), (29, x29), (49, x49), (127, x127), (187, (cx k t.1)), (189, ((8192 * ((rk k t.1) / 2)))), (191, 10), (192, (cx k t.1 % 2)), (193, (cy k t.1 % 2)), (195, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_j12 (h : Setup k d) {x6 x7 x8 x9 x10 x11 x12 x13 x14 x26 x27 x28 x29 x49 x127 : Nat} (hw : wp t = 2) (hr : rk k t.1 = 2) (hx : cx k t.1 % 2 = 0) (hy : cy k t.1 % 2 = 1)
    (cont : Go k d t a n 269 (m + 1) 1 q [(6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (26, x26), (27, x27), (28, x28), (29, x29), (49, x49), (127, x127), (187, (cx k t.1)), (189, ((8192 * ((rk k t.1) / 2)))), (191, 5), (192, (cx k t.1 % 2)), (193, (cy k t.1 % 2)), (195, 0)] F) :
    Go k d t a (n + 11) 245 m 0 q [(2, (cx k t.1)), (3, (cx k t.1 % 2)), (4, (cy k t.1 % 2)), (5, 0), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (26, x26), (27, x27), (28, x28), (29, x29), (49, x49), (127, x127), (186, (ind (wp t = 2)))] (⟨0, 0, 245, m, .clu true, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.cluArr (pc := 245) h rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 246) (ns := [(cx k t.1)]) (w := (cx k t.1)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 247) (ns := [(rk k t.1), 12]) (w := (4096 * (rk k t.1))) h rfl rfl rfl rfl rfl ((a_shl (P := 4096) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 248) (ns := [(4096 * (rk k t.1)), 8192]) (w := ((8192 * ((rk k t.1) / 2)))) h rfl rfl rfl rfl rfl ((a_bit (k := 13) rfl (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 249) (ns := [5]) (w := 5) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 250) (ns := [5, ((rk k t.1) % 2)]) (w := 5) h rfl rfl rfl rfl rfl (by rw [hr]; rfl) ?_
  refine Go.alu (pc := 251) (ns := [(cx k t.1 % 2)]) (w := (cx k t.1 % 2)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 252) (ns := [(cy k t.1 % 2)]) (w := (cy k t.1 % 2)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 253) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 254) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 255) h rfl rfl rfl (ind_ne.2 hw) ?_
  refine Go.sel (b' := [(6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (26, x26), (27, x27), (28, x28), (29, x29), (49, x49), (127, x127), (187, (cx k t.1)), (189, ((8192 * ((rk k t.1) / 2)))), (191, 5), (192, (cx k t.1 % 2)), (193, (cy k t.1 % 2)), (195, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_j13 (h : Setup k d) {x6 x7 x8 x9 x10 x11 x12 x13 x14 x26 x27 x28 x29 x49 x127 : Nat} (hw : wp t = 2) (hr : rk k t.1 = 3) (hx : cx k t.1 % 2 = 1) (hy : cy k t.1 % 2 = 1)
    (cont : Go k d t a n 269 (m + 1) 1 q [(6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (26, x26), (27, x27), (28, x28), (29, x29), (49, x49), (127, x127), (187, (cx k t.1)), (189, ((8192 * ((rk k t.1) / 2)))), (191, 10), (192, (cx k t.1 % 2)), (193, (cy k t.1 % 2)), (195, 0)] F) :
    Go k d t a (n + 11) 245 m 0 q [(2, (cx k t.1)), (3, (cx k t.1 % 2)), (4, (cy k t.1 % 2)), (5, 0), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (26, x26), (27, x27), (28, x28), (29, x29), (49, x49), (127, x127), (186, (ind (wp t = 2)))] (⟨0, 0, 245, m, .clu true, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.cluArr (pc := 245) h rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 246) (ns := [(cx k t.1)]) (w := (cx k t.1)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 247) (ns := [(rk k t.1), 12]) (w := (4096 * (rk k t.1))) h rfl rfl rfl rfl rfl ((a_shl (P := 4096) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 248) (ns := [(4096 * (rk k t.1)), 8192]) (w := ((8192 * ((rk k t.1) / 2)))) h rfl rfl rfl rfl rfl ((a_bit (k := 13) rfl (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 249) (ns := [5]) (w := 5) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 250) (ns := [5, ((rk k t.1) % 2)]) (w := 10) h rfl rfl rfl rfl rfl (by rw [hr]; rfl) ?_
  refine Go.alu (pc := 251) (ns := [(cx k t.1 % 2)]) (w := (cx k t.1 % 2)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 252) (ns := [(cy k t.1 % 2)]) (w := (cy k t.1 % 2)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 253) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 254) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 255) h rfl rfl rfl (ind_ne.2 hw) ?_
  refine Go.sel (b' := [(6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (26, x26), (27, x27), (28, x28), (29, x29), (49, x49), (127, x127), (187, (cx k t.1)), (189, ((8192 * ((rk k t.1) / 2)))), (191, 10), (192, (cx k t.1 % 2)), (193, (cy k t.1 % 2)), (195, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_k1 (h : Setup k d) {x8 x9 x11 x12 x13 x14 x23 x24 x25 x26 x27 x28 x29 x49 x127 x189 x191 x192 x193 x195 : Nat} (ht : turned k)
    (cont : Go k d t a n 346 (m + 1) 2 q [(8, x8), (9, x9), (10, 262144), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, x23), (24, x24), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (49, x49), (127, x127), (187, (cx k t.1)), (189, x189), (191, x191), (192, x192), (193, x193), (195, x195), (208, (across2 k t.1 (fun _ => 0) 0)), (209, 0), (210, 0), (211, 1), (212, (down2 k t.1 (fun _ => 0) 0)), (265, (ind (¬turned k))), (283, (ind (¬wp t = 2)))] F) :
    Go k d t a (n + 27) 269 m 1 q [(6, (cy k t.1)), (7, 0), (8, x8), (9, x9), (10, 262144), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, x23), (24, x24), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (49, x49), (127, x127), (187, (cx k t.1)), (189, x189), (191, x191), (192, x192), (193, x193), (195, x195)] (⟨0, 0, 345, m, .clu false, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have htd := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  have ho : field k 1968 4 = 1 := by rw [h.host.order]; simp [ht]
  have hh := h.half
  obtain ⟨gx, gy, hg, -, -, -, -, h5, h6⟩ := h.grid
  have hpl := h.place t.1.isLt; have h7 := hpl.2.1; have h8 := hpl.2.2.1; rw [hg] at h7 h8; simp only at h7 h8
  refine Go.alu (pc := 269) (ns := [(cy k t.1)]) (w := (cy k t.1)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 270) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.known (pc := 271) (o := 1956) (z := 0) h rfl rfl rfl rfl (by decide) (by decide) h.host.swizzle ?_
  refine Go.alu (pc := 272) (ns := [0, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 273) (ns := [(cx k t.1)]) (w := (cx k t.1)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 274) h rfl rfl rfl (by decide) ?_
  refine Go.known (pc := 325) (o := 1968) (z := (field k 1968 4)) h rfl rfl rfl rfl (by decide) (by decide) rfl ?_
  refine Go.alu (pc := 326) (ns := [(field k 1968 4), 1]) (w := (ind (¬turned k))) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_congr (by simp [ho, ht]))) ?_
  refine Go.past (pc := 327) h rfl rfl rfl (ind_zero (not_not_intro ht)) ?_
  refine Go.known (pc := 328) (o := 1952) (z := 0) h rfl rfl rfl rfl (by decide) (by decide) hh.2.2.2.2.2 ?_
  refine Go.known4 (pc := 329) (o := 1936) (z0 := 2147483648) (z1 := 0) (z2 := 2) (z3 := 2147483648) h rfl rfl rfl rfl (by decide) (by decide) hh.2.1 hh.2.2.1 hh.2.2.2.1 hh.2.2.2.2.1 ?_
  refine Go.known (pc := 330) (o := 1932) (z := 2) h rfl rfl rfl rfl (by decide) (by decide) hh.1 ?_
  refine Go.alu (pc := 331) (ns := [2, 1]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 332) (ns := [(cx k t.1), 2147483648]) (w := (cx k t.1 / 2)) h rfl rfl rfl rfl rfl (half (by omega)) ?_
  refine Go.alu (pc := 333) (ns := [(cx k t.1 / 2), 0]) (w := (cx k t.1 / 2)) h rfl rfl rfl rfl rfl ((a_shr_div (P := 1) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 334) (ns := [(cx k t.1), (cx k t.1 / 2), 0]) (w := (cx k t.1 / 2)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 335) (ns := [2, 1]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 336) (ns := [(cy k t.1), 2147483648]) (w := (cy k t.1 / 2)) h rfl rfl rfl rfl rfl (half (by omega)) ?_
  refine Go.alu (pc := 337) (ns := [(cy k t.1 / 2), 0]) (w := (cy k t.1 / 2)) h rfl rfl rfl rfl rfl ((a_shr_div (P := 1) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 338) (ns := [(cy k t.1), (cy k t.1 / 2), 0]) (w := (cy k t.1 / 2)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 339) (ns := [(cy k t.1 / 2), (cx k t.1 / 2)]) (w := (ofInt 32 ((cy k t.1 / 2 : Nat) - (cx k t.1 / 2 : Nat) : Int))) h rfl rfl rfl rfl rfl (a_sub ..) ?_
  refine Go.alu (pc := 340) (ns := [(ofInt 32 ((cy k t.1 / 2 : Nat) - (cx k t.1 / 2 : Nat) : Int)), 2, (cx k t.1)]) (w := (down2 k t.1 (fun _ => 0) 0)) h rfl rfl rfl rfl rfl ((turnd rfl (by omega)).trans (by simp only [down2, corner, ht, ite_true]; omega)) ?_
  refine Go.alu (pc := 341) (ns := [(cx k t.1 / 2), (cy k t.1 / 2)]) (w := (ofInt 32 ((cx k t.1 / 2 : Nat) - (cy k t.1 / 2 : Nat) : Int))) h rfl rfl rfl rfl rfl (a_sub ..) ?_
  refine Go.alu (pc := 342) (ns := [(ofInt 32 ((cx k t.1 / 2 : Nat) - (cy k t.1 / 2 : Nat) : Int)), 2, (cy k t.1)]) (w := (across2 k t.1 (fun _ => 0) 0)) h rfl rfl rfl rfl rfl ((turnd rfl (by omega)).trans (by simp only [across2, corner, ht, ite_true]; omega)) ?_
  refine Go.sel (b' := [(8, x8), (9, x9), (10, 262144), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, x23), (24, x24), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (49, x49), (127, x127), (187, (cx k t.1)), (189, x189), (191, x191), (192, x192), (193, x193), (195, x195), (208, (across2 k t.1 (fun _ => 0) 0)), (209, 0), (210, 0), (211, 1), (212, (down2 k t.1 (fun _ => 0) 0)), (265, (ind (¬turned k)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 343) (ns := [262144, 1952]) (w := 264096) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 344) (ns := [(wp t), 2]) (w := (ind (¬wp t = 2))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.cluWait (pc := 345) h rfl rfl rfl (by omega) ?_
  refine Go.sel (b' := [(8, x8), (9, x9), (10, 262144), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, x23), (24, x24), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (49, x49), (127, x127), (187, (cx k t.1)), (189, x189), (191, x191), (192, x192), (193, x193), (195, x195), (208, (across2 k t.1 (fun _ => 0) 0)), (209, 0), (210, 0), (211, 1), (212, (down2 k t.1 (fun _ => 0) 0)), (265, (ind (¬turned k))), (283, (ind (¬wp t = 2)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_k0 (h : Setup k d) {x8 x9 x11 x12 x13 x14 x23 x24 x25 x26 x27 x28 x29 x49 x127 x189 x191 x192 x193 x195 : Nat} (ht : ¬turned k)
    (cont : Go k d t a n 346 (m + 1) 2 q [(8, x8), (9, x9), (10, 262144), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, x23), (24, x24), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (49, x49), (127, x127), (187, (cx k t.1)), (189, x189), (191, x191), (192, x192), (193, x193), (195, x195), (208, (across2 k t.1 (fun _ => 0) 0)), (209, 0), (210, 0), (211, 1), (212, (down2 k t.1 (fun _ => 0) 0)), (265, (ind (¬turned k))), (283, (ind (¬wp t = 2)))] F) :
    Go k d t a (n + 12) 269 m 1 q [(6, (cy k t.1)), (7, 0), (8, x8), (9, x9), (10, 262144), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, x23), (24, x24), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (49, x49), (127, x127), (187, (cx k t.1)), (189, x189), (191, x191), (192, x192), (193, x193), (195, x195)] (⟨0, 0, 345, m, .clu false, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have htd := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  have ho : field k 1968 4 = 0 := by rw [h.host.order]; simp [ht]
  have hh := h.half
  obtain ⟨gx, gy, hg, -, -, -, -, h5, h6⟩ := h.grid
  have hpl := h.place t.1.isLt; have h7 := hpl.2.1; have h8 := hpl.2.2.1; rw [hg] at h7 h8; simp only at h7 h8
  have e1 : cx k t.1 = down2 k t.1 (fun _ => 0) 0 := (by simp only [down2, corner, ht, ite_false]; omega)
  have e2 : cy k t.1 = across2 k t.1 (fun _ => 0) 0 := (by simp only [across2, corner, ht, ite_false]; omega)
  refine Go.alu (pc := 269) (ns := [(cy k t.1)]) (w := (cy k t.1)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 270) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.known (pc := 271) (o := 1956) (z := 0) h rfl rfl rfl rfl (by decide) (by decide) h.host.swizzle ?_
  refine Go.alu (pc := 272) (ns := [0, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 273) (ns := [(cx k t.1)]) (w := (cx k t.1)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 274) h rfl rfl rfl (by decide) ?_
  refine Go.known (pc := 325) (o := 1968) (z := (field k 1968 4)) h rfl rfl rfl rfl (by decide) (by decide) rfl ?_
  refine Go.alu (pc := 326) (ns := [(field k 1968 4), 1]) (w := (ind (¬turned k))) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_congr (by simp [ho, ht]))) ?_
  refine Go.taken (pc := 327) h rfl rfl rfl (ind_ne.2 ht) ?_
  refine Go.alu (pc := 343) (ns := [262144, 1952]) (w := 264096) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(8, x8), (9, x9), (10, 262144), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, x23), (24, x24), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (49, x49), (127, x127), (187, (cx k t.1)), (189, x189), (191, x191), (192, x192), (193, x193), (195, x195), (208, (across2 k t.1 (fun _ => 0) 0)), (209, 0), (210, 0), (211, 1), (212, (down2 k t.1 (fun _ => 0) 0)), (265, (ind (¬turned k)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, congrArg some e2, rfl, rfl, rfl, congrArg some e1, rfl, trivial⟩ ?_
  refine Go.alu (pc := 344) (ns := [(wp t), 2]) (w := (ind (¬wp t = 2))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.cluWait (pc := 345) h rfl rfl rfl (by omega) ?_
  refine Go.sel (b' := [(8, x8), (9, x9), (10, 262144), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, x23), (24, x24), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (49, x49), (127, x127), (187, (cx k t.1)), (189, x189), (191, x191), (192, x192), (193, x193), (195, x195), (208, (across2 k t.1 (fun _ => 0) 0)), (209, 0), (210, 0), (211, 1), (212, (down2 k t.1 (fun _ => 0) 0)), (265, (ind (¬turned k))), (283, (ind (¬wp t = 2)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

end
end Lachesis.GemmSgl
