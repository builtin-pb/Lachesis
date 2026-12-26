import Kernels.GemmListener.OpenBase

/-! # The opening, line by line

Written by `scripts/opening.py`. -/

namespace Lachesis.GemmListener
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {a : Nat → Nat} {n m : Nat} {q : St} {F : List Entry}

theorem open_a0 (h : Setup k d) (hl : ¬ln t = el t)
    (cont : Go k d t a n 33 (m + 2) 0 { q with fl := decide (ln t = el t) } [(1, (rk k t.1)), (2, (cx k t.1)), (3, (cx k t.1 % 2)), (4, (cy k t.1 % 2)), (5, 0), (6, (cy k t.1)), (7, 0), (8, k.grid.1), (9, k.grid.2.1), (10, 262144), (11, (field k 4 4)), (12, (field k 8 4)), (13, (field k 12 4)), (14, t.2.val), (15, (wp t)), (16, (wp t)), (19, 0), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, (field k 1280 8)), (28, (field k 1288 1)), (30, (field k 1296 8)), (31, (field k 1304 1))] F) :
    Go k d t a (n + 25) 0 m 0 q [(0, t.2.val), (1, (rk k t.1)), (2, (cx k t.1)), (3, (cx k t.1 % 2)), (4, (cy k t.1 % 2)), (5, 0), (6, (cy k t.1)), (7, 0), (8, k.grid.1), (9, k.grid.2.1)] (⟨0, 0, 5, m, .shfl, false⟩ :: ⟨0, 0, 9, (m + 1), .elect, false⟩ :: F) := by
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
  refine Go.alu (pc := 16) (ns := [(field k 1280 8)]) (w := (field k 1280 8)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.param (pc := 17) (o := 1288) h rfl rfl rfl rfl (by decide) (by decide) (by decide) ?_
  refine Go.param (pc := 18) (o := 1296) h rfl rfl rfl rfl (by decide) (by decide) (by decide) ?_
  refine Go.alu (pc := 19) (ns := [(field k 1296 8)]) (w := (field k 1296 8)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.param (pc := 20) (o := 1304) h rfl rfl rfl rfl (by decide) (by decide) (by decide) ?_
  refine Go.alu (pc := 21) (ns := [(wp t), 1]) (w := (ind (¬wp t = 1))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.alu (pc := 22) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 23) (ns := [(ind (¬wp t = 1)), 1]) (w := 1) h rfl rfl rfl rfl rfl indOr1 ?_
  refine Go.sel (b' := [(1, (rk k t.1)), (2, (cx k t.1)), (3, (cx k t.1 % 2)), (4, (cy k t.1 % 2)), (5, 0), (6, (cy k t.1)), (7, 0), (8, k.grid.1), (9, k.grid.2.1), (10, 262144), (11, (field k 4 4)), (12, (field k 8 4)), (13, (field k 12 4)), (14, t.2.val), (15, (wp t)), (16, (wp t)), (19, 0), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, (field k 1280 8)), (28, (field k 1288 1)), (30, (field k 1296 8)), (31, (field k 1304 1)), (34, 1)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.taken (pc := 24) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(1, (rk k t.1)), (2, (cx k t.1)), (3, (cx k t.1 % 2)), (4, (cy k t.1 % 2)), (5, 0), (6, (cy k t.1)), (7, 0), (8, k.grid.1), (9, k.grid.2.1), (10, 262144), (11, (field k 4 4)), (12, (field k 8 4)), (13, (field k 12 4)), (14, t.2.val), (15, (wp t)), (16, (wp t)), (19, 0), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, (field k 1280 8)), (28, (field k 1288 1)), (30, (field k 1296 8)), (31, (field k 1304 1))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_a10 (h : Setup k d) (hl : ln t = el t) (hw : ¬wp t = 1)
    (cont : Go k d t a n 33 (m + 2) 0 { q with fl := decide (ln t = el t) } [(1, (rk k t.1)), (2, (cx k t.1)), (3, (cx k t.1 % 2)), (4, (cy k t.1 % 2)), (5, 0), (6, (cy k t.1)), (7, 0), (8, k.grid.1), (9, k.grid.2.1), (10, 262144), (11, (field k 4 4)), (12, (field k 8 4)), (13, (field k 12 4)), (14, t.2.val), (15, (wp t)), (16, (wp t)), (19, 1), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, (field k 1280 8)), (28, (field k 1288 1)), (30, (field k 1296 8)), (31, (field k 1304 1))] F) :
    Go k d t a (n + 25) 0 m 0 q [(0, t.2.val), (1, (rk k t.1)), (2, (cx k t.1)), (3, (cx k t.1 % 2)), (4, (cy k t.1 % 2)), (5, 0), (6, (cy k t.1)), (7, 0), (8, k.grid.1), (9, k.grid.2.1)] (⟨0, 0, 5, m, .shfl, false⟩ :: ⟨0, 0, 9, (m + 1), .elect, false⟩ :: F) := by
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
  refine Go.alu (pc := 16) (ns := [(field k 1280 8)]) (w := (field k 1280 8)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.param (pc := 17) (o := 1288) h rfl rfl rfl rfl (by decide) (by decide) (by decide) ?_
  refine Go.param (pc := 18) (o := 1296) h rfl rfl rfl rfl (by decide) (by decide) (by decide) ?_
  refine Go.alu (pc := 19) (ns := [(field k 1296 8)]) (w := (field k 1296 8)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.param (pc := 20) (o := 1304) h rfl rfl rfl rfl (by decide) (by decide) (by decide) ?_
  refine Go.alu (pc := 21) (ns := [(wp t), 1]) (w := (ind (¬wp t = 1))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.alu (pc := 22) (ns := [1, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 23) (ns := [(ind (¬wp t = 1)), 0]) (w := (ind (¬wp t = 1))) h rfl rfl rfl rfl rfl indOr0 ?_
  refine Go.sel (b' := [(1, (rk k t.1)), (2, (cx k t.1)), (3, (cx k t.1 % 2)), (4, (cy k t.1 % 2)), (5, 0), (6, (cy k t.1)), (7, 0), (8, k.grid.1), (9, k.grid.2.1), (10, 262144), (11, (field k 4 4)), (12, (field k 8 4)), (13, (field k 12 4)), (14, t.2.val), (15, (wp t)), (16, (wp t)), (19, 1), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, (field k 1280 8)), (28, (field k 1288 1)), (30, (field k 1296 8)), (31, (field k 1304 1)), (34, (ind (¬wp t = 1)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.taken (pc := 24) h rfl rfl rfl (ind_ne.2 hw) ?_
  refine Go.sel (b' := [(1, (rk k t.1)), (2, (cx k t.1)), (3, (cx k t.1 % 2)), (4, (cy k t.1 % 2)), (5, 0), (6, (cy k t.1)), (7, 0), (8, k.grid.1), (9, k.grid.2.1), (10, 262144), (11, (field k 4 4)), (12, (field k 8 4)), (13, (field k 12 4)), (14, t.2.val), (15, (wp t)), (16, (wp t)), (19, 1), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, (field k 1280 8)), (28, (field k 1288 1)), (30, (field k 1296 8)), (31, (field k 1304 1))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_a11 (h : Setup k d) (hl : ln t = el t) (hw : wp t = 1)
    (cont : Go k d t a n 33 (m + 2) 0 { q with fl := decide (ln t = el t) } [(1, (rk k t.1)), (2, (cx k t.1)), (3, (cx k t.1 % 2)), (4, (cy k t.1 % 2)), (5, 0), (6, (cy k t.1)), (7, 0), (8, k.grid.1), (9, k.grid.2.1), (10, 262144), (11, (field k 4 4)), (12, (field k 8 4)), (13, (field k 12 4)), (14, t.2.val), (15, (wp t)), (16, (wp t)), (19, 1), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, (field k 1280 8)), (28, (field k 1288 1)), (30, (field k 1296 8)), (31, (field k 1304 1))] F) :
    Go k d t a (n + 33) 0 m 0 q [(0, t.2.val), (1, (rk k t.1)), (2, (cx k t.1)), (3, (cx k t.1 % 2)), (4, (cy k t.1 % 2)), (5, 0), (6, (cy k t.1)), (7, 0), (8, k.grid.1), (9, k.grid.2.1)] (⟨0, 0, 5, m, .shfl, false⟩ :: ⟨0, 0, 9, (m + 1), .elect, false⟩ :: F) := by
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
  refine Go.alu (pc := 16) (ns := [(field k 1280 8)]) (w := (field k 1280 8)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.param (pc := 17) (o := 1288) h rfl rfl rfl rfl (by decide) (by decide) (by decide) ?_
  refine Go.param (pc := 18) (o := 1296) h rfl rfl rfl rfl (by decide) (by decide) (by decide) ?_
  refine Go.alu (pc := 19) (ns := [(field k 1296 8)]) (w := (field k 1296 8)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.param (pc := 20) (o := 1304) h rfl rfl rfl rfl (by decide) (by decide) (by decide) ?_
  refine Go.alu (pc := 21) (ns := [(wp t), 1]) (w := (ind (¬wp t = 1))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.alu (pc := 22) (ns := [1, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 23) (ns := [(ind (¬wp t = 1)), 0]) (w := (ind (¬wp t = 1))) h rfl rfl rfl rfl rfl indOr0 ?_
  refine Go.sel (b' := [(1, (rk k t.1)), (2, (cx k t.1)), (3, (cx k t.1 % 2)), (4, (cy k t.1 % 2)), (5, 0), (6, (cy k t.1)), (7, 0), (8, k.grid.1), (9, k.grid.2.1), (10, 262144), (11, (field k 4 4)), (12, (field k 8 4)), (13, (field k 12 4)), (14, t.2.val), (15, (wp t)), (16, (wp t)), (19, 1), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, (field k 1280 8)), (28, (field k 1288 1)), (30, (field k 1296 8)), (31, (field k 1304 1)), (34, (ind (¬wp t = 1)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.past (pc := 24) h rfl rfl rfl (ind_zero (not_not_intro hw)) ?_
  refine Go.alu (pc := 25) (ns := [262144, 0]) (w := 262144) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 26) (ns := [262144, 16777216]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 27) (ns := [262144, 4398046511104]) (w := 4398046773248) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 28) (ns := [4398046773248, 18446744073709551615, 1]) (w := 4398046773248) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 29) (ns := [4398046773248, 128]) (w := 4398046773376) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.prefetch (pc := 30) (o := 128) h rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 31) (ns := [4398046773248, 384]) (w := 4398046773632) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.prefetch (pc := 32) (o := 384) h rfl rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(1, (rk k t.1)), (2, (cx k t.1)), (3, (cx k t.1 % 2)), (4, (cy k t.1 % 2)), (5, 0), (6, (cy k t.1)), (7, 0), (8, k.grid.1), (9, k.grid.2.1), (10, 262144), (11, (field k 4 4)), (12, (field k 8 4)), (13, (field k 12 4)), (14, t.2.val), (15, (wp t)), (16, (wp t)), (19, 1), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, (field k 1280 8)), (28, (field k 1288 1)), (30, (field k 1296 8)), (31, (field k 1304 1))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_b0 (h : Setup k d) {x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x23 x24 x25 x27 x28 x30 x31 : Nat} 
    (cont : Go k d t a n 45 m 0 q [(1, x1), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, 262144), (11, x11), (12, x12), (13, x13), (14, x14), (15, x15), (16, (wp t)), (19, 0), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31)] F) :
    Go k d t a (n + 4) 33 m 0 q [(1, x1), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, 262144), (11, x11), (12, x12), (13, x13), (14, x14), (15, x15), (16, (wp t)), (19, 0), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31)] F := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.alu (pc := 33) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 34) (ns := [(wp t), 3]) (w := (ind (¬wp t = 3))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.alu (pc := 35) (ns := [(ind (¬wp t = 3)), 1]) (w := 1) h rfl rfl rfl rfl rfl indOr1 ?_
  refine Go.taken (pc := 36) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(1, x1), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, 262144), (11, x11), (12, x12), (13, x13), (14, x14), (15, x15), (16, (wp t)), (19, 0), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_b10 (h : Setup k d) {x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x23 x24 x25 x27 x28 x30 x31 : Nat} (hw : ¬wp t = 3)
    (cont : Go k d t a n 45 m 0 q [(1, x1), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, 262144), (11, x11), (12, x12), (13, x13), (14, x14), (15, x15), (16, (wp t)), (19, 1), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31)] F) :
    Go k d t a (n + 4) 33 m 0 q [(1, x1), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, 262144), (11, x11), (12, x12), (13, x13), (14, x14), (15, x15), (16, (wp t)), (19, 1), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31)] F := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.alu (pc := 33) (ns := [1, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 34) (ns := [(wp t), 3]) (w := (ind (¬wp t = 3))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.alu (pc := 35) (ns := [(ind (¬wp t = 3)), 0]) (w := (ind (¬wp t = 3))) h rfl rfl rfl rfl rfl indOr0 ?_
  refine Go.taken (pc := 36) h rfl rfl rfl (ind_ne.2 hw) ?_
  refine Go.sel (b' := [(1, x1), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, 262144), (11, x11), (12, x12), (13, x13), (14, x14), (15, x15), (16, (wp t)), (19, 1), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_b11 (h : Setup k d) {x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x23 x24 x25 x27 x28 x30 x31 : Nat} (hw : wp t = 3)
    (cont : Go k d t a n 45 m 0 q [(1, x1), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, 262144), (11, x11), (12, x12), (13, x13), (14, x14), (15, x15), (16, (wp t)), (19, 1), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31)] F) :
    Go k d t a (n + 12) 33 m 0 q [(1, x1), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, 262144), (11, x11), (12, x12), (13, x13), (14, x14), (15, x15), (16, (wp t)), (19, 1), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31)] F := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.alu (pc := 33) (ns := [1, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 34) (ns := [(wp t), 3]) (w := (ind (¬wp t = 3))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.alu (pc := 35) (ns := [(ind (¬wp t = 3)), 0]) (w := (ind (¬wp t = 3))) h rfl rfl rfl rfl rfl indOr0 ?_
  refine Go.past (pc := 36) h rfl rfl rfl (ind_zero (not_not_intro hw)) ?_
  refine Go.alu (pc := 37) (ns := [262144, 0]) (w := 262144) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 38) (ns := [262144, 16777216]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 39) (ns := [262144, 4398046511104]) (w := 4398046773248) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 40) (ns := [4398046773248, 18446744073709551615, 1]) (w := 4398046773248) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 41) (ns := [4398046773248, 1408]) (w := 4398046774656) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.prefetch (pc := 42) (o := 1408) h rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 43) (ns := [4398046773248, 1664]) (w := 4398046774912) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.prefetch (pc := 44) (o := 1664) h rfl rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(1, x1), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, 262144), (11, x11), (12, x12), (13, x13), (14, x14), (15, x15), (16, (wp t)), (19, 1), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_c00 (h : Setup k d) {x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x23 x25 x27 x28 x30 x31 : Nat} (hw : ¬wp t = 0) (hl : ¬ln t = el t)
    (cont : Go k d t a n 102 (m + 3) 0 { q with fl := decide (ln t = el t) } [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (19, 0), (23, x23), (24, ((rk k t.1) % 2)), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, 0)] F) :
    Go k d t a (n + 13) 45 m 0 q [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (19, 0), (23, x23), (24, ((rk k t.1) % 2)), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31)] (⟨0, 0, 48, m, .shfl, false⟩ :: ⟨0, 0, 52, (m + 1), .elect, false⟩ :: ⟨0, 0, 55, (m + 2), .shfl, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.alu (pc := 45) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 46) (ns := [(wp t), 2]) (w := (ind (wp t = 2))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 47) (ns := [0, (ind (wp t = 2))]) (w := 0) h rfl rfl rfl rfl rfl and0Ind ?_
  refine Go.shfl (pc := 48) h rfl rfl rfl (by omega) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 49) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 50) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 51) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect0 (pc := 52) h rfl rfl rfl (by omega) rfl ?_
  refine Go.past (pc := 53) h rfl rfl rfl (ind_zero hl) ?_
  refine Go.alu (pc := 54) (ns := [(el t)]) (w := (el t)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.shfl (pc := 55) h rfl rfl rfl (by omega) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 56) (ns := [(wp t), 0]) (w := (ind (¬wp t = 0))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.taken (pc := 57) h rfl rfl rfl (ind_ne.2 hw) ?_
  refine Go.sel (b' := [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (19, 0), (23, x23), (24, ((rk k t.1) % 2)), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_c01 (h : Setup k d) {x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x23 x25 x27 x28 x30 x31 : Nat} (hw : ¬wp t = 0) (hl : ln t = el t)
    (cont : Go k d t a n 102 (m + 3) 0 { q with fl := decide (ln t = el t) } [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (19, 1), (23, x23), (24, ((rk k t.1) % 2)), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, (ind (wp t = 2)))] F) :
    Go k d t a (n + 13) 45 m 0 q [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (19, 1), (23, x23), (24, ((rk k t.1) % 2)), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31)] (⟨0, 0, 48, m, .shfl, false⟩ :: ⟨0, 0, 52, (m + 1), .elect, false⟩ :: ⟨0, 0, 55, (m + 2), .shfl, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.alu (pc := 45) (ns := [1, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 46) (ns := [(wp t), 2]) (w := (ind (wp t = 2))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 47) (ns := [1, (ind (wp t = 2))]) (w := (ind (wp t = 2))) h rfl rfl rfl rfl rfl and1Ind ?_
  refine Go.shfl (pc := 48) h rfl rfl rfl (by omega) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 49) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 50) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 51) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect0 (pc := 52) h rfl rfl rfl (by omega) rfl ?_
  refine Go.aluYes (pc := 53) (ns := [1]) (v := 1) h rfl rfl rfl rfl rfl rfl rfl (ind_ne.2 hl) ?_
  refine Go.alu (pc := 54) (ns := [(el t)]) (w := (el t)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.shfl (pc := 55) h rfl rfl rfl (by omega) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 56) (ns := [(wp t), 0]) (w := (ind (¬wp t = 0))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.taken (pc := 57) h rfl rfl rfl (ind_ne.2 hw) ?_
  refine Go.sel (b' := [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (19, 1), (23, x23), (24, ((rk k t.1) % 2)), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, (ind (wp t = 2)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_c10 (h : Setup k d) {x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x23 x25 x27 x28 x30 x31 : Nat} (hw : wp t = 0) (hl : ¬ln t = el t)
    (cont : Go k d t a n 102 (m + 4) 0 { q with fl := decide (ln t = el t) } [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (19, 0), (23, x23), (24, ((rk k t.1) % 2)), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, 0)] F) :
    Go k d t a (n + 38) 45 m 0 q [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (19, 0), (23, x23), (24, ((rk k t.1) % 2)), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31)] (⟨0, 0, 48, m, .shfl, false⟩ :: ⟨0, 0, 52, (m + 1), .elect, false⟩ :: ⟨0, 0, 55, (m + 2), .shfl, false⟩ :: ⟨0, 0, 62, (m + 3), .elect, false⟩ :: ⟨0, 0, 70, (m + 4), .init (fullAt 0) (2 - rk k t.1 % 2), true⟩ :: ⟨0, 0, 73, (m + 4), .init (emptyAt 0) 4, true⟩ :: ⟨0, 0, 75, (m + 4), .init (fullAt 1) (2 - rk k t.1 % 2), true⟩ :: ⟨0, 0, 77, (m + 4), .init (emptyAt 1) 4, true⟩ :: ⟨0, 0, 79, (m + 4), .init (fullAt 2) (2 - rk k t.1 % 2), true⟩ :: ⟨0, 0, 81, (m + 4), .init (emptyAt 2) 4, true⟩ :: ⟨0, 0, 83, (m + 4), .init (fullAt 3) (2 - rk k t.1 % 2), true⟩ :: ⟨0, 0, 85, (m + 4), .init (emptyAt 3) 4, true⟩ :: ⟨0, 0, 87, (m + 4), .init (fullAt 4) (2 - rk k t.1 % 2), true⟩ :: ⟨0, 0, 89, (m + 4), .init (emptyAt 4) 4, true⟩ :: ⟨0, 0, 91, (m + 4), .init (fullAt 5) (2 - rk k t.1 % 2), true⟩ :: ⟨0, 0, 93, (m + 4), .init (emptyAt 5) 4, true⟩ :: ⟨0, 0, 95, (m + 4), .init (fullAt 6) (2 - rk k t.1 % 2), true⟩ :: ⟨0, 0, 97, (m + 4), .init (emptyAt 6) 4, true⟩ :: ⟨0, 0, 99, (m + 4), .init (fullAt 7) (2 - rk k t.1 % 2), true⟩ :: ⟨0, 0, 101, (m + 4), .init (emptyAt 7) 4, true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.alu (pc := 45) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 46) (ns := [(wp t), 2]) (w := (ind (wp t = 2))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 47) (ns := [0, (ind (wp t = 2))]) (w := 0) h rfl rfl rfl rfl rfl and0Ind ?_
  refine Go.shfl (pc := 48) h rfl rfl rfl (by omega) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 49) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 50) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 51) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect0 (pc := 52) h rfl rfl rfl (by omega) rfl ?_
  refine Go.past (pc := 53) h rfl rfl rfl (ind_zero hl) ?_
  refine Go.alu (pc := 54) (ns := [(el t)]) (w := (el t)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.shfl (pc := 55) h rfl rfl rfl (by omega) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 56) (ns := [(wp t), 0]) (w := (ind (¬wp t = 0))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.past (pc := 57) h rfl rfl rfl (ind_zero (not_not_intro hw)) ?_
  refine Go.alu (pc := 58) (ns := [(rk k t.1)]) (w := (rk k t.1)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 59) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 60) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 61) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect0 (pc := 62) h rfl rfl rfl (by omega) rfl ?_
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
  refine Go.past (pc := 63) h rfl rfl rfl (ind_zero hl) ?_
  refine Go.alu (pc := 64) (ns := [(el t)]) (w := (el t)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 65) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 66) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (19, 0), (23, x23), (24, ((rk k t.1) % 2)), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_c11 (h : Setup k d) {x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x23 x25 x27 x28 x30 x31 : Nat} (hw : wp t = 0) (hl : ln t = el t)
    (cont : Go k d t a n 102 (m + 4) 0 { q with fl := decide (ln t = el t) } [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (19, 1), (23, x23), (24, ((rk k t.1) % 2)), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, (ind (wp t = 2)))] F) :
    Go k d t a (n + 57) 45 m 0 q [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (19, 1), (23, x23), (24, ((rk k t.1) % 2)), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31)] (⟨0, 0, 48, m, .shfl, false⟩ :: ⟨0, 0, 52, (m + 1), .elect, false⟩ :: ⟨0, 0, 55, (m + 2), .shfl, false⟩ :: ⟨0, 0, 62, (m + 3), .elect, false⟩ :: ⟨0, 0, 70, (m + 4), .init (fullAt 0) (2 - rk k t.1 % 2), true⟩ :: ⟨0, 0, 73, (m + 4), .init (emptyAt 0) 4, true⟩ :: ⟨0, 0, 75, (m + 4), .init (fullAt 1) (2 - rk k t.1 % 2), true⟩ :: ⟨0, 0, 77, (m + 4), .init (emptyAt 1) 4, true⟩ :: ⟨0, 0, 79, (m + 4), .init (fullAt 2) (2 - rk k t.1 % 2), true⟩ :: ⟨0, 0, 81, (m + 4), .init (emptyAt 2) 4, true⟩ :: ⟨0, 0, 83, (m + 4), .init (fullAt 3) (2 - rk k t.1 % 2), true⟩ :: ⟨0, 0, 85, (m + 4), .init (emptyAt 3) 4, true⟩ :: ⟨0, 0, 87, (m + 4), .init (fullAt 4) (2 - rk k t.1 % 2), true⟩ :: ⟨0, 0, 89, (m + 4), .init (emptyAt 4) 4, true⟩ :: ⟨0, 0, 91, (m + 4), .init (fullAt 5) (2 - rk k t.1 % 2), true⟩ :: ⟨0, 0, 93, (m + 4), .init (emptyAt 5) 4, true⟩ :: ⟨0, 0, 95, (m + 4), .init (fullAt 6) (2 - rk k t.1 % 2), true⟩ :: ⟨0, 0, 97, (m + 4), .init (emptyAt 6) 4, true⟩ :: ⟨0, 0, 99, (m + 4), .init (fullAt 7) (2 - rk k t.1 % 2), true⟩ :: ⟨0, 0, 101, (m + 4), .init (emptyAt 7) 4, true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.alu (pc := 45) (ns := [1, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 46) (ns := [(wp t), 2]) (w := (ind (wp t = 2))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 47) (ns := [1, (ind (wp t = 2))]) (w := (ind (wp t = 2))) h rfl rfl rfl rfl rfl and1Ind ?_
  refine Go.shfl (pc := 48) h rfl rfl rfl (by omega) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 49) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 50) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 51) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect0 (pc := 52) h rfl rfl rfl (by omega) rfl ?_
  refine Go.aluYes (pc := 53) (ns := [1]) (v := 1) h rfl rfl rfl rfl rfl rfl rfl (ind_ne.2 hl) ?_
  refine Go.alu (pc := 54) (ns := [(el t)]) (w := (el t)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.shfl (pc := 55) h rfl rfl rfl (by omega) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 56) (ns := [(wp t), 0]) (w := (ind (¬wp t = 0))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.past (pc := 57) h rfl rfl rfl (ind_zero (not_not_intro hw)) ?_
  refine Go.alu (pc := 58) (ns := [(rk k t.1)]) (w := (rk k t.1)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 59) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 60) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 61) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect0 (pc := 62) h rfl rfl rfl (by omega) rfl ?_
  refine Go.aluYes (pc := 63) (ns := [1]) (v := 1) h rfl rfl rfl rfl rfl rfl rfl (ind_ne.2 hl) ?_
  refine Go.alu (pc := 64) (ns := [(el t)]) (w := (el t)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 65) (ns := [1, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 66) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 67) (ns := [(rk k t.1), 1]) (w := ((rk k t.1) % 2)) h rfl rfl rfl rfl rfl ((a_low (k := 1) rfl (by decide)).trans rfl) ?_
  refine Go.alu (pc := 68) (ns := [2, ((rk k t.1) % 2)]) (w := (2 - (rk k t.1) % 2)) h rfl rfl rfl rfl rfl ((a_sub_nat (by omega) (by omega)).trans (by omega)) ?_
  refine Go.sel (b' := [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (19, 1), (23, x23), (24, ((rk k t.1) % 2)), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, (ind (wp t = 2))), (71, (2 - (rk k t.1) % 2))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 69) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.init (pc := 70) (o := 0) (cnt := (2 - (rk k t.1) % 2)) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 71) (ns := [(adr (rk k t.1) 0), 64]) (w := (adr (rk k t.1) 64)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 72) (ns := [4]) (w := 4) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.init (pc := 73) (o := 64) (cnt := 4) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 74) (ns := [(adr (rk k t.1) 0), 8]) (w := (adr (rk k t.1) 8)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 75) (o := 8) (cnt := (2 - (rk k t.1) % 2)) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 76) (ns := [(adr (rk k t.1) 0), 72]) (w := (adr (rk k t.1) 72)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 77) (o := 72) (cnt := 4) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 78) (ns := [(adr (rk k t.1) 0), 16]) (w := (adr (rk k t.1) 16)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 79) (o := 16) (cnt := (2 - (rk k t.1) % 2)) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 80) (ns := [(adr (rk k t.1) 0), 80]) (w := (adr (rk k t.1) 80)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 81) (o := 80) (cnt := 4) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 82) (ns := [(adr (rk k t.1) 0), 24]) (w := (adr (rk k t.1) 24)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 83) (o := 24) (cnt := (2 - (rk k t.1) % 2)) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 84) (ns := [(adr (rk k t.1) 0), 88]) (w := (adr (rk k t.1) 88)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 85) (o := 88) (cnt := 4) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 86) (ns := [(adr (rk k t.1) 0), 32]) (w := (adr (rk k t.1) 32)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 87) (o := 32) (cnt := (2 - (rk k t.1) % 2)) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 88) (ns := [(adr (rk k t.1) 0), 96]) (w := (adr (rk k t.1) 96)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 89) (o := 96) (cnt := 4) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 90) (ns := [(adr (rk k t.1) 0), 40]) (w := (adr (rk k t.1) 40)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 91) (o := 40) (cnt := (2 - (rk k t.1) % 2)) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 92) (ns := [(adr (rk k t.1) 0), 104]) (w := (adr (rk k t.1) 104)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.sel (b' := [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (19, 1), (23, x23), (24, ((rk k t.1) % 2)), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, (ind (wp t = 2))), (71, (2 - (rk k t.1) % 2)), (72, (adr (rk k t.1) 0)), (74, 4), (84, (adr (rk k t.1) 104))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.init (pc := 93) (o := 104) (cnt := 4) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 94) (ns := [(adr (rk k t.1) 0), 48]) (w := (adr (rk k t.1) 48)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 95) (o := 48) (cnt := (2 - (rk k t.1) % 2)) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 96) (ns := [(adr (rk k t.1) 0), 112]) (w := (adr (rk k t.1) 112)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 97) (o := 112) (cnt := 4) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 98) (ns := [(adr (rk k t.1) 0), 56]) (w := (adr (rk k t.1) 56)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 99) (o := 56) (cnt := (2 - (rk k t.1) % 2)) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 100) (ns := [(adr (rk k t.1) 0), 120]) (w := (adr (rk k t.1) 120)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 101) (o := 120) (cnt := 4) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.sel (b' := [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (19, 1), (23, x23), (24, ((rk k t.1) % 2)), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, (ind (wp t = 2)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_d00 (h : Setup k d) {x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x19 x23 x24 x25 x27 x28 x30 x31 x52 : Nat} (hw : ¬wp t = 1) (hl : ¬ln t = el t)
    (cont : Go k d t a n 141 (m + 3) 0 { q with fl := decide (ln t = el t) } [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (19, x19), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52)] F) :
    Go k d t a (n + 12) 102 m 0 q [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (19, x19), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52)] (⟨0, 0, 102, m, .fence (.restricted .mbarInit), false⟩ :: ⟨0, 0, 104, m, .shfl, false⟩ :: ⟨0, 0, 108, (m + 1), .elect, false⟩ :: ⟨0, 0, 111, (m + 2), .shfl, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.fence (pc := 102) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 103) (ns := [(rk k t.1)]) (w := (rk k t.1)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.shfl (pc := 104) h rfl rfl rfl (by omega) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 105) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 106) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 107) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect0 (pc := 108) h rfl rfl rfl (by omega) rfl ?_
  refine Go.past (pc := 109) h rfl rfl rfl (ind_zero hl) ?_
  refine Go.alu (pc := 110) (ns := [(el t)]) (w := (el t)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.shfl (pc := 111) h rfl rfl rfl (by omega) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 112) (ns := [(wp t), 1]) (w := (ind (¬wp t = 1))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.taken (pc := 113) h rfl rfl rfl (ind_ne.2 hw) ?_
  refine Go.sel (b' := [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (19, x19), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_d01 (h : Setup k d) {x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x19 x23 x24 x25 x27 x28 x30 x31 x52 : Nat} (hw : ¬wp t = 1) (hl : ln t = el t)
    (cont : Go k d t a n 141 (m + 3) 0 { q with fl := decide (ln t = el t) } [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (19, x19), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52)] F) :
    Go k d t a (n + 12) 102 m 0 q [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (19, x19), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52)] (⟨0, 0, 102, m, .fence (.restricted .mbarInit), false⟩ :: ⟨0, 0, 104, m, .shfl, false⟩ :: ⟨0, 0, 108, (m + 1), .elect, false⟩ :: ⟨0, 0, 111, (m + 2), .shfl, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.fence (pc := 102) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 103) (ns := [(rk k t.1)]) (w := (rk k t.1)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.shfl (pc := 104) h rfl rfl rfl (by omega) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 105) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 106) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 107) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect0 (pc := 108) h rfl rfl rfl (by omega) rfl ?_
  refine Go.aluYes (pc := 109) (ns := [1]) (v := 1) h rfl rfl rfl rfl rfl rfl rfl (ind_ne.2 hl) ?_
  refine Go.alu (pc := 110) (ns := [(el t)]) (w := (el t)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.shfl (pc := 111) h rfl rfl rfl (by omega) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 112) (ns := [(wp t), 1]) (w := (ind (¬wp t = 1))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.taken (pc := 113) h rfl rfl rfl (ind_ne.2 hw) ?_
  refine Go.sel (b' := [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (19, x19), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_d10 (h : Setup k d) {x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x19 x23 x24 x25 x27 x28 x30 x31 x52 : Nat} (hw : wp t = 1) (hl : ¬ln t = el t)
    (cont : Go k d t a n 141 (m + 4) 0 { q with fl := decide (ln t = el t) } [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (19, x19), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52)] F) :
    Go k d t a (n + 28) 102 m 0 q [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (19, x19), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52)] (⟨0, 0, 102, m, .fence (.restricted .mbarInit), false⟩ :: ⟨0, 0, 104, m, .shfl, false⟩ :: ⟨0, 0, 108, (m + 1), .elect, false⟩ :: ⟨0, 0, 111, (m + 2), .shfl, false⟩ :: ⟨0, 0, 117, (m + 3), .elect, false⟩ :: ⟨0, 0, 125, (m + 4), .init 128 32, true⟩ :: ⟨0, 0, 128, (m + 4), .init 160 128, true⟩ :: ⟨0, 0, 130, (m + 4), .init 136 32, true⟩ :: ⟨0, 0, 132, (m + 4), .init 168 128, true⟩ :: ⟨0, 0, 134, (m + 4), .init 144 32, true⟩ :: ⟨0, 0, 136, (m + 4), .init 176 128, true⟩ :: ⟨0, 0, 138, (m + 4), .init 152 32, true⟩ :: ⟨0, 0, 140, (m + 4), .init 184 128, true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.fence (pc := 102) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 103) (ns := [(rk k t.1)]) (w := (rk k t.1)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.shfl (pc := 104) h rfl rfl rfl (by omega) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 105) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 106) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 107) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect0 (pc := 108) h rfl rfl rfl (by omega) rfl ?_
  refine Go.past (pc := 109) h rfl rfl rfl (ind_zero hl) ?_
  refine Go.alu (pc := 110) (ns := [(el t)]) (w := (el t)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.shfl (pc := 111) h rfl rfl rfl (by omega) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 112) (ns := [(wp t), 1]) (w := (ind (¬wp t = 1))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.past (pc := 113) h rfl rfl rfl (ind_zero (not_not_intro hw)) ?_
  refine Go.alu (pc := 114) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 115) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 116) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect0 (pc := 117) h rfl rfl rfl (by omega) rfl ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.past (pc := 118) h rfl rfl rfl (ind_zero hl) ?_
  refine Go.alu (pc := 119) (ns := [(el t)]) (w := (el t)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 120) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 121) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (19, x19), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_d11 (h : Setup k d) {x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x19 x23 x24 x25 x27 x28 x30 x31 x52 : Nat} (hw : wp t = 1) (hl : ln t = el t)
    (cont : Go k d t a n 141 (m + 4) 0 { q with fl := decide (ln t = el t) } [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (19, x19), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52)] F) :
    Go k d t a (n + 39) 102 m 0 q [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (19, x19), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52)] (⟨0, 0, 102, m, .fence (.restricted .mbarInit), false⟩ :: ⟨0, 0, 104, m, .shfl, false⟩ :: ⟨0, 0, 108, (m + 1), .elect, false⟩ :: ⟨0, 0, 111, (m + 2), .shfl, false⟩ :: ⟨0, 0, 117, (m + 3), .elect, false⟩ :: ⟨0, 0, 125, (m + 4), .init 128 32, true⟩ :: ⟨0, 0, 128, (m + 4), .init 160 128, true⟩ :: ⟨0, 0, 130, (m + 4), .init 136 32, true⟩ :: ⟨0, 0, 132, (m + 4), .init 168 128, true⟩ :: ⟨0, 0, 134, (m + 4), .init 144 32, true⟩ :: ⟨0, 0, 136, (m + 4), .init 176 128, true⟩ :: ⟨0, 0, 138, (m + 4), .init 152 32, true⟩ :: ⟨0, 0, 140, (m + 4), .init 184 128, true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.fence (pc := 102) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 103) (ns := [(rk k t.1)]) (w := (rk k t.1)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.shfl (pc := 104) h rfl rfl rfl (by omega) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 105) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 106) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 107) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect0 (pc := 108) h rfl rfl rfl (by omega) rfl ?_
  refine Go.aluYes (pc := 109) (ns := [1]) (v := 1) h rfl rfl rfl rfl rfl rfl rfl (ind_ne.2 hl) ?_
  refine Go.alu (pc := 110) (ns := [(el t)]) (w := (el t)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.shfl (pc := 111) h rfl rfl rfl (by omega) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 112) (ns := [(wp t), 1]) (w := (ind (¬wp t = 1))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.past (pc := 113) h rfl rfl rfl (ind_zero (not_not_intro hw)) ?_
  refine Go.alu (pc := 114) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 115) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 116) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect0 (pc := 117) h rfl rfl rfl (by omega) rfl ?_
  refine Go.aluYes (pc := 118) (ns := [1]) (v := 1) h rfl rfl rfl rfl rfl rfl rfl (ind_ne.2 hl) ?_
  refine Go.alu (pc := 119) (ns := [(el t)]) (w := (el t)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 120) (ns := [1, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 121) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 122) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 123) (ns := [(adr (rk k t.1) 0), 128]) (w := (adr (rk k t.1) 128)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 124) (ns := [32]) (w := 32) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.init (pc := 125) (o := 128) (cnt := 32) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.sel (b' := [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (19, x19), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (106, (adr (rk k t.1) 0)), (108, 32)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 126) (ns := [(adr (rk k t.1) 0), 160]) (w := (adr (rk k t.1) 160)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 127) (ns := [128]) (w := 128) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.init (pc := 128) (o := 160) (cnt := 128) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 129) (ns := [(adr (rk k t.1) 0), 136]) (w := (adr (rk k t.1) 136)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 130) (o := 136) (cnt := 32) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 131) (ns := [(adr (rk k t.1) 0), 168]) (w := (adr (rk k t.1) 168)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 132) (o := 168) (cnt := 128) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 133) (ns := [(adr (rk k t.1) 0), 144]) (w := (adr (rk k t.1) 144)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 134) (o := 144) (cnt := 32) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 135) (ns := [(adr (rk k t.1) 0), 176]) (w := (adr (rk k t.1) 176)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 136) (o := 176) (cnt := 128) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 137) (ns := [(adr (rk k t.1) 0), 152]) (w := (adr (rk k t.1) 152)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 138) (o := 152) (cnt := 32) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 139) (ns := [(adr (rk k t.1) 0), 184]) (w := (adr (rk k t.1) 184)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 140) (o := 184) (cnt := 128) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.sel (b' := [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (19, x19), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_e0 (h : Setup k d) {x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x19 x23 x24 x25 x27 x28 x30 x31 x52 : Nat} (hw : ¬wp t = 3)
    (cont : Go k d t a n 159 (m + 1) 0 q [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (19, x19), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52)] F) :
    Go k d t a (n + 4) 141 m 0 q [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (19, x19), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52)] (⟨0, 0, 141, m, .fence (.restricted .mbarInit), false⟩ :: ⟨0, 0, 142, m, .shfl, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.fence (pc := 141) h rfl rfl rfl (by omega) nofun ?_
  refine Go.shfl (pc := 142) h rfl rfl rfl (by omega) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 143) (ns := [(wp t), 3]) (w := (ind (¬wp t = 3))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.taken (pc := 144) h rfl rfl rfl (ind_ne.2 hw) ?_
  refine Go.sel (b' := [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (19, x19), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_e10 (h : Setup k d) {x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x19 x23 x24 x25 x27 x28 x30 x31 x52 : Nat} (hw : wp t = 3) (hl : ¬ln t = el t)
    (cont : Go k d t a n 159 (m + 2) 0 { q with fl := decide (ln t = el t) } [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (19, x19), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52)] F) :
    Go k d t a (n + 14) 141 m 0 q [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (19, x19), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52)] (⟨0, 0, 141, m, .fence (.restricted .mbarInit), false⟩ :: ⟨0, 0, 142, m, .shfl, false⟩ :: ⟨0, 0, 148, (m + 1), .elect, false⟩ :: ⟨0, 0, 156, (m + 2), .init 192 32, true⟩ :: ⟨0, 0, 158, (m + 2), .init 200 32, true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.fence (pc := 141) h rfl rfl rfl (by omega) nofun ?_
  refine Go.shfl (pc := 142) h rfl rfl rfl (by omega) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 143) (ns := [(wp t), 3]) (w := (ind (¬wp t = 3))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.past (pc := 144) h rfl rfl rfl (ind_zero (not_not_intro hw)) ?_
  refine Go.alu (pc := 145) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 146) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 147) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect0 (pc := 148) h rfl rfl rfl (by omega) rfl ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.past (pc := 149) h rfl rfl rfl (ind_zero hl) ?_
  refine Go.alu (pc := 150) (ns := [(el t)]) (w := (el t)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 151) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 152) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (19, x19), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_e11 (h : Setup k d) {x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x19 x23 x24 x25 x27 x28 x30 x31 x52 : Nat} (hw : wp t = 3) (hl : ln t = el t)
    (cont : Go k d t a n 159 (m + 2) 0 { q with fl := decide (ln t = el t) } [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (19, x19), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52)] F) :
    Go k d t a (n + 18) 141 m 0 q [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (19, x19), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52)] (⟨0, 0, 141, m, .fence (.restricted .mbarInit), false⟩ :: ⟨0, 0, 142, m, .shfl, false⟩ :: ⟨0, 0, 148, (m + 1), .elect, false⟩ :: ⟨0, 0, 156, (m + 2), .init 192 32, true⟩ :: ⟨0, 0, 158, (m + 2), .init 200 32, true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.fence (pc := 141) h rfl rfl rfl (by omega) nofun ?_
  refine Go.shfl (pc := 142) h rfl rfl rfl (by omega) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 143) (ns := [(wp t), 3]) (w := (ind (¬wp t = 3))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.past (pc := 144) h rfl rfl rfl (ind_zero (not_not_intro hw)) ?_
  refine Go.alu (pc := 145) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 146) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 147) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect0 (pc := 148) h rfl rfl rfl (by omega) rfl ?_
  refine Go.aluYes (pc := 149) (ns := [1]) (v := 1) h rfl rfl rfl rfl rfl rfl rfl (ind_ne.2 hl) ?_
  refine Go.alu (pc := 150) (ns := [(el t)]) (w := (el t)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 151) (ns := [1, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 152) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 153) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 154) (ns := [(adr (rk k t.1) 0), 192]) (w := (adr (rk k t.1) 192)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 155) (ns := [32]) (w := 32) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.init (pc := 156) (o := 192) (cnt := 32) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 157) (ns := [(adr (rk k t.1) 0), 200]) (w := (adr (rk k t.1) 200)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 158) (o := 200) (cnt := 32) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.sel (b' := [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (19, x19), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_f0 (h : Setup k d) {x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x19 x23 x24 x25 x27 x28 x30 x31 x52 : Nat} (hw : ¬wp t = 4)
    (cont : Go k d t a n 183 (m + 1) 0 q [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (19, x19), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (130, (ln t))] F) :
    Go k d t a (n + 5) 159 m 0 q [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (19, x19), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52)] (⟨0, 0, 159, m, .fence (.restricted .mbarInit), false⟩ :: ⟨0, 0, 161, m, .shfl, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.fence (pc := 159) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 160) (ns := [t.2.val, 31]) (w := (ln t)) h rfl rfl rfl rfl rfl ((a_low (k := 5) rfl (by decide)).trans rfl) ?_
  refine Go.shfl (pc := 161) h rfl rfl rfl (by omega) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 162) (ns := [(wp t), 4]) (w := (ind (¬wp t = 4))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.taken (pc := 163) h rfl rfl rfl (ind_ne.2 hw) ?_
  refine Go.sel (b' := [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (19, x19), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (130, (ln t))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_f10 (h : Setup k d) {x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x19 x23 x24 x25 x27 x28 x30 x31 x52 : Nat} (hw : wp t = 4) (hl : ¬ln t = el t)
    (cont : Go k d t a n 183 (m + 2) 0 { q with fl := decide (ln t = el t) } [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (19, x19), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (130, (ln t))] F) :
    Go k d t a (n + 17) 159 m 0 q [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (19, x19), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52)] (⟨0, 0, 159, m, .fence (.restricted .mbarInit), false⟩ :: ⟨0, 0, 161, m, .shfl, false⟩ :: ⟨0, 0, 167, (m + 1), .elect, false⟩ :: ⟨0, 0, 175, (m + 2), .init (ansAt 0) 1, true⟩ :: ⟨0, 0, 178, (m + 2), .init (backAt 0) 928, true⟩ :: ⟨0, 0, 180, (m + 2), .init (ansAt 1) 1, true⟩ :: ⟨0, 0, 182, (m + 2), .init (backAt 1) 928, true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.fence (pc := 159) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 160) (ns := [t.2.val, 31]) (w := (ln t)) h rfl rfl rfl rfl rfl ((a_low (k := 5) rfl (by decide)).trans rfl) ?_
  refine Go.shfl (pc := 161) h rfl rfl rfl (by omega) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 162) (ns := [(wp t), 4]) (w := (ind (¬wp t = 4))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.past (pc := 163) h rfl rfl rfl (ind_zero (not_not_intro hw)) ?_
  refine Go.alu (pc := 164) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 165) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 166) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect0 (pc := 167) h rfl rfl rfl (by omega) rfl ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.past (pc := 168) h rfl rfl rfl (ind_zero hl) ?_
  refine Go.alu (pc := 169) (ns := [(el t)]) (w := (el t)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 170) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 171) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (19, x19), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (130, (ln t))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_f11 (h : Setup k d) {x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x19 x23 x24 x25 x27 x28 x30 x31 x52 : Nat} (hw : wp t = 4) (hl : ln t = el t)
    (cont : Go k d t a n 183 (m + 2) 0 { q with fl := decide (ln t = el t) } [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (19, x19), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (130, (ln t))] F) :
    Go k d t a (n + 24) 159 m 0 q [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (19, x19), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52)] (⟨0, 0, 159, m, .fence (.restricted .mbarInit), false⟩ :: ⟨0, 0, 161, m, .shfl, false⟩ :: ⟨0, 0, 167, (m + 1), .elect, false⟩ :: ⟨0, 0, 175, (m + 2), .init (ansAt 0) 1, true⟩ :: ⟨0, 0, 178, (m + 2), .init (backAt 0) 928, true⟩ :: ⟨0, 0, 180, (m + 2), .init (ansAt 1) 1, true⟩ :: ⟨0, 0, 182, (m + 2), .init (backAt 1) 928, true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.fence (pc := 159) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 160) (ns := [t.2.val, 31]) (w := (ln t)) h rfl rfl rfl rfl rfl ((a_low (k := 5) rfl (by decide)).trans rfl) ?_
  refine Go.shfl (pc := 161) h rfl rfl rfl (by omega) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 162) (ns := [(wp t), 4]) (w := (ind (¬wp t = 4))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.past (pc := 163) h rfl rfl rfl (ind_zero (not_not_intro hw)) ?_
  refine Go.alu (pc := 164) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 165) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 166) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect0 (pc := 167) h rfl rfl rfl (by omega) rfl ?_
  refine Go.aluYes (pc := 168) (ns := [1]) (v := 1) h rfl rfl rfl rfl rfl rfl rfl (ind_ne.2 hl) ?_
  refine Go.alu (pc := 169) (ns := [(el t)]) (w := (el t)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 170) (ns := [1, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 171) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 172) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 173) (ns := [(adr (rk k t.1) 0), 208]) (w := (adr (rk k t.1) 208)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 174) (ns := [1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.init (pc := 175) (o := 208) (cnt := 1) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 176) (ns := [(adr (rk k t.1) 0), 224]) (w := (adr (rk k t.1) 224)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 177) (ns := [928]) (w := 928) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.init (pc := 178) (o := 224) (cnt := 928) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 179) (ns := [(adr (rk k t.1) 0), 216]) (w := (adr (rk k t.1) 216)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 180) (o := 216) (cnt := 1) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 181) (ns := [(adr (rk k t.1) 0), 232]) (w := (adr (rk k t.1) 232)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 182) (o := 232) (cnt := 928) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.sel (b' := [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (19, x19), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (130, (ln t))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_g0 (h : Setup k d) {x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x19 x23 x24 x25 x27 x28 x30 x31 x52 x130 : Nat} (hw : ¬wp t = 5)
    (cont : Go k d t a n 215 (m + 1) 0 q [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (19, x19), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (130, x130)] F) :
    Go k d t a (n + 5) 183 m 0 q [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (19, x19), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (130, x130)] (⟨0, 0, 183, m, .fence (.restricted .mbarInit), false⟩ :: ⟨0, 0, 185, m, .shfl, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.fence (pc := 183) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 184) (ns := [(rk k t.1)]) (w := (rk k t.1)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.shfl (pc := 185) h rfl rfl rfl (by omega) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 186) (ns := [(wp t), 5]) (w := (ind (¬wp t = 5))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.taken (pc := 187) h rfl rfl rfl (ind_ne.2 hw) ?_
  refine Go.sel (b' := [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (19, x19), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (130, x130)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_g10 (h : Setup k d) {x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x19 x23 x24 x25 x27 x28 x30 x31 x52 x130 : Nat} (hw : wp t = 5) (hl : ¬ln t = el t)
    (cont : Go k d t a n 215 (m + 2) 0 { q with fl := decide (ln t = el t) } [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (19, x19), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (130, x130)] F) :
    Go k d t a (n + 21) 183 m 0 q [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (19, x19), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (130, x130)] (⟨0, 0, 183, m, .fence (.restricted .mbarInit), false⟩ :: ⟨0, 0, 185, m, .shfl, false⟩ :: ⟨0, 0, 191, (m + 1), .elect, false⟩ :: ⟨0, 0, 199, (m + 2), .init (tfullAt 0) 1, true⟩ :: ⟨0, 0, 202, (m + 2), .init (temptyAt 0) 256, true⟩ :: ⟨0, 0, 204, (m + 2), .init (tfullAt 1) 1, true⟩ :: ⟨0, 0, 206, (m + 2), .init (temptyAt 1) 256, true⟩ :: ⟨0, 0, 208, (m + 2), .init (tfullAt 2) 1, true⟩ :: ⟨0, 0, 210, (m + 2), .init (temptyAt 2) 256, true⟩ :: ⟨0, 0, 212, (m + 2), .init (tfullAt 3) 1, true⟩ :: ⟨0, 0, 214, (m + 2), .init (temptyAt 3) 256, true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.fence (pc := 183) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 184) (ns := [(rk k t.1)]) (w := (rk k t.1)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.shfl (pc := 185) h rfl rfl rfl (by omega) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 186) (ns := [(wp t), 5]) (w := (ind (¬wp t = 5))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.past (pc := 187) h rfl rfl rfl (ind_zero (not_not_intro hw)) ?_
  refine Go.alu (pc := 188) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 189) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 190) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect0 (pc := 191) h rfl rfl rfl (by omega) rfl ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.past (pc := 192) h rfl rfl rfl (ind_zero hl) ?_
  refine Go.alu (pc := 193) (ns := [(el t)]) (w := (el t)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 194) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 195) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (19, x19), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (130, x130)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_g11 (h : Setup k d) {x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x19 x23 x24 x25 x27 x28 x30 x31 x52 x130 : Nat} (hw : wp t = 5) (hl : ln t = el t)
    (cont : Go k d t a n 215 (m + 2) 0 { q with fl := decide (ln t = el t) } [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (19, x19), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (130, x130)] F) :
    Go k d t a (n + 32) 183 m 0 q [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (19, x19), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (130, x130)] (⟨0, 0, 183, m, .fence (.restricted .mbarInit), false⟩ :: ⟨0, 0, 185, m, .shfl, false⟩ :: ⟨0, 0, 191, (m + 1), .elect, false⟩ :: ⟨0, 0, 199, (m + 2), .init (tfullAt 0) 1, true⟩ :: ⟨0, 0, 202, (m + 2), .init (temptyAt 0) 256, true⟩ :: ⟨0, 0, 204, (m + 2), .init (tfullAt 1) 1, true⟩ :: ⟨0, 0, 206, (m + 2), .init (temptyAt 1) 256, true⟩ :: ⟨0, 0, 208, (m + 2), .init (tfullAt 2) 1, true⟩ :: ⟨0, 0, 210, (m + 2), .init (temptyAt 2) 256, true⟩ :: ⟨0, 0, 212, (m + 2), .init (tfullAt 3) 1, true⟩ :: ⟨0, 0, 214, (m + 2), .init (temptyAt 3) 256, true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.fence (pc := 183) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 184) (ns := [(rk k t.1)]) (w := (rk k t.1)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.shfl (pc := 185) h rfl rfl rfl (by omega) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 186) (ns := [(wp t), 5]) (w := (ind (¬wp t = 5))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.past (pc := 187) h rfl rfl rfl (ind_zero (not_not_intro hw)) ?_
  refine Go.alu (pc := 188) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 189) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 190) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect0 (pc := 191) h rfl rfl rfl (by omega) rfl ?_
  refine Go.aluYes (pc := 192) (ns := [1]) (v := 1) h rfl rfl rfl rfl rfl rfl rfl (ind_ne.2 hl) ?_
  refine Go.alu (pc := 193) (ns := [(el t)]) (w := (el t)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 194) (ns := [1, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 195) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 196) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 197) (ns := [(adr (rk k t.1) 0), 240]) (w := (adr (rk k t.1) 240)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 198) (ns := [1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.init (pc := 199) (o := 240) (cnt := 1) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 200) (ns := [(adr (rk k t.1) 0), 272]) (w := (adr (rk k t.1) 272)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 201) (ns := [256]) (w := 256) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.init (pc := 202) (o := 272) (cnt := 256) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 203) (ns := [(adr (rk k t.1) 0), 248]) (w := (adr (rk k t.1) 248)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 204) (o := 248) (cnt := 1) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 205) (ns := [(adr (rk k t.1) 0), 280]) (w := (adr (rk k t.1) 280)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 206) (o := 280) (cnt := 256) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.sel (b' := [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (19, x19), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (130, x130), (157, (adr (rk k t.1) 0)), (159, 1), (161, 256)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 207) (ns := [(adr (rk k t.1) 0), 256]) (w := (adr (rk k t.1) 256)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 208) (o := 256) (cnt := 1) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 209) (ns := [(adr (rk k t.1) 0), 288]) (w := (adr (rk k t.1) 288)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 210) (o := 288) (cnt := 256) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 211) (ns := [(adr (rk k t.1) 0), 264]) (w := (adr (rk k t.1) 264)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 212) (o := 264) (cnt := 1) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 213) (ns := [(adr (rk k t.1) 0), 296]) (w := (adr (rk k t.1) 296)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 214) (o := 296) (cnt := 256) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.sel (b' := [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (19, x19), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (130, x130)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_h0 (h : Setup k d) {x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x19 x23 x24 x25 x27 x28 x30 x31 x52 x130 : Nat} (hw : ¬wp t = 3)
    (cont : Go k d t a n 238 (m + 1) 0 q [(2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (16, (wp t)), (19, x19), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (130, x130)] F) :
    Go k d t a (n + 5) 215 m 0 q [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (19, x19), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (130, x130)] (⟨0, 0, 215, m, .fence (.restricted .mbarInit), false⟩ :: ⟨0, 0, 217, m, .shfl, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.fence (pc := 215) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 216) (ns := [(rk k t.1)]) (w := (rk k t.1)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.shfl (pc := 217) h rfl rfl rfl (by omega) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 218) (ns := [(wp t), 3]) (w := (ind (¬wp t = 3))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.taken (pc := 219) h rfl rfl rfl (ind_ne.2 hw) ?_
  refine Go.sel (b' := [(2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (16, (wp t)), (19, x19), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (130, x130)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_h10 (h : Setup k d) {x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x19 x23 x24 x25 x27 x28 x30 x31 x52 x130 : Nat} (hw : wp t = 3) (hl : ¬ln t = el t)
    (cont : Go k d t a n 238 (m + 2) 0 { q with fl := decide (ln t = el t) } [(2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (16, (wp t)), (19, x19), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (130, x130)] F) :
    Go k d t a (n + 17) 215 m 0 q [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (19, x19), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (130, x130)] (⟨0, 0, 215, m, .fence (.restricted .mbarInit), false⟩ :: ⟨0, 0, 217, m, .shfl, false⟩ :: ⟨0, 0, 223, (m + 1), .elect, false⟩ :: ⟨0, 0, 231, (m + 2), .init (goAt 0) 32, true⟩ :: ⟨0, 0, 233, (m + 2), .init (askedAt 0) 32, true⟩ :: ⟨0, 0, 235, (m + 2), .init (goAt 1) 32, true⟩ :: ⟨0, 0, 237, (m + 2), .init (askedAt 1) 32, true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.fence (pc := 215) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 216) (ns := [(rk k t.1)]) (w := (rk k t.1)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.shfl (pc := 217) h rfl rfl rfl (by omega) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 218) (ns := [(wp t), 3]) (w := (ind (¬wp t = 3))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.past (pc := 219) h rfl rfl rfl (ind_zero (not_not_intro hw)) ?_
  refine Go.alu (pc := 220) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 221) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 222) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect0 (pc := 223) h rfl rfl rfl (by omega) rfl ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.past (pc := 224) h rfl rfl rfl (ind_zero hl) ?_
  refine Go.alu (pc := 225) (ns := [(el t)]) (w := (el t)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 226) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 227) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (16, (wp t)), (19, x19), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (130, x130)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_h11 (h : Setup k d) {x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x19 x23 x24 x25 x27 x28 x30 x31 x52 x130 : Nat} (hw : wp t = 3) (hl : ln t = el t)
    (cont : Go k d t a n 238 (m + 2) 0 { q with fl := decide (ln t = el t) } [(2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (16, (wp t)), (19, x19), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (130, x130)] F) :
    Go k d t a (n + 23) 215 m 0 q [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (19, x19), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (130, x130)] (⟨0, 0, 215, m, .fence (.restricted .mbarInit), false⟩ :: ⟨0, 0, 217, m, .shfl, false⟩ :: ⟨0, 0, 223, (m + 1), .elect, false⟩ :: ⟨0, 0, 231, (m + 2), .init (goAt 0) 32, true⟩ :: ⟨0, 0, 233, (m + 2), .init (askedAt 0) 32, true⟩ :: ⟨0, 0, 235, (m + 2), .init (goAt 1) 32, true⟩ :: ⟨0, 0, 237, (m + 2), .init (askedAt 1) 32, true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.fence (pc := 215) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 216) (ns := [(rk k t.1)]) (w := (rk k t.1)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.shfl (pc := 217) h rfl rfl rfl (by omega) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 218) (ns := [(wp t), 3]) (w := (ind (¬wp t = 3))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.past (pc := 219) h rfl rfl rfl (ind_zero (not_not_intro hw)) ?_
  refine Go.alu (pc := 220) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 221) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 222) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect0 (pc := 223) h rfl rfl rfl (by omega) rfl ?_
  refine Go.aluYes (pc := 224) (ns := [1]) (v := 1) h rfl rfl rfl rfl rfl rfl rfl (ind_ne.2 hl) ?_
  refine Go.alu (pc := 225) (ns := [(el t)]) (w := (el t)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 226) (ns := [1, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 227) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 228) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 229) (ns := [(adr (rk k t.1) 0), 304]) (w := (adr (rk k t.1) 304)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 230) (ns := [32]) (w := 32) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.init (pc := 231) (o := 304) (cnt := 32) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 232) (ns := [(adr (rk k t.1) 0), 320]) (w := (adr (rk k t.1) 320)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 233) (o := 320) (cnt := 32) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 234) (ns := [(adr (rk k t.1) 0), 312]) (w := (adr (rk k t.1) 312)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 235) (o := 312) (cnt := 32) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 236) (ns := [(adr (rk k t.1) 0), 328]) (w := (adr (rk k t.1) 328)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 237) (o := 328) (cnt := 32) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.sel (b' := [(2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (16, (wp t)), (19, x19), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (130, x130)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_i00 (h : Setup k d) {x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x23 x24 x25 x27 x28 x30 x31 x52 x130 : Nat} (hw : ¬wp t = 0)
    (cont : Go k d t a n 249 m 0 q [(2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (130, x130), (190, (ind (wp t = 2)))] F) :
    Go k d t a (n + 7) 238 m 0 q [(2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (19, 0), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (130, x130)] (⟨0, 0, 240, m, .fence (.restricted .mbarInit), false⟩ :: ⟨0, 0, 248, m, .fence (.restricted .mbarInit), false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.alu (pc := 238) (ns := [(wp t), 0]) (w := (ind (¬wp t = 0))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.alu (pc := 239) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.fence (pc := 240) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 241) (ns := [(ind (¬wp t = 0)), 1]) (w := 1) h rfl rfl rfl rfl rfl indOr1 ?_
  refine Go.taken (pc := 242) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 247) (ns := [(wp t), 2]) (w := (ind (wp t = 2))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.fence (pc := 248) h rfl rfl rfl (by omega) nofun ?_
  refine Go.sel (b' := [(2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (130, x130), (190, (ind (wp t = 2)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_i01 (h : Setup k d) {x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x23 x24 x25 x27 x28 x30 x31 x52 x130 : Nat} (hw : ¬wp t = 0)
    (cont : Go k d t a n 249 m 0 q [(2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (130, x130), (190, (ind (wp t = 2)))] F) :
    Go k d t a (n + 7) 238 m 0 q [(2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (19, 1), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (130, x130)] (⟨0, 0, 240, m, .fence (.restricted .mbarInit), false⟩ :: ⟨0, 0, 248, m, .fence (.restricted .mbarInit), false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.alu (pc := 238) (ns := [(wp t), 0]) (w := (ind (¬wp t = 0))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.alu (pc := 239) (ns := [1, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.fence (pc := 240) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 241) (ns := [(ind (¬wp t = 0)), 0]) (w := (ind (¬wp t = 0))) h rfl rfl rfl rfl rfl indOr0 ?_
  refine Go.taken (pc := 242) h rfl rfl rfl (ind_ne.2 hw) ?_
  refine Go.alu (pc := 247) (ns := [(wp t), 2]) (w := (ind (wp t = 2))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.fence (pc := 248) h rfl rfl rfl (by omega) nofun ?_
  refine Go.sel (b' := [(2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (130, x130), (190, (ind (wp t = 2)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_i10 (h : Setup k d) {x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x23 x24 x25 x27 x28 x30 x31 x52 x130 : Nat} (hw : wp t = 0)
    (cont : Go k d t a n 249 m 0 q [(2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (130, x130), (190, (ind (wp t = 2)))] F) :
    Go k d t a (n + 7) 238 m 0 q [(2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (19, 0), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (130, x130)] (⟨0, 0, 240, m, .fence (.restricted .mbarInit), false⟩ :: ⟨0, 0, 248, m, .fence (.restricted .mbarInit), false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.alu (pc := 238) (ns := [(wp t), 0]) (w := (ind (¬wp t = 0))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.alu (pc := 239) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.fence (pc := 240) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 241) (ns := [(ind (¬wp t = 0)), 1]) (w := 1) h rfl rfl rfl rfl rfl indOr1 ?_
  refine Go.taken (pc := 242) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 247) (ns := [(wp t), 2]) (w := (ind (wp t = 2))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.fence (pc := 248) h rfl rfl rfl (by omega) nofun ?_
  refine Go.sel (b' := [(2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (130, x130), (190, (ind (wp t = 2)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_i11 (h : Setup k d) {x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x23 x24 x25 x27 x28 x30 x31 x52 x130 : Nat} (hw : wp t = 0)
    (cont : Go k d t a n 249 m 0 q [(2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (130, x130), (190, (ind (wp t = 2)))] F) :
    Go k d t a (n + 11) 238 m 0 q [(2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (19, 1), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (130, x130)] (⟨0, 0, 240, m, .fence (.restricted .mbarInit), false⟩ :: ⟨0, 0, 246, m, .init doneAt 32, false⟩ :: ⟨0, 0, 248, m, .fence (.restricted .mbarInit), false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.alu (pc := 238) (ns := [(wp t), 0]) (w := (ind (¬wp t = 0))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.alu (pc := 239) (ns := [1, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.fence (pc := 240) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 241) (ns := [(ind (¬wp t = 0)), 0]) (w := (ind (¬wp t = 0))) h rfl rfl rfl rfl rfl indOr0 ?_
  refine Go.past (pc := 242) h rfl rfl rfl (ind_zero (not_not_intro hw)) ?_
  refine Go.alu (pc := 243) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 244) (ns := [(adr (rk k t.1) 0), 336]) (w := (adr (rk k t.1) 336)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 245) (ns := [32]) (w := 32) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.init (pc := 246) (o := 336) (cnt := 32) h rfl rfl rfl (by omega) nofun (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 247) (ns := [(wp t), 2]) (w := (ind (wp t = 2))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.fence (pc := 248) h rfl rfl rfl (by omega) nofun ?_
  refine Go.sel (b' := [(2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (130, x130), (190, (ind (wp t = 2)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_j00 (h : Setup k d) {x6 x7 x8 x9 x10 x11 x12 x13 x14 x27 x28 x30 x31 x52 x130 : Nat} (hw : wp t = 0) (hr : rk k t.1 = 0) (hx : cx k t.1 % 2 = 0) (hy : cy k t.1 % 2 = 0)
    (cont : Go k d t a n 280 (m + 1) 1 q [(6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (130, x130), (191, (cx k t.1)), (193, 5), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (197, 15), (198, 3)] F) :
    Go k d t a (n + 31) 249 m 0 q [(2, (cx k t.1)), (3, (cx k t.1 % 2)), (4, (cy k t.1 % 2)), (5, 0), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (130, x130), (190, (ind (wp t = 2)))] (⟨0, 0, 249, m, .clu true, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.cluArr (pc := 249) h rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 250) (ns := [(cx k t.1)]) (w := (cx k t.1)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 251) (ns := [5]) (w := 5) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 252) (ns := [5, ((rk k t.1) % 2)]) (w := 5) h rfl rfl rfl rfl rfl (by rw [hr]; rfl) ?_
  refine Go.alu (pc := 253) (ns := [(cx k t.1 % 2)]) (w := (cx k t.1 % 2)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 254) (ns := [(cy k t.1 % 2)]) (w := (cy k t.1 % 2)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 255) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 256) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 257) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 258) h rfl rfl rfl (ind_zero (by omega)) ?_
  refine Go.alu (pc := 259) (ns := [(wp t), 0]) (w := (ind (¬wp t = 0))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.alu (pc := 260) (ns := [(cx k t.1 % 2), 1]) (w := 0) h rfl rfl rfl rfl rfl ((a_gtu ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 261) (ns := [(cy k t.1 % 2), 0]) (w := 0) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 262) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 263) (ns := [0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 264) (ns := [1, 0, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 265) (ns := [(cy k t.1 % 2), 1]) (w := 1) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.alu (pc := 266) (ns := [0, 1]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 267) (ns := [0, 4, 0]) (w := 4) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 268) (ns := [4, 1]) (w := 5) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 269) (ns := [0, 2, 0]) (w := 2) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 270) (ns := [2, 5]) (w := 7) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 271) (ns := [0, 8, 0]) (w := 8) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 272) (ns := [8, 7]) (w := 15) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (130, x130), (191, (cx k t.1)), (193, 5), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (197, 15), (198, 0), (199, (ind (¬wp t = 0)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.past (pc := 273) h rfl rfl rfl (ind_zero (not_not_intro hw)) ?_
  refine Go.alu (pc := 274) (ns := [(cx k t.1 % 2), 4294967294]) (w := 0) h rfl rfl rfl rfl rfl (bitOff (by omega)) ?_
  refine Go.alu (pc := 275) (ns := [(cy k t.1 % 2), 1]) (w := 0) h rfl rfl rfl rfl rfl (shlLit (P := 2) (by decide) (by omega)) ?_
  refine Go.alu (pc := 276) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 277) (ns := [3]) (w := 3) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 278) (ns := [3, 0]) (w := 3) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 279) (ns := [3]) (w := 3) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (130, x130), (191, (cx k t.1)), (193, 5), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (197, 15), (198, 3)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_j01 (h : Setup k d) {x6 x7 x8 x9 x10 x11 x12 x13 x14 x27 x28 x30 x31 x52 x130 : Nat} (hw : wp t = 0) (hr : rk k t.1 = 1) (hx : cx k t.1 % 2 = 1) (hy : cy k t.1 % 2 = 0)
    (cont : Go k d t a n 280 (m + 1) 1 q [(6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (130, x130), (191, (cx k t.1)), (193, 10), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (197, 15), (198, 3)] F) :
    Go k d t a (n + 31) 249 m 0 q [(2, (cx k t.1)), (3, (cx k t.1 % 2)), (4, (cy k t.1 % 2)), (5, 0), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (130, x130), (190, (ind (wp t = 2)))] (⟨0, 0, 249, m, .clu true, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.cluArr (pc := 249) h rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 250) (ns := [(cx k t.1)]) (w := (cx k t.1)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 251) (ns := [5]) (w := 5) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 252) (ns := [5, ((rk k t.1) % 2)]) (w := 10) h rfl rfl rfl rfl rfl (by rw [hr]; rfl) ?_
  refine Go.alu (pc := 253) (ns := [(cx k t.1 % 2)]) (w := (cx k t.1 % 2)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 254) (ns := [(cy k t.1 % 2)]) (w := (cy k t.1 % 2)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 255) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 256) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 257) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 258) h rfl rfl rfl (ind_zero (by omega)) ?_
  refine Go.alu (pc := 259) (ns := [(wp t), 0]) (w := (ind (¬wp t = 0))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.alu (pc := 260) (ns := [(cx k t.1 % 2), 1]) (w := 0) h rfl rfl rfl rfl rfl ((a_gtu ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 261) (ns := [(cy k t.1 % 2), 0]) (w := 0) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 262) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 263) (ns := [0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 264) (ns := [1, 0, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 265) (ns := [(cy k t.1 % 2), 1]) (w := 1) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.alu (pc := 266) (ns := [0, 1]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 267) (ns := [0, 4, 0]) (w := 4) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 268) (ns := [4, 1]) (w := 5) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 269) (ns := [0, 2, 0]) (w := 2) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 270) (ns := [2, 5]) (w := 7) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 271) (ns := [0, 8, 0]) (w := 8) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 272) (ns := [8, 7]) (w := 15) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (130, x130), (191, (cx k t.1)), (193, 10), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (197, 15), (198, 0), (199, (ind (¬wp t = 0)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.past (pc := 273) h rfl rfl rfl (ind_zero (not_not_intro hw)) ?_
  refine Go.alu (pc := 274) (ns := [(cx k t.1 % 2), 4294967294]) (w := 0) h rfl rfl rfl rfl rfl (bitOff (by omega)) ?_
  refine Go.alu (pc := 275) (ns := [(cy k t.1 % 2), 1]) (w := 0) h rfl rfl rfl rfl rfl (shlLit (P := 2) (by decide) (by omega)) ?_
  refine Go.alu (pc := 276) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 277) (ns := [3]) (w := 3) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 278) (ns := [3, 0]) (w := 3) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 279) (ns := [3]) (w := 3) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (130, x130), (191, (cx k t.1)), (193, 10), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (197, 15), (198, 3)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_j02 (h : Setup k d) {x6 x7 x8 x9 x10 x11 x12 x13 x14 x27 x28 x30 x31 x52 x130 : Nat} (hw : wp t = 0) (hr : rk k t.1 = 2) (hx : cx k t.1 % 2 = 0) (hy : cy k t.1 % 2 = 1)
    (cont : Go k d t a n 280 (m + 1) 1 q [(6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (130, x130), (191, (cx k t.1)), (193, 5), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (197, 15), (198, 12)] F) :
    Go k d t a (n + 31) 249 m 0 q [(2, (cx k t.1)), (3, (cx k t.1 % 2)), (4, (cy k t.1 % 2)), (5, 0), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (130, x130), (190, (ind (wp t = 2)))] (⟨0, 0, 249, m, .clu true, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.cluArr (pc := 249) h rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 250) (ns := [(cx k t.1)]) (w := (cx k t.1)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 251) (ns := [5]) (w := 5) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 252) (ns := [5, ((rk k t.1) % 2)]) (w := 5) h rfl rfl rfl rfl rfl (by rw [hr]; rfl) ?_
  refine Go.alu (pc := 253) (ns := [(cx k t.1 % 2)]) (w := (cx k t.1 % 2)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 254) (ns := [(cy k t.1 % 2)]) (w := (cy k t.1 % 2)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 255) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 256) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 257) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 258) h rfl rfl rfl (ind_zero (by omega)) ?_
  refine Go.alu (pc := 259) (ns := [(wp t), 0]) (w := (ind (¬wp t = 0))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.alu (pc := 260) (ns := [(cx k t.1 % 2), 1]) (w := 0) h rfl rfl rfl rfl rfl ((a_gtu ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 261) (ns := [(cy k t.1 % 2), 0]) (w := 1) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.alu (pc := 262) (ns := [0, 1]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 263) (ns := [0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 264) (ns := [1, 0, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 265) (ns := [(cy k t.1 % 2), 1]) (w := 0) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 266) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 267) (ns := [0, 4, 0]) (w := 4) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 268) (ns := [4, 1]) (w := 5) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 269) (ns := [0, 2, 0]) (w := 2) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 270) (ns := [2, 5]) (w := 7) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 271) (ns := [0, 8, 0]) (w := 8) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 272) (ns := [8, 7]) (w := 15) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (130, x130), (191, (cx k t.1)), (193, 5), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (197, 15), (198, 0), (199, (ind (¬wp t = 0)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.past (pc := 273) h rfl rfl rfl (ind_zero (not_not_intro hw)) ?_
  refine Go.alu (pc := 274) (ns := [(cx k t.1 % 2), 4294967294]) (w := 0) h rfl rfl rfl rfl rfl (bitOff (by omega)) ?_
  refine Go.alu (pc := 275) (ns := [(cy k t.1 % 2), 1]) (w := 2) h rfl rfl rfl rfl rfl (shlLit (P := 2) (by decide) (by omega)) ?_
  refine Go.alu (pc := 276) (ns := [2, 0]) (w := 2) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 277) (ns := [3]) (w := 3) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 278) (ns := [3, 2]) (w := 12) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 279) (ns := [12]) (w := 12) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (130, x130), (191, (cx k t.1)), (193, 5), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (197, 15), (198, 12)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_j03 (h : Setup k d) {x6 x7 x8 x9 x10 x11 x12 x13 x14 x27 x28 x30 x31 x52 x130 : Nat} (hw : wp t = 0) (hr : rk k t.1 = 3) (hx : cx k t.1 % 2 = 1) (hy : cy k t.1 % 2 = 1)
    (cont : Go k d t a n 280 (m + 1) 1 q [(6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (130, x130), (191, (cx k t.1)), (193, 10), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (197, 15), (198, 12)] F) :
    Go k d t a (n + 31) 249 m 0 q [(2, (cx k t.1)), (3, (cx k t.1 % 2)), (4, (cy k t.1 % 2)), (5, 0), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (130, x130), (190, (ind (wp t = 2)))] (⟨0, 0, 249, m, .clu true, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.cluArr (pc := 249) h rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 250) (ns := [(cx k t.1)]) (w := (cx k t.1)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 251) (ns := [5]) (w := 5) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 252) (ns := [5, ((rk k t.1) % 2)]) (w := 10) h rfl rfl rfl rfl rfl (by rw [hr]; rfl) ?_
  refine Go.alu (pc := 253) (ns := [(cx k t.1 % 2)]) (w := (cx k t.1 % 2)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 254) (ns := [(cy k t.1 % 2)]) (w := (cy k t.1 % 2)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 255) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 256) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 257) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 258) h rfl rfl rfl (ind_zero (by omega)) ?_
  refine Go.alu (pc := 259) (ns := [(wp t), 0]) (w := (ind (¬wp t = 0))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.alu (pc := 260) (ns := [(cx k t.1 % 2), 1]) (w := 0) h rfl rfl rfl rfl rfl ((a_gtu ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 261) (ns := [(cy k t.1 % 2), 0]) (w := 1) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.alu (pc := 262) (ns := [0, 1]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 263) (ns := [0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 264) (ns := [1, 0, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 265) (ns := [(cy k t.1 % 2), 1]) (w := 0) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 266) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 267) (ns := [0, 4, 0]) (w := 4) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 268) (ns := [4, 1]) (w := 5) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 269) (ns := [0, 2, 0]) (w := 2) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 270) (ns := [2, 5]) (w := 7) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 271) (ns := [0, 8, 0]) (w := 8) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 272) (ns := [8, 7]) (w := 15) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (130, x130), (191, (cx k t.1)), (193, 10), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (197, 15), (198, 0), (199, (ind (¬wp t = 0)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.past (pc := 273) h rfl rfl rfl (ind_zero (not_not_intro hw)) ?_
  refine Go.alu (pc := 274) (ns := [(cx k t.1 % 2), 4294967294]) (w := 0) h rfl rfl rfl rfl rfl (bitOff (by omega)) ?_
  refine Go.alu (pc := 275) (ns := [(cy k t.1 % 2), 1]) (w := 2) h rfl rfl rfl rfl rfl (shlLit (P := 2) (by decide) (by omega)) ?_
  refine Go.alu (pc := 276) (ns := [2, 0]) (w := 2) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 277) (ns := [3]) (w := 3) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 278) (ns := [3, 2]) (w := 12) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 279) (ns := [12]) (w := 12) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (130, x130), (191, (cx k t.1)), (193, 10), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (197, 15), (198, 12)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_j10 (h : Setup k d) {x6 x7 x8 x9 x10 x11 x12 x13 x14 x27 x28 x30 x31 x52 x130 : Nat} (hw : wp t ≠ 0 ∧ wp t ≠ 2) (hr : rk k t.1 = 0) (hx : cx k t.1 % 2 = 0) (hy : cy k t.1 % 2 = 0)
    (cont : Go k d t a n 280 (m + 1) 1 q [(6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (130, x130), (191, (cx k t.1)), (193, 5), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (197, 15), (198, 0)] F) :
    Go k d t a (n + 25) 249 m 0 q [(2, (cx k t.1)), (3, (cx k t.1 % 2)), (4, (cy k t.1 % 2)), (5, 0), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (130, x130), (190, (ind (wp t = 2)))] (⟨0, 0, 249, m, .clu true, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.cluArr (pc := 249) h rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 250) (ns := [(cx k t.1)]) (w := (cx k t.1)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 251) (ns := [5]) (w := 5) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 252) (ns := [5, ((rk k t.1) % 2)]) (w := 5) h rfl rfl rfl rfl rfl (by rw [hr]; rfl) ?_
  refine Go.alu (pc := 253) (ns := [(cx k t.1 % 2)]) (w := (cx k t.1 % 2)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 254) (ns := [(cy k t.1 % 2)]) (w := (cy k t.1 % 2)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 255) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 256) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 257) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 258) h rfl rfl rfl (ind_zero (by omega)) ?_
  refine Go.alu (pc := 259) (ns := [(wp t), 0]) (w := (ind (¬wp t = 0))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.alu (pc := 260) (ns := [(cx k t.1 % 2), 1]) (w := 0) h rfl rfl rfl rfl rfl ((a_gtu ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 261) (ns := [(cy k t.1 % 2), 0]) (w := 0) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 262) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 263) (ns := [0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 264) (ns := [1, 0, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 265) (ns := [(cy k t.1 % 2), 1]) (w := 1) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.alu (pc := 266) (ns := [0, 1]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 267) (ns := [0, 4, 0]) (w := 4) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 268) (ns := [4, 1]) (w := 5) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 269) (ns := [0, 2, 0]) (w := 2) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 270) (ns := [2, 5]) (w := 7) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 271) (ns := [0, 8, 0]) (w := 8) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 272) (ns := [8, 7]) (w := 15) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (130, x130), (191, (cx k t.1)), (193, 5), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (197, 15), (198, 0), (199, (ind (¬wp t = 0)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.taken (pc := 273) h rfl rfl rfl (ind_ne.2 (by omega)) ?_
  refine Go.sel (b' := [(6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (130, x130), (191, (cx k t.1)), (193, 5), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (197, 15), (198, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_j11 (h : Setup k d) {x6 x7 x8 x9 x10 x11 x12 x13 x14 x27 x28 x30 x31 x52 x130 : Nat} (hw : wp t ≠ 0 ∧ wp t ≠ 2) (hr : rk k t.1 = 1) (hx : cx k t.1 % 2 = 1) (hy : cy k t.1 % 2 = 0)
    (cont : Go k d t a n 280 (m + 1) 1 q [(6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (130, x130), (191, (cx k t.1)), (193, 10), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (197, 15), (198, 0)] F) :
    Go k d t a (n + 25) 249 m 0 q [(2, (cx k t.1)), (3, (cx k t.1 % 2)), (4, (cy k t.1 % 2)), (5, 0), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (130, x130), (190, (ind (wp t = 2)))] (⟨0, 0, 249, m, .clu true, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.cluArr (pc := 249) h rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 250) (ns := [(cx k t.1)]) (w := (cx k t.1)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 251) (ns := [5]) (w := 5) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 252) (ns := [5, ((rk k t.1) % 2)]) (w := 10) h rfl rfl rfl rfl rfl (by rw [hr]; rfl) ?_
  refine Go.alu (pc := 253) (ns := [(cx k t.1 % 2)]) (w := (cx k t.1 % 2)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 254) (ns := [(cy k t.1 % 2)]) (w := (cy k t.1 % 2)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 255) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 256) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 257) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 258) h rfl rfl rfl (ind_zero (by omega)) ?_
  refine Go.alu (pc := 259) (ns := [(wp t), 0]) (w := (ind (¬wp t = 0))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.alu (pc := 260) (ns := [(cx k t.1 % 2), 1]) (w := 0) h rfl rfl rfl rfl rfl ((a_gtu ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 261) (ns := [(cy k t.1 % 2), 0]) (w := 0) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 262) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 263) (ns := [0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 264) (ns := [1, 0, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 265) (ns := [(cy k t.1 % 2), 1]) (w := 1) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.alu (pc := 266) (ns := [0, 1]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 267) (ns := [0, 4, 0]) (w := 4) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 268) (ns := [4, 1]) (w := 5) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 269) (ns := [0, 2, 0]) (w := 2) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 270) (ns := [2, 5]) (w := 7) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 271) (ns := [0, 8, 0]) (w := 8) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 272) (ns := [8, 7]) (w := 15) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (130, x130), (191, (cx k t.1)), (193, 10), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (197, 15), (198, 0), (199, (ind (¬wp t = 0)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.taken (pc := 273) h rfl rfl rfl (ind_ne.2 (by omega)) ?_
  refine Go.sel (b' := [(6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (130, x130), (191, (cx k t.1)), (193, 10), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (197, 15), (198, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_j12 (h : Setup k d) {x6 x7 x8 x9 x10 x11 x12 x13 x14 x27 x28 x30 x31 x52 x130 : Nat} (hw : wp t ≠ 0 ∧ wp t ≠ 2) (hr : rk k t.1 = 2) (hx : cx k t.1 % 2 = 0) (hy : cy k t.1 % 2 = 1)
    (cont : Go k d t a n 280 (m + 1) 1 q [(6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (130, x130), (191, (cx k t.1)), (193, 5), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (197, 15), (198, 0)] F) :
    Go k d t a (n + 25) 249 m 0 q [(2, (cx k t.1)), (3, (cx k t.1 % 2)), (4, (cy k t.1 % 2)), (5, 0), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (130, x130), (190, (ind (wp t = 2)))] (⟨0, 0, 249, m, .clu true, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.cluArr (pc := 249) h rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 250) (ns := [(cx k t.1)]) (w := (cx k t.1)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 251) (ns := [5]) (w := 5) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 252) (ns := [5, ((rk k t.1) % 2)]) (w := 5) h rfl rfl rfl rfl rfl (by rw [hr]; rfl) ?_
  refine Go.alu (pc := 253) (ns := [(cx k t.1 % 2)]) (w := (cx k t.1 % 2)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 254) (ns := [(cy k t.1 % 2)]) (w := (cy k t.1 % 2)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 255) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 256) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 257) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 258) h rfl rfl rfl (ind_zero (by omega)) ?_
  refine Go.alu (pc := 259) (ns := [(wp t), 0]) (w := (ind (¬wp t = 0))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.alu (pc := 260) (ns := [(cx k t.1 % 2), 1]) (w := 0) h rfl rfl rfl rfl rfl ((a_gtu ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 261) (ns := [(cy k t.1 % 2), 0]) (w := 1) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.alu (pc := 262) (ns := [0, 1]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 263) (ns := [0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 264) (ns := [1, 0, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 265) (ns := [(cy k t.1 % 2), 1]) (w := 0) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 266) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 267) (ns := [0, 4, 0]) (w := 4) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 268) (ns := [4, 1]) (w := 5) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 269) (ns := [0, 2, 0]) (w := 2) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 270) (ns := [2, 5]) (w := 7) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 271) (ns := [0, 8, 0]) (w := 8) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 272) (ns := [8, 7]) (w := 15) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (130, x130), (191, (cx k t.1)), (193, 5), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (197, 15), (198, 0), (199, (ind (¬wp t = 0)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.taken (pc := 273) h rfl rfl rfl (ind_ne.2 (by omega)) ?_
  refine Go.sel (b' := [(6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (130, x130), (191, (cx k t.1)), (193, 5), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (197, 15), (198, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_j13 (h : Setup k d) {x6 x7 x8 x9 x10 x11 x12 x13 x14 x27 x28 x30 x31 x52 x130 : Nat} (hw : wp t ≠ 0 ∧ wp t ≠ 2) (hr : rk k t.1 = 3) (hx : cx k t.1 % 2 = 1) (hy : cy k t.1 % 2 = 1)
    (cont : Go k d t a n 280 (m + 1) 1 q [(6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (130, x130), (191, (cx k t.1)), (193, 10), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (197, 15), (198, 0)] F) :
    Go k d t a (n + 25) 249 m 0 q [(2, (cx k t.1)), (3, (cx k t.1 % 2)), (4, (cy k t.1 % 2)), (5, 0), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (130, x130), (190, (ind (wp t = 2)))] (⟨0, 0, 249, m, .clu true, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.cluArr (pc := 249) h rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 250) (ns := [(cx k t.1)]) (w := (cx k t.1)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 251) (ns := [5]) (w := 5) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 252) (ns := [5, ((rk k t.1) % 2)]) (w := 10) h rfl rfl rfl rfl rfl (by rw [hr]; rfl) ?_
  refine Go.alu (pc := 253) (ns := [(cx k t.1 % 2)]) (w := (cx k t.1 % 2)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 254) (ns := [(cy k t.1 % 2)]) (w := (cy k t.1 % 2)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 255) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 256) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 257) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 258) h rfl rfl rfl (ind_zero (by omega)) ?_
  refine Go.alu (pc := 259) (ns := [(wp t), 0]) (w := (ind (¬wp t = 0))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.alu (pc := 260) (ns := [(cx k t.1 % 2), 1]) (w := 0) h rfl rfl rfl rfl rfl ((a_gtu ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 261) (ns := [(cy k t.1 % 2), 0]) (w := 1) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.alu (pc := 262) (ns := [0, 1]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 263) (ns := [0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 264) (ns := [1, 0, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 265) (ns := [(cy k t.1 % 2), 1]) (w := 0) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 266) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 267) (ns := [0, 4, 0]) (w := 4) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 268) (ns := [4, 1]) (w := 5) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 269) (ns := [0, 2, 0]) (w := 2) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 270) (ns := [2, 5]) (w := 7) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 271) (ns := [0, 8, 0]) (w := 8) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 272) (ns := [8, 7]) (w := 15) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (130, x130), (191, (cx k t.1)), (193, 10), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (197, 15), (198, 0), (199, (ind (¬wp t = 0)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.taken (pc := 273) h rfl rfl rfl (ind_ne.2 (by omega)) ?_
  refine Go.sel (b' := [(6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (130, x130), (191, (cx k t.1)), (193, 10), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (197, 15), (198, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_j20 (h : Setup k d) {x6 x7 x8 x9 x10 x11 x12 x13 x14 x27 x28 x30 x31 x52 x130 : Nat} (hw : wp t = 2) (hr : rk k t.1 = 0) (hx : cx k t.1 % 2 = 0) (hy : cy k t.1 % 2 = 0)
    (cont : Go k d t a n 280 (m + 1) 1 q [(6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (130, x130), (191, (cx k t.1)), (193, 5), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (197, 0), (198, 0)] F) :
    Go k d t a (n + 10) 249 m 0 q [(2, (cx k t.1)), (3, (cx k t.1 % 2)), (4, (cy k t.1 % 2)), (5, 0), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (130, x130), (190, (ind (wp t = 2)))] (⟨0, 0, 249, m, .clu true, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.cluArr (pc := 249) h rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 250) (ns := [(cx k t.1)]) (w := (cx k t.1)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 251) (ns := [5]) (w := 5) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 252) (ns := [5, ((rk k t.1) % 2)]) (w := 5) h rfl rfl rfl rfl rfl (by rw [hr]; rfl) ?_
  refine Go.alu (pc := 253) (ns := [(cx k t.1 % 2)]) (w := (cx k t.1 % 2)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 254) (ns := [(cy k t.1 % 2)]) (w := (cy k t.1 % 2)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 255) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 256) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 257) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 258) h rfl rfl rfl (ind_ne.2 hw) ?_
  refine Go.sel (b' := [(6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (130, x130), (191, (cx k t.1)), (193, 5), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (197, 0), (198, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_j21 (h : Setup k d) {x6 x7 x8 x9 x10 x11 x12 x13 x14 x27 x28 x30 x31 x52 x130 : Nat} (hw : wp t = 2) (hr : rk k t.1 = 1) (hx : cx k t.1 % 2 = 1) (hy : cy k t.1 % 2 = 0)
    (cont : Go k d t a n 280 (m + 1) 1 q [(6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (130, x130), (191, (cx k t.1)), (193, 10), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (197, 0), (198, 0)] F) :
    Go k d t a (n + 10) 249 m 0 q [(2, (cx k t.1)), (3, (cx k t.1 % 2)), (4, (cy k t.1 % 2)), (5, 0), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (130, x130), (190, (ind (wp t = 2)))] (⟨0, 0, 249, m, .clu true, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.cluArr (pc := 249) h rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 250) (ns := [(cx k t.1)]) (w := (cx k t.1)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 251) (ns := [5]) (w := 5) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 252) (ns := [5, ((rk k t.1) % 2)]) (w := 10) h rfl rfl rfl rfl rfl (by rw [hr]; rfl) ?_
  refine Go.alu (pc := 253) (ns := [(cx k t.1 % 2)]) (w := (cx k t.1 % 2)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 254) (ns := [(cy k t.1 % 2)]) (w := (cy k t.1 % 2)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 255) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 256) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 257) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 258) h rfl rfl rfl (ind_ne.2 hw) ?_
  refine Go.sel (b' := [(6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (130, x130), (191, (cx k t.1)), (193, 10), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (197, 0), (198, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_j22 (h : Setup k d) {x6 x7 x8 x9 x10 x11 x12 x13 x14 x27 x28 x30 x31 x52 x130 : Nat} (hw : wp t = 2) (hr : rk k t.1 = 2) (hx : cx k t.1 % 2 = 0) (hy : cy k t.1 % 2 = 1)
    (cont : Go k d t a n 280 (m + 1) 1 q [(6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (130, x130), (191, (cx k t.1)), (193, 5), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (197, 0), (198, 0)] F) :
    Go k d t a (n + 10) 249 m 0 q [(2, (cx k t.1)), (3, (cx k t.1 % 2)), (4, (cy k t.1 % 2)), (5, 0), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (130, x130), (190, (ind (wp t = 2)))] (⟨0, 0, 249, m, .clu true, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.cluArr (pc := 249) h rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 250) (ns := [(cx k t.1)]) (w := (cx k t.1)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 251) (ns := [5]) (w := 5) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 252) (ns := [5, ((rk k t.1) % 2)]) (w := 5) h rfl rfl rfl rfl rfl (by rw [hr]; rfl) ?_
  refine Go.alu (pc := 253) (ns := [(cx k t.1 % 2)]) (w := (cx k t.1 % 2)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 254) (ns := [(cy k t.1 % 2)]) (w := (cy k t.1 % 2)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 255) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 256) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 257) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 258) h rfl rfl rfl (ind_ne.2 hw) ?_
  refine Go.sel (b' := [(6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (130, x130), (191, (cx k t.1)), (193, 5), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (197, 0), (198, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_j23 (h : Setup k d) {x6 x7 x8 x9 x10 x11 x12 x13 x14 x27 x28 x30 x31 x52 x130 : Nat} (hw : wp t = 2) (hr : rk k t.1 = 3) (hx : cx k t.1 % 2 = 1) (hy : cy k t.1 % 2 = 1)
    (cont : Go k d t a n 280 (m + 1) 1 q [(6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (130, x130), (191, (cx k t.1)), (193, 10), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (197, 0), (198, 0)] F) :
    Go k d t a (n + 10) 249 m 0 q [(2, (cx k t.1)), (3, (cx k t.1 % 2)), (4, (cy k t.1 % 2)), (5, 0), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (130, x130), (190, (ind (wp t = 2)))] (⟨0, 0, 249, m, .clu true, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.cluArr (pc := 249) h rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 250) (ns := [(cx k t.1)]) (w := (cx k t.1)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 251) (ns := [5]) (w := 5) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 252) (ns := [5, ((rk k t.1) % 2)]) (w := 10) h rfl rfl rfl rfl rfl (by rw [hr]; rfl) ?_
  refine Go.alu (pc := 253) (ns := [(cx k t.1 % 2)]) (w := (cx k t.1 % 2)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 254) (ns := [(cy k t.1 % 2)]) (w := (cy k t.1 % 2)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 255) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 256) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 257) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 258) h rfl rfl rfl (ind_ne.2 hw) ?_
  refine Go.sel (b' := [(6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (130, x130), (191, (cx k t.1)), (193, 10), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (197, 0), (198, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_k1 (h : Setup k d) {x8 x9 x11 x12 x13 x14 x23 x24 x25 x27 x28 x30 x31 x52 x130 x193 x194 x195 x197 x198 : Nat} (ht : turned k)
    (cont : Go k d t a n 360 (m + 1) 2 q [(8, x8), (9, x9), (10, 262144), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (130, x130), (191, (cx k t.1)), (193, x193), (194, x194), (195, x195), (197, x197), (198, x198), (217, (across2 k t.1 (fun _ => 0) 0)), (218, 0), (219, 0), (221, (down2 k t.1 (fun _ => 0) 0)), (278, (field k 1968 4)), (296, (ind (¬wp t = 2)))] F) :
    Go k d t a (n + 26) 280 m 1 q [(6, (cy k t.1)), (7, 0), (8, x8), (9, x9), (10, 262144), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (130, x130), (191, (cx k t.1)), (193, x193), (194, x194), (195, x195), (197, x197), (198, x198)] (⟨0, 0, 359, m, .clu false, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have htd := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  have ho : field k 1968 4 = 1 := by rw [h.host.order]; simp [ht]
  have hh := h.half
  obtain ⟨gx, gy, hg, -, -, -, -, h5, h6⟩ := h.grid
  have hpl := h.place t.1.isLt; have h7 := hpl.2.1; have h8 := hpl.2.2.1; rw [hg] at h7 h8; simp only at h7 h8
  refine Go.alu (pc := 280) (ns := [(cy k t.1)]) (w := (cy k t.1)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 281) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.known (pc := 282) (o := 1956) (z := 0) h rfl rfl rfl rfl (by decide) (by decide) h.host.swizzle ?_
  refine Go.alu (pc := 283) (ns := [0, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 284) (ns := [(cx k t.1)]) (w := (cx k t.1)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 285) h rfl rfl rfl (by decide) ?_
  refine Go.known (pc := 340) (o := 1968) (z := (field k 1968 4)) h rfl rfl rfl rfl (by decide) (by decide) rfl ?_
  refine Go.alu (pc := 341) (ns := [(field k 1968 4), 1]) (w := 0) h rfl rfl rfl rfl rfl (by rw [ho]; rfl) ?_
  refine Go.past (pc := 342) h rfl rfl rfl rfl ?_
  refine Go.known (pc := 343) (o := 1952) (z := 0) h rfl rfl rfl rfl (by decide) (by decide) hh.2.2.2.2.2 ?_
  refine Go.known4 (pc := 344) (o := 1936) (z0 := 2147483648) (z1 := 0) (z2 := 2) (z3 := 2147483648) h rfl rfl rfl rfl (by decide) (by decide) hh.2.1 hh.2.2.1 hh.2.2.2.1 hh.2.2.2.2.1 ?_
  refine Go.known (pc := 345) (o := 1932) (z := 2) h rfl rfl rfl rfl (by decide) (by decide) hh.1 ?_
  refine Go.alu (pc := 346) (ns := [2, 1]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 347) (ns := [(cx k t.1), 2147483648]) (w := (cx k t.1 / 2)) h rfl rfl rfl rfl rfl (half (by omega)) ?_
  refine Go.alu (pc := 348) (ns := [(cx k t.1 / 2), 0]) (w := (cx k t.1 / 2)) h rfl rfl rfl rfl rfl ((a_shr_div (P := 1) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 349) (ns := [(cx k t.1), (cx k t.1 / 2), 0]) (w := (cx k t.1 / 2)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 350) (ns := [2, 1]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 351) (ns := [(cy k t.1), 2147483648]) (w := (cy k t.1 / 2)) h rfl rfl rfl rfl rfl (half (by omega)) ?_
  refine Go.alu (pc := 352) (ns := [(cy k t.1 / 2), 0]) (w := (cy k t.1 / 2)) h rfl rfl rfl rfl rfl ((a_shr_div (P := 1) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 353) (ns := [(cy k t.1), (cy k t.1 / 2), 0]) (w := (cy k t.1 / 2)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 354) (ns := [(cy k t.1 / 2), (cx k t.1 / 2)]) (w := (ofInt 32 ((cy k t.1 / 2 : Nat) - (cx k t.1 / 2 : Nat) : Int))) h rfl rfl rfl rfl rfl (a_sub ..) ?_
  refine Go.alu (pc := 355) (ns := [(ofInt 32 ((cy k t.1 / 2 : Nat) - (cx k t.1 / 2 : Nat) : Int)), 2, (cx k t.1)]) (w := (down2 k t.1 (fun _ => 0) 0)) h rfl rfl rfl rfl rfl ((turnd rfl (by omega)).trans (by simp only [down2, corner, ht, ite_true]; omega)) ?_
  refine Go.alu (pc := 356) (ns := [(cx k t.1 / 2), (cy k t.1 / 2)]) (w := (ofInt 32 ((cx k t.1 / 2 : Nat) - (cy k t.1 / 2 : Nat) : Int))) h rfl rfl rfl rfl rfl (a_sub ..) ?_
  refine Go.alu (pc := 357) (ns := [(ofInt 32 ((cx k t.1 / 2 : Nat) - (cy k t.1 / 2 : Nat) : Int)), 2, (cy k t.1)]) (w := (across2 k t.1 (fun _ => 0) 0)) h rfl rfl rfl rfl rfl ((turnd rfl (by omega)).trans (by simp only [across2, corner, ht, ite_true]; omega)) ?_
  refine Go.sel (b' := [(8, x8), (9, x9), (10, 262144), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (130, x130), (191, (cx k t.1)), (193, x193), (194, x194), (195, x195), (197, x197), (198, x198), (217, (across2 k t.1 (fun _ => 0) 0)), (218, 0), (219, 0), (221, (down2 k t.1 (fun _ => 0) 0)), (278, (field k 1968 4))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 358) (ns := [(wp t), 2]) (w := (ind (¬wp t = 2))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.cluWait (pc := 359) h rfl rfl rfl (by omega) ?_
  refine Go.sel (b' := [(8, x8), (9, x9), (10, 262144), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (130, x130), (191, (cx k t.1)), (193, x193), (194, x194), (195, x195), (197, x197), (198, x198), (217, (across2 k t.1 (fun _ => 0) 0)), (218, 0), (219, 0), (221, (down2 k t.1 (fun _ => 0) 0)), (278, (field k 1968 4)), (296, (ind (¬wp t = 2)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_k0 (h : Setup k d) {x8 x9 x11 x12 x13 x14 x23 x24 x25 x27 x28 x30 x31 x52 x130 x193 x194 x195 x197 x198 : Nat} (ht : ¬turned k)
    (cont : Go k d t a n 360 (m + 1) 2 q [(8, x8), (9, x9), (10, 262144), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (130, x130), (191, (cx k t.1)), (193, x193), (194, x194), (195, x195), (197, x197), (198, x198), (217, (across2 k t.1 (fun _ => 0) 0)), (218, 0), (219, 0), (221, (down2 k t.1 (fun _ => 0) 0)), (278, (field k 1968 4)), (296, (ind (¬wp t = 2)))] F) :
    Go k d t a (n + 11) 280 m 1 q [(6, (cy k t.1)), (7, 0), (8, x8), (9, x9), (10, 262144), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (130, x130), (191, (cx k t.1)), (193, x193), (194, x194), (195, x195), (197, x197), (198, x198)] (⟨0, 0, 359, m, .clu false, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have htd := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  have ho : field k 1968 4 = 0 := by rw [h.host.order]; simp [ht]
  have hh := h.half
  obtain ⟨gx, gy, hg, -, -, -, -, h5, h6⟩ := h.grid
  have hpl := h.place t.1.isLt; have h7 := hpl.2.1; have h8 := hpl.2.2.1; rw [hg] at h7 h8; simp only at h7 h8
  have e1 : cx k t.1 = down2 k t.1 (fun _ => 0) 0 := (by simp only [down2, corner, ht, ite_false]; omega)
  have e2 : cy k t.1 = across2 k t.1 (fun _ => 0) 0 := (by simp only [across2, corner, ht, ite_false]; omega)
  refine Go.alu (pc := 280) (ns := [(cy k t.1)]) (w := (cy k t.1)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 281) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.known (pc := 282) (o := 1956) (z := 0) h rfl rfl rfl rfl (by decide) (by decide) h.host.swizzle ?_
  refine Go.alu (pc := 283) (ns := [0, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 284) (ns := [(cx k t.1)]) (w := (cx k t.1)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 285) h rfl rfl rfl (by decide) ?_
  refine Go.known (pc := 340) (o := 1968) (z := (field k 1968 4)) h rfl rfl rfl rfl (by decide) (by decide) rfl ?_
  refine Go.alu (pc := 341) (ns := [(field k 1968 4), 1]) (w := 1) h rfl rfl rfl rfl rfl (by rw [ho]; rfl) ?_
  refine Go.taken (pc := 342) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(8, x8), (9, x9), (10, 262144), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (130, x130), (191, (cx k t.1)), (193, x193), (194, x194), (195, x195), (197, x197), (198, x198), (217, (across2 k t.1 (fun _ => 0) 0)), (218, 0), (219, 0), (221, (down2 k t.1 (fun _ => 0) 0)), (278, (field k 1968 4))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, congrArg some e2, rfl, rfl, congrArg some e1, rfl, trivial⟩ ?_
  refine Go.alu (pc := 358) (ns := [(wp t), 2]) (w := (ind (¬wp t = 2))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.cluWait (pc := 359) h rfl rfl rfl (by omega) ?_
  refine Go.sel (b' := [(8, x8), (9, x9), (10, 262144), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (130, x130), (191, (cx k t.1)), (193, x193), (194, x194), (195, x195), (197, x197), (198, x198), (217, (across2 k t.1 (fun _ => 0) 0)), (218, 0), (219, 0), (221, (down2 k t.1 (fun _ => 0) 0)), (278, (field k 1968 4)), (296, (ind (¬wp t = 2)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

end
end Lachesis.GemmListener
