import Kernels.GemmListener.OpenBase

/-! # The opening, line by line

Written by `scripts/opening.py`. -/

namespace Lachesis.GemmListener
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {a : Nat → Nat} {n m : Nat} {q : St} {F : List Entry}

theorem open_a0 (h : Setup k d) (hl : ¬ln t = el t)
    (cont : Go k d t a n 33 (m + 2) 0 { q with fl := decide (ln t = el t) } [(1, (rk k t.1)), (2, (cx k t.1)), (3, (cx k t.1 % 2)), (4, (cy k t.1 % 2)), (5, 0), (6, (cy k t.1)), (7, 0), (8, k.grid.1), (9, k.grid.2.1), (10, 262144), (11, (field k 4 4)), (12, (field k 8 4)), (13, (field k 12 4)), (14, t.2.val), (15, (wp t)), (16, (wp t)), (20, 0), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, (field k 1280 8)), (28, (field k 1288 1)), (30, (field k 1296 8)), (31, (field k 1304 1))] F) :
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
  refine Go.sel (b' := [(1, (rk k t.1)), (2, (cx k t.1)), (3, (cx k t.1 % 2)), (4, (cy k t.1 % 2)), (5, 0), (6, (cy k t.1)), (7, 0), (8, k.grid.1), (9, k.grid.2.1), (10, 262144), (11, (field k 4 4)), (12, (field k 8 4)), (13, (field k 12 4)), (14, t.2.val), (15, (wp t)), (16, (wp t)), (20, 0), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, (field k 1280 8)), (28, (field k 1288 1)), (30, (field k 1296 8)), (31, (field k 1304 1)), (34, 1)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.taken (pc := 24) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(1, (rk k t.1)), (2, (cx k t.1)), (3, (cx k t.1 % 2)), (4, (cy k t.1 % 2)), (5, 0), (6, (cy k t.1)), (7, 0), (8, k.grid.1), (9, k.grid.2.1), (10, 262144), (11, (field k 4 4)), (12, (field k 8 4)), (13, (field k 12 4)), (14, t.2.val), (15, (wp t)), (16, (wp t)), (20, 0), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, (field k 1280 8)), (28, (field k 1288 1)), (30, (field k 1296 8)), (31, (field k 1304 1))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_a10 (h : Setup k d) (hl : ln t = el t) (hw : ¬wp t = 1)
    (cont : Go k d t a n 33 (m + 2) 0 { q with fl := decide (ln t = el t) } [(1, (rk k t.1)), (2, (cx k t.1)), (3, (cx k t.1 % 2)), (4, (cy k t.1 % 2)), (5, 0), (6, (cy k t.1)), (7, 0), (8, k.grid.1), (9, k.grid.2.1), (10, 262144), (11, (field k 4 4)), (12, (field k 8 4)), (13, (field k 12 4)), (14, t.2.val), (15, (wp t)), (16, (wp t)), (20, 1), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, (field k 1280 8)), (28, (field k 1288 1)), (30, (field k 1296 8)), (31, (field k 1304 1))] F) :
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
  refine Go.sel (b' := [(1, (rk k t.1)), (2, (cx k t.1)), (3, (cx k t.1 % 2)), (4, (cy k t.1 % 2)), (5, 0), (6, (cy k t.1)), (7, 0), (8, k.grid.1), (9, k.grid.2.1), (10, 262144), (11, (field k 4 4)), (12, (field k 8 4)), (13, (field k 12 4)), (14, t.2.val), (15, (wp t)), (16, (wp t)), (20, 1), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, (field k 1280 8)), (28, (field k 1288 1)), (30, (field k 1296 8)), (31, (field k 1304 1)), (34, (ind (¬wp t = 1)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.taken (pc := 24) h rfl rfl rfl (ind_ne.2 hw) ?_
  refine Go.sel (b' := [(1, (rk k t.1)), (2, (cx k t.1)), (3, (cx k t.1 % 2)), (4, (cy k t.1 % 2)), (5, 0), (6, (cy k t.1)), (7, 0), (8, k.grid.1), (9, k.grid.2.1), (10, 262144), (11, (field k 4 4)), (12, (field k 8 4)), (13, (field k 12 4)), (14, t.2.val), (15, (wp t)), (16, (wp t)), (20, 1), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, (field k 1280 8)), (28, (field k 1288 1)), (30, (field k 1296 8)), (31, (field k 1304 1))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_a11 (h : Setup k d) (hl : ln t = el t) (hw : wp t = 1)
    (cont : Go k d t a n 33 (m + 2) 0 { q with fl := decide (ln t = el t) } [(1, (rk k t.1)), (2, (cx k t.1)), (3, (cx k t.1 % 2)), (4, (cy k t.1 % 2)), (5, 0), (6, (cy k t.1)), (7, 0), (8, k.grid.1), (9, k.grid.2.1), (10, 262144), (11, (field k 4 4)), (12, (field k 8 4)), (13, (field k 12 4)), (14, t.2.val), (15, (wp t)), (16, (wp t)), (20, 1), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, (field k 1280 8)), (28, (field k 1288 1)), (30, (field k 1296 8)), (31, (field k 1304 1))] F) :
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
  refine Go.sel (b' := [(1, (rk k t.1)), (2, (cx k t.1)), (3, (cx k t.1 % 2)), (4, (cy k t.1 % 2)), (5, 0), (6, (cy k t.1)), (7, 0), (8, k.grid.1), (9, k.grid.2.1), (10, 262144), (11, (field k 4 4)), (12, (field k 8 4)), (13, (field k 12 4)), (14, t.2.val), (15, (wp t)), (16, (wp t)), (20, 1), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, (field k 1280 8)), (28, (field k 1288 1)), (30, (field k 1296 8)), (31, (field k 1304 1)), (34, (ind (¬wp t = 1)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.past (pc := 24) h rfl rfl rfl (ind_zero (not_not_intro hw)) ?_
  refine Go.alu (pc := 25) (ns := [262144, 0]) (w := 262144) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 26) (ns := [262144, 16777216]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 27) (ns := [262144, 4398046511104]) (w := 4398046773248) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 28) (ns := [4398046773248, 18446744073709551615, 1]) (w := 4398046773248) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 29) (ns := [4398046773248, 128]) (w := 4398046773376) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.prefetch (pc := 30) (o := 128) h rfl rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 31) (ns := [4398046773248, 384]) (w := 4398046773632) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.prefetch (pc := 32) (o := 384) h rfl rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(1, (rk k t.1)), (2, (cx k t.1)), (3, (cx k t.1 % 2)), (4, (cy k t.1 % 2)), (5, 0), (6, (cy k t.1)), (7, 0), (8, k.grid.1), (9, k.grid.2.1), (10, 262144), (11, (field k 4 4)), (12, (field k 8 4)), (13, (field k 12 4)), (14, t.2.val), (15, (wp t)), (16, (wp t)), (20, 1), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, (field k 1280 8)), (28, (field k 1288 1)), (30, (field k 1296 8)), (31, (field k 1304 1))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_b0 (h : Setup k d) {x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x23 x24 x25 x27 x28 x30 x31 : Nat} 
    (cont : Go k d t a n 45 m 0 q [(1, x1), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, 262144), (11, x11), (12, x12), (13, x13), (14, x14), (15, x15), (16, (wp t)), (20, 0), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31)] F) :
    Go k d t a (n + 4) 33 m 0 q [(1, x1), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, 262144), (11, x11), (12, x12), (13, x13), (14, x14), (15, x15), (16, (wp t)), (20, 0), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31)] F := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.alu (pc := 33) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 34) (ns := [(wp t), 3]) (w := (ind (¬wp t = 3))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.alu (pc := 35) (ns := [(ind (¬wp t = 3)), 1]) (w := 1) h rfl rfl rfl rfl rfl indOr1 ?_
  refine Go.taken (pc := 36) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(1, x1), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, 262144), (11, x11), (12, x12), (13, x13), (14, x14), (15, x15), (16, (wp t)), (20, 0), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_b10 (h : Setup k d) {x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x23 x24 x25 x27 x28 x30 x31 : Nat} (hw : ¬wp t = 3)
    (cont : Go k d t a n 45 m 0 q [(1, x1), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, 262144), (11, x11), (12, x12), (13, x13), (14, x14), (15, x15), (16, (wp t)), (20, 1), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31)] F) :
    Go k d t a (n + 4) 33 m 0 q [(1, x1), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, 262144), (11, x11), (12, x12), (13, x13), (14, x14), (15, x15), (16, (wp t)), (20, 1), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31)] F := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.alu (pc := 33) (ns := [1, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 34) (ns := [(wp t), 3]) (w := (ind (¬wp t = 3))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.alu (pc := 35) (ns := [(ind (¬wp t = 3)), 0]) (w := (ind (¬wp t = 3))) h rfl rfl rfl rfl rfl indOr0 ?_
  refine Go.taken (pc := 36) h rfl rfl rfl (ind_ne.2 hw) ?_
  refine Go.sel (b' := [(1, x1), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, 262144), (11, x11), (12, x12), (13, x13), (14, x14), (15, x15), (16, (wp t)), (20, 1), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_b11 (h : Setup k d) {x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x23 x24 x25 x27 x28 x30 x31 : Nat} (hw : wp t = 3)
    (cont : Go k d t a n 45 m 0 q [(1, x1), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, 262144), (11, x11), (12, x12), (13, x13), (14, x14), (15, x15), (16, (wp t)), (20, 1), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31)] F) :
    Go k d t a (n + 12) 33 m 0 q [(1, x1), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, 262144), (11, x11), (12, x12), (13, x13), (14, x14), (15, x15), (16, (wp t)), (20, 1), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31)] F := by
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
  refine Go.sel (b' := [(1, x1), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, 262144), (11, x11), (12, x12), (13, x13), (14, x14), (15, x15), (16, (wp t)), (20, 1), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_c00 (h : Setup k d) {x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x23 x25 x27 x28 x30 x31 : Nat} (hw : ¬wp t = 0) (hl : ¬ln t = el t)
    (cont : Go k d t a n 105 (m + 3) 0 { q with fl := decide (ln t = el t) } [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (20, 0), (23, x23), (24, ((rk k t.1) % 2)), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, 0)] F) :
    Go k d t a (n + 13) 45 m 0 q [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (20, 0), (23, x23), (24, ((rk k t.1) % 2)), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31)] (⟨0, 0, 48, m, .shfl, false⟩ :: ⟨0, 0, 52, (m + 1), .elect, false⟩ :: ⟨0, 0, 55, (m + 2), .shfl, false⟩ :: F) := by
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
  refine Go.sel (b' := [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (20, 0), (23, x23), (24, ((rk k t.1) % 2)), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_c01 (h : Setup k d) {x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x23 x25 x27 x28 x30 x31 : Nat} (hw : ¬wp t = 0) (hl : ln t = el t)
    (cont : Go k d t a n 105 (m + 3) 0 { q with fl := decide (ln t = el t) } [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (20, 1), (23, x23), (24, ((rk k t.1) % 2)), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, (ind (wp t = 2)))] F) :
    Go k d t a (n + 13) 45 m 0 q [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (20, 1), (23, x23), (24, ((rk k t.1) % 2)), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31)] (⟨0, 0, 48, m, .shfl, false⟩ :: ⟨0, 0, 52, (m + 1), .elect, false⟩ :: ⟨0, 0, 55, (m + 2), .shfl, false⟩ :: F) := by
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
  refine Go.sel (b' := [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (20, 1), (23, x23), (24, ((rk k t.1) % 2)), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, (ind (wp t = 2)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_c10 (h : Setup k d) {x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x23 x25 x27 x28 x30 x31 : Nat} (hw : wp t = 0) (hl : ¬ln t = el t)
    (cont : Go k d t a n 105 (m + 4) 0 { q with fl := decide (ln t = el t) } [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (20, 0), (23, x23), (24, ((rk k t.1) % 2)), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, 0)] F) :
    Go k d t a (n + 39) 45 m 0 q [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (20, 0), (23, x23), (24, ((rk k t.1) % 2)), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31)] (⟨0, 0, 48, m, .shfl, false⟩ :: ⟨0, 0, 52, (m + 1), .elect, false⟩ :: ⟨0, 0, 55, (m + 2), .shfl, false⟩ :: ⟨0, 0, 63, (m + 3), .elect, false⟩ :: ⟨0, 0, 74, (m + 4), .init (fullAt 0) (2 - rk k t.1 % 2), true⟩ :: ⟨0, 0, 76, (m + 4), .init (emptyAt 0) (2 + 2 * (rk k t.1 % 2)), true⟩ :: ⟨0, 0, 78, (m + 4), .init (fullAt 1) (2 - rk k t.1 % 2), true⟩ :: ⟨0, 0, 80, (m + 4), .init (emptyAt 1) (2 + 2 * (rk k t.1 % 2)), true⟩ :: ⟨0, 0, 82, (m + 4), .init (fullAt 2) (2 - rk k t.1 % 2), true⟩ :: ⟨0, 0, 84, (m + 4), .init (emptyAt 2) (2 + 2 * (rk k t.1 % 2)), true⟩ :: ⟨0, 0, 86, (m + 4), .init (fullAt 3) (2 - rk k t.1 % 2), true⟩ :: ⟨0, 0, 88, (m + 4), .init (emptyAt 3) (2 + 2 * (rk k t.1 % 2)), true⟩ :: ⟨0, 0, 90, (m + 4), .init (fullAt 4) (2 - rk k t.1 % 2), true⟩ :: ⟨0, 0, 92, (m + 4), .init (emptyAt 4) (2 + 2 * (rk k t.1 % 2)), true⟩ :: ⟨0, 0, 94, (m + 4), .init (fullAt 5) (2 - rk k t.1 % 2), true⟩ :: ⟨0, 0, 96, (m + 4), .init (emptyAt 5) (2 + 2 * (rk k t.1 % 2)), true⟩ :: ⟨0, 0, 98, (m + 4), .init (fullAt 6) (2 - rk k t.1 % 2), true⟩ :: ⟨0, 0, 100, (m + 4), .init (emptyAt 6) (2 + 2 * (rk k t.1 % 2)), true⟩ :: ⟨0, 0, 102, (m + 4), .init (fullAt 7) (2 - rk k t.1 % 2), true⟩ :: ⟨0, 0, 104, (m + 4), .init (emptyAt 7) (2 + 2 * (rk k t.1 % 2)), true⟩ :: F) := by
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
  refine Go.alu (pc := 59) (ns := [(rk k t.1)]) (w := (rk k t.1)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 60) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 61) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 62) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect0 (pc := 63) h rfl rfl rfl (by omega) rfl ?_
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
  refine Go.past (pc := 64) h rfl rfl rfl (ind_zero hl) ?_
  refine Go.alu (pc := 65) (ns := [(el t)]) (w := (el t)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 66) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 67) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (20, 0), (23, x23), (24, ((rk k t.1) % 2)), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_c11 (h : Setup k d) {x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x23 x25 x27 x28 x30 x31 : Nat} (hw : wp t = 0) (hl : ln t = el t)
    (cont : Go k d t a n 105 (m + 4) 0 { q with fl := decide (ln t = el t) } [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (20, 1), (23, x23), (24, ((rk k t.1) % 2)), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, (ind (wp t = 2)))] F) :
    Go k d t a (n + 60) 45 m 0 q [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (20, 1), (23, x23), (24, ((rk k t.1) % 2)), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31)] (⟨0, 0, 48, m, .shfl, false⟩ :: ⟨0, 0, 52, (m + 1), .elect, false⟩ :: ⟨0, 0, 55, (m + 2), .shfl, false⟩ :: ⟨0, 0, 63, (m + 3), .elect, false⟩ :: ⟨0, 0, 74, (m + 4), .init (fullAt 0) (2 - rk k t.1 % 2), true⟩ :: ⟨0, 0, 76, (m + 4), .init (emptyAt 0) (2 + 2 * (rk k t.1 % 2)), true⟩ :: ⟨0, 0, 78, (m + 4), .init (fullAt 1) (2 - rk k t.1 % 2), true⟩ :: ⟨0, 0, 80, (m + 4), .init (emptyAt 1) (2 + 2 * (rk k t.1 % 2)), true⟩ :: ⟨0, 0, 82, (m + 4), .init (fullAt 2) (2 - rk k t.1 % 2), true⟩ :: ⟨0, 0, 84, (m + 4), .init (emptyAt 2) (2 + 2 * (rk k t.1 % 2)), true⟩ :: ⟨0, 0, 86, (m + 4), .init (fullAt 3) (2 - rk k t.1 % 2), true⟩ :: ⟨0, 0, 88, (m + 4), .init (emptyAt 3) (2 + 2 * (rk k t.1 % 2)), true⟩ :: ⟨0, 0, 90, (m + 4), .init (fullAt 4) (2 - rk k t.1 % 2), true⟩ :: ⟨0, 0, 92, (m + 4), .init (emptyAt 4) (2 + 2 * (rk k t.1 % 2)), true⟩ :: ⟨0, 0, 94, (m + 4), .init (fullAt 5) (2 - rk k t.1 % 2), true⟩ :: ⟨0, 0, 96, (m + 4), .init (emptyAt 5) (2 + 2 * (rk k t.1 % 2)), true⟩ :: ⟨0, 0, 98, (m + 4), .init (fullAt 6) (2 - rk k t.1 % 2), true⟩ :: ⟨0, 0, 100, (m + 4), .init (emptyAt 6) (2 + 2 * (rk k t.1 % 2)), true⟩ :: ⟨0, 0, 102, (m + 4), .init (fullAt 7) (2 - rk k t.1 % 2), true⟩ :: ⟨0, 0, 104, (m + 4), .init (emptyAt 7) (2 + 2 * (rk k t.1 % 2)), true⟩ :: F) := by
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
  refine Go.alu (pc := 59) (ns := [(rk k t.1)]) (w := (rk k t.1)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 60) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 61) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 62) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect0 (pc := 63) h rfl rfl rfl (by omega) rfl ?_
  refine Go.aluYes (pc := 64) (ns := [1]) (v := 1) h rfl rfl rfl rfl rfl rfl rfl (ind_ne.2 hl) ?_
  refine Go.alu (pc := 65) (ns := [(el t)]) (w := (el t)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 66) (ns := [1, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 67) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 68) (ns := [(rk k t.1), 1]) (w := (2 * (rk k t.1))) h rfl rfl rfl rfl rfl ((a_shl (P := 2) (by decide)).trans (by omega)) ?_
  refine Go.sel (b' := [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (20, 1), (23, x23), (24, ((rk k t.1) % 2)), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, (ind (wp t = 2))), (63, (rk k t.1)), (71, (2 * (rk k t.1)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 69) (ns := [(2 * (rk k t.1)), 2]) (w := (2 * ((rk k t.1) % 2))) h rfl rfl rfl rfl rfl ((a_bit (k := 1) rfl (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 70) (ns := [(2 * ((rk k t.1) % 2)), 2]) (w := ((2 + 2 * ((rk k t.1) % 2)))) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 71) (ns := [(rk k t.1), 1]) (w := ((rk k t.1) % 2)) h rfl rfl rfl rfl rfl ((a_low (k := 1) rfl (by decide)).trans rfl) ?_
  refine Go.alu (pc := 72) (ns := [2, ((rk k t.1) % 2)]) (w := (2 - (rk k t.1) % 2)) h rfl rfl rfl rfl rfl ((a_sub_nat (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 73) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.init (pc := 74) (o := 0) (cnt := (2 - (rk k t.1) % 2)) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 75) (ns := [(adr (rk k t.1) 0), 64]) (w := (adr (rk k t.1) 64)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 76) (o := 64) (cnt := ((2 + 2 * ((rk k t.1) % 2)))) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 77) (ns := [(adr (rk k t.1) 0), 8]) (w := (adr (rk k t.1) 8)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 78) (o := 8) (cnt := (2 - (rk k t.1) % 2)) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 79) (ns := [(adr (rk k t.1) 0), 72]) (w := (adr (rk k t.1) 72)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 80) (o := 72) (cnt := ((2 + 2 * ((rk k t.1) % 2)))) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 81) (ns := [(adr (rk k t.1) 0), 16]) (w := (adr (rk k t.1) 16)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 82) (o := 16) (cnt := (2 - (rk k t.1) % 2)) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 83) (ns := [(adr (rk k t.1) 0), 80]) (w := (adr (rk k t.1) 80)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 84) (o := 80) (cnt := ((2 + 2 * ((rk k t.1) % 2)))) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 85) (ns := [(adr (rk k t.1) 0), 24]) (w := (adr (rk k t.1) 24)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 86) (o := 24) (cnt := (2 - (rk k t.1) % 2)) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 87) (ns := [(adr (rk k t.1) 0), 88]) (w := (adr (rk k t.1) 88)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 88) (o := 88) (cnt := ((2 + 2 * ((rk k t.1) % 2)))) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 89) (ns := [(adr (rk k t.1) 0), 32]) (w := (adr (rk k t.1) 32)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 90) (o := 32) (cnt := (2 - (rk k t.1) % 2)) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 91) (ns := [(adr (rk k t.1) 0), 96]) (w := (adr (rk k t.1) 96)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 92) (o := 96) (cnt := ((2 + 2 * ((rk k t.1) % 2)))) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.sel (b' := [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (20, 1), (23, x23), (24, ((rk k t.1) % 2)), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, (ind (wp t = 2))), (73, ((2 + 2 * ((rk k t.1) % 2)))), (75, (2 - (rk k t.1) % 2)), (76, (adr (rk k t.1) 0))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 93) (ns := [(adr (rk k t.1) 0), 40]) (w := (adr (rk k t.1) 40)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 94) (o := 40) (cnt := (2 - (rk k t.1) % 2)) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 95) (ns := [(adr (rk k t.1) 0), 104]) (w := (adr (rk k t.1) 104)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 96) (o := 104) (cnt := ((2 + 2 * ((rk k t.1) % 2)))) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 97) (ns := [(adr (rk k t.1) 0), 48]) (w := (adr (rk k t.1) 48)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 98) (o := 48) (cnt := (2 - (rk k t.1) % 2)) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 99) (ns := [(adr (rk k t.1) 0), 112]) (w := (adr (rk k t.1) 112)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 100) (o := 112) (cnt := ((2 + 2 * ((rk k t.1) % 2)))) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 101) (ns := [(adr (rk k t.1) 0), 56]) (w := (adr (rk k t.1) 56)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 102) (o := 56) (cnt := (2 - (rk k t.1) % 2)) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 103) (ns := [(adr (rk k t.1) 0), 120]) (w := (adr (rk k t.1) 120)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 104) (o := 120) (cnt := ((2 + 2 * ((rk k t.1) % 2)))) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.sel (b' := [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (20, 1), (23, x23), (24, ((rk k t.1) % 2)), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, (ind (wp t = 2)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_d00 (h : Setup k d) {x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x20 x23 x24 x25 x27 x28 x30 x31 x52 : Nat} (hw : ¬wp t = 1) (hl : ¬ln t = el t)
    (cont : Go k d t a n 144 (m + 3) 0 { q with fl := decide (ln t = el t) } [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (20, x20), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52)] F) :
    Go k d t a (n + 12) 105 m 0 q [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (20, x20), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52)] (⟨0, 0, 105, m, .fence (.restricted .mbarInit), false⟩ :: ⟨0, 0, 107, m, .shfl, false⟩ :: ⟨0, 0, 111, (m + 1), .elect, false⟩ :: ⟨0, 0, 114, (m + 2), .shfl, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.fence (pc := 105) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 106) (ns := [(rk k t.1)]) (w := (rk k t.1)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.shfl (pc := 107) h rfl rfl rfl (by omega) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 108) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 109) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 110) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect0 (pc := 111) h rfl rfl rfl (by omega) rfl ?_
  refine Go.past (pc := 112) h rfl rfl rfl (ind_zero hl) ?_
  refine Go.alu (pc := 113) (ns := [(el t)]) (w := (el t)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.shfl (pc := 114) h rfl rfl rfl (by omega) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 115) (ns := [(wp t), 1]) (w := (ind (¬wp t = 1))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.taken (pc := 116) h rfl rfl rfl (ind_ne.2 hw) ?_
  refine Go.sel (b' := [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (20, x20), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_d01 (h : Setup k d) {x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x20 x23 x24 x25 x27 x28 x30 x31 x52 : Nat} (hw : ¬wp t = 1) (hl : ln t = el t)
    (cont : Go k d t a n 144 (m + 3) 0 { q with fl := decide (ln t = el t) } [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (20, x20), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52)] F) :
    Go k d t a (n + 12) 105 m 0 q [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (20, x20), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52)] (⟨0, 0, 105, m, .fence (.restricted .mbarInit), false⟩ :: ⟨0, 0, 107, m, .shfl, false⟩ :: ⟨0, 0, 111, (m + 1), .elect, false⟩ :: ⟨0, 0, 114, (m + 2), .shfl, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.fence (pc := 105) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 106) (ns := [(rk k t.1)]) (w := (rk k t.1)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.shfl (pc := 107) h rfl rfl rfl (by omega) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 108) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 109) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 110) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect0 (pc := 111) h rfl rfl rfl (by omega) rfl ?_
  refine Go.aluYes (pc := 112) (ns := [1]) (v := 1) h rfl rfl rfl rfl rfl rfl rfl (ind_ne.2 hl) ?_
  refine Go.alu (pc := 113) (ns := [(el t)]) (w := (el t)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.shfl (pc := 114) h rfl rfl rfl (by omega) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 115) (ns := [(wp t), 1]) (w := (ind (¬wp t = 1))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.taken (pc := 116) h rfl rfl rfl (ind_ne.2 hw) ?_
  refine Go.sel (b' := [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (20, x20), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_d10 (h : Setup k d) {x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x20 x23 x24 x25 x27 x28 x30 x31 x52 : Nat} (hw : wp t = 1) (hl : ¬ln t = el t)
    (cont : Go k d t a n 144 (m + 4) 0 { q with fl := decide (ln t = el t) } [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (20, x20), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52)] F) :
    Go k d t a (n + 28) 105 m 0 q [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (20, x20), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52)] (⟨0, 0, 105, m, .fence (.restricted .mbarInit), false⟩ :: ⟨0, 0, 107, m, .shfl, false⟩ :: ⟨0, 0, 111, (m + 1), .elect, false⟩ :: ⟨0, 0, 114, (m + 2), .shfl, false⟩ :: ⟨0, 0, 120, (m + 3), .elect, false⟩ :: ⟨0, 0, 128, (m + 4), .init 128 32, true⟩ :: ⟨0, 0, 131, (m + 4), .init 160 128, true⟩ :: ⟨0, 0, 133, (m + 4), .init 136 32, true⟩ :: ⟨0, 0, 135, (m + 4), .init 168 128, true⟩ :: ⟨0, 0, 137, (m + 4), .init 144 32, true⟩ :: ⟨0, 0, 139, (m + 4), .init 176 128, true⟩ :: ⟨0, 0, 141, (m + 4), .init 152 32, true⟩ :: ⟨0, 0, 143, (m + 4), .init 184 128, true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.fence (pc := 105) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 106) (ns := [(rk k t.1)]) (w := (rk k t.1)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.shfl (pc := 107) h rfl rfl rfl (by omega) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 108) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 109) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 110) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect0 (pc := 111) h rfl rfl rfl (by omega) rfl ?_
  refine Go.past (pc := 112) h rfl rfl rfl (ind_zero hl) ?_
  refine Go.alu (pc := 113) (ns := [(el t)]) (w := (el t)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.shfl (pc := 114) h rfl rfl rfl (by omega) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 115) (ns := [(wp t), 1]) (w := (ind (¬wp t = 1))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.past (pc := 116) h rfl rfl rfl (ind_zero (not_not_intro hw)) ?_
  refine Go.alu (pc := 117) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 118) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 119) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect0 (pc := 120) h rfl rfl rfl (by omega) rfl ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.past (pc := 121) h rfl rfl rfl (ind_zero hl) ?_
  refine Go.alu (pc := 122) (ns := [(el t)]) (w := (el t)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 123) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 124) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (20, x20), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_d11 (h : Setup k d) {x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x20 x23 x24 x25 x27 x28 x30 x31 x52 : Nat} (hw : wp t = 1) (hl : ln t = el t)
    (cont : Go k d t a n 144 (m + 4) 0 { q with fl := decide (ln t = el t) } [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (20, x20), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52)] F) :
    Go k d t a (n + 39) 105 m 0 q [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (20, x20), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52)] (⟨0, 0, 105, m, .fence (.restricted .mbarInit), false⟩ :: ⟨0, 0, 107, m, .shfl, false⟩ :: ⟨0, 0, 111, (m + 1), .elect, false⟩ :: ⟨0, 0, 114, (m + 2), .shfl, false⟩ :: ⟨0, 0, 120, (m + 3), .elect, false⟩ :: ⟨0, 0, 128, (m + 4), .init 128 32, true⟩ :: ⟨0, 0, 131, (m + 4), .init 160 128, true⟩ :: ⟨0, 0, 133, (m + 4), .init 136 32, true⟩ :: ⟨0, 0, 135, (m + 4), .init 168 128, true⟩ :: ⟨0, 0, 137, (m + 4), .init 144 32, true⟩ :: ⟨0, 0, 139, (m + 4), .init 176 128, true⟩ :: ⟨0, 0, 141, (m + 4), .init 152 32, true⟩ :: ⟨0, 0, 143, (m + 4), .init 184 128, true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.fence (pc := 105) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 106) (ns := [(rk k t.1)]) (w := (rk k t.1)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.shfl (pc := 107) h rfl rfl rfl (by omega) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 108) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 109) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 110) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect0 (pc := 111) h rfl rfl rfl (by omega) rfl ?_
  refine Go.aluYes (pc := 112) (ns := [1]) (v := 1) h rfl rfl rfl rfl rfl rfl rfl (ind_ne.2 hl) ?_
  refine Go.alu (pc := 113) (ns := [(el t)]) (w := (el t)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.shfl (pc := 114) h rfl rfl rfl (by omega) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 115) (ns := [(wp t), 1]) (w := (ind (¬wp t = 1))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.past (pc := 116) h rfl rfl rfl (ind_zero (not_not_intro hw)) ?_
  refine Go.alu (pc := 117) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 118) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 119) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect0 (pc := 120) h rfl rfl rfl (by omega) rfl ?_
  refine Go.aluYes (pc := 121) (ns := [1]) (v := 1) h rfl rfl rfl rfl rfl rfl rfl (ind_ne.2 hl) ?_
  refine Go.alu (pc := 122) (ns := [(el t)]) (w := (el t)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 123) (ns := [1, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 124) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 125) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 126) (ns := [(adr (rk k t.1) 0), 128]) (w := (adr (rk k t.1) 128)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 127) (ns := [32]) (w := 32) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.init (pc := 128) (o := 128) (cnt := 32) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.sel (b' := [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (20, x20), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (109, (adr (rk k t.1) 0)), (111, 32)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 129) (ns := [(adr (rk k t.1) 0), 160]) (w := (adr (rk k t.1) 160)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 130) (ns := [128]) (w := 128) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.init (pc := 131) (o := 160) (cnt := 128) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 132) (ns := [(adr (rk k t.1) 0), 136]) (w := (adr (rk k t.1) 136)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 133) (o := 136) (cnt := 32) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 134) (ns := [(adr (rk k t.1) 0), 168]) (w := (adr (rk k t.1) 168)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 135) (o := 168) (cnt := 128) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 136) (ns := [(adr (rk k t.1) 0), 144]) (w := (adr (rk k t.1) 144)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 137) (o := 144) (cnt := 32) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 138) (ns := [(adr (rk k t.1) 0), 176]) (w := (adr (rk k t.1) 176)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 139) (o := 176) (cnt := 128) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 140) (ns := [(adr (rk k t.1) 0), 152]) (w := (adr (rk k t.1) 152)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 141) (o := 152) (cnt := 32) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 142) (ns := [(adr (rk k t.1) 0), 184]) (w := (adr (rk k t.1) 184)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 143) (o := 184) (cnt := 128) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.sel (b' := [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (20, x20), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_e0 (h : Setup k d) {x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x20 x23 x24 x25 x27 x28 x30 x31 x52 : Nat} (hw : ¬wp t = 3)
    (cont : Go k d t a n 162 (m + 1) 0 q [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (20, x20), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52)] F) :
    Go k d t a (n + 4) 144 m 0 q [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (20, x20), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52)] (⟨0, 0, 144, m, .fence (.restricted .mbarInit), false⟩ :: ⟨0, 0, 145, m, .shfl, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.fence (pc := 144) h rfl rfl rfl (by omega) nofun ?_
  refine Go.shfl (pc := 145) h rfl rfl rfl (by omega) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 146) (ns := [(wp t), 3]) (w := (ind (¬wp t = 3))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.taken (pc := 147) h rfl rfl rfl (ind_ne.2 hw) ?_
  refine Go.sel (b' := [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (20, x20), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_e10 (h : Setup k d) {x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x20 x23 x24 x25 x27 x28 x30 x31 x52 : Nat} (hw : wp t = 3) (hl : ¬ln t = el t)
    (cont : Go k d t a n 162 (m + 2) 0 { q with fl := decide (ln t = el t) } [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (20, x20), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52)] F) :
    Go k d t a (n + 14) 144 m 0 q [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (20, x20), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52)] (⟨0, 0, 144, m, .fence (.restricted .mbarInit), false⟩ :: ⟨0, 0, 145, m, .shfl, false⟩ :: ⟨0, 0, 151, (m + 1), .elect, false⟩ :: ⟨0, 0, 159, (m + 2), .init 192 32, true⟩ :: ⟨0, 0, 161, (m + 2), .init 200 32, true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.fence (pc := 144) h rfl rfl rfl (by omega) nofun ?_
  refine Go.shfl (pc := 145) h rfl rfl rfl (by omega) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 146) (ns := [(wp t), 3]) (w := (ind (¬wp t = 3))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.past (pc := 147) h rfl rfl rfl (ind_zero (not_not_intro hw)) ?_
  refine Go.alu (pc := 148) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 149) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 150) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect0 (pc := 151) h rfl rfl rfl (by omega) rfl ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.past (pc := 152) h rfl rfl rfl (ind_zero hl) ?_
  refine Go.alu (pc := 153) (ns := [(el t)]) (w := (el t)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 154) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 155) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (20, x20), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_e11 (h : Setup k d) {x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x20 x23 x24 x25 x27 x28 x30 x31 x52 : Nat} (hw : wp t = 3) (hl : ln t = el t)
    (cont : Go k d t a n 162 (m + 2) 0 { q with fl := decide (ln t = el t) } [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (20, x20), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52)] F) :
    Go k d t a (n + 18) 144 m 0 q [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (20, x20), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52)] (⟨0, 0, 144, m, .fence (.restricted .mbarInit), false⟩ :: ⟨0, 0, 145, m, .shfl, false⟩ :: ⟨0, 0, 151, (m + 1), .elect, false⟩ :: ⟨0, 0, 159, (m + 2), .init 192 32, true⟩ :: ⟨0, 0, 161, (m + 2), .init 200 32, true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.fence (pc := 144) h rfl rfl rfl (by omega) nofun ?_
  refine Go.shfl (pc := 145) h rfl rfl rfl (by omega) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 146) (ns := [(wp t), 3]) (w := (ind (¬wp t = 3))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.past (pc := 147) h rfl rfl rfl (ind_zero (not_not_intro hw)) ?_
  refine Go.alu (pc := 148) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 149) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 150) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect0 (pc := 151) h rfl rfl rfl (by omega) rfl ?_
  refine Go.aluYes (pc := 152) (ns := [1]) (v := 1) h rfl rfl rfl rfl rfl rfl rfl (ind_ne.2 hl) ?_
  refine Go.alu (pc := 153) (ns := [(el t)]) (w := (el t)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 154) (ns := [1, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 155) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 156) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 157) (ns := [(adr (rk k t.1) 0), 192]) (w := (adr (rk k t.1) 192)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 158) (ns := [32]) (w := 32) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.init (pc := 159) (o := 192) (cnt := 32) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 160) (ns := [(adr (rk k t.1) 0), 200]) (w := (adr (rk k t.1) 200)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 161) (o := 200) (cnt := 32) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.sel (b' := [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (20, x20), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_f0 (h : Setup k d) {x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x20 x23 x24 x25 x27 x28 x30 x31 x52 : Nat} (hw : ¬wp t = 4)
    (cont : Go k d t a n 186 (m + 1) 0 q [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (20, x20), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (133, (ln t))] F) :
    Go k d t a (n + 5) 162 m 0 q [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (20, x20), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52)] (⟨0, 0, 162, m, .fence (.restricted .mbarInit), false⟩ :: ⟨0, 0, 164, m, .shfl, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.fence (pc := 162) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 163) (ns := [t.2.val, 31]) (w := (ln t)) h rfl rfl rfl rfl rfl ((a_low (k := 5) rfl (by decide)).trans rfl) ?_
  refine Go.shfl (pc := 164) h rfl rfl rfl (by omega) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 165) (ns := [(wp t), 4]) (w := (ind (¬wp t = 4))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.taken (pc := 166) h rfl rfl rfl (ind_ne.2 hw) ?_
  refine Go.sel (b' := [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (20, x20), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (133, (ln t))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_f10 (h : Setup k d) {x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x20 x23 x24 x25 x27 x28 x30 x31 x52 : Nat} (hw : wp t = 4) (hl : ¬ln t = el t)
    (cont : Go k d t a n 186 (m + 2) 0 { q with fl := decide (ln t = el t) } [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (20, x20), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (133, (ln t))] F) :
    Go k d t a (n + 17) 162 m 0 q [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (20, x20), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52)] (⟨0, 0, 162, m, .fence (.restricted .mbarInit), false⟩ :: ⟨0, 0, 164, m, .shfl, false⟩ :: ⟨0, 0, 170, (m + 1), .elect, false⟩ :: ⟨0, 0, 178, (m + 2), .init (ansAt 0) 1, true⟩ :: ⟨0, 0, 181, (m + 2), .init (backAt 0) 802, true⟩ :: ⟨0, 0, 183, (m + 2), .init (ansAt 1) 1, true⟩ :: ⟨0, 0, 185, (m + 2), .init (backAt 1) 802, true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.fence (pc := 162) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 163) (ns := [t.2.val, 31]) (w := (ln t)) h rfl rfl rfl rfl rfl ((a_low (k := 5) rfl (by decide)).trans rfl) ?_
  refine Go.shfl (pc := 164) h rfl rfl rfl (by omega) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 165) (ns := [(wp t), 4]) (w := (ind (¬wp t = 4))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.past (pc := 166) h rfl rfl rfl (ind_zero (not_not_intro hw)) ?_
  refine Go.alu (pc := 167) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 168) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 169) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect0 (pc := 170) h rfl rfl rfl (by omega) rfl ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.past (pc := 171) h rfl rfl rfl (ind_zero hl) ?_
  refine Go.alu (pc := 172) (ns := [(el t)]) (w := (el t)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 173) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 174) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (20, x20), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (133, (ln t))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_f11 (h : Setup k d) {x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x20 x23 x24 x25 x27 x28 x30 x31 x52 : Nat} (hw : wp t = 4) (hl : ln t = el t)
    (cont : Go k d t a n 186 (m + 2) 0 { q with fl := decide (ln t = el t) } [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (20, x20), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (133, (ln t))] F) :
    Go k d t a (n + 24) 162 m 0 q [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (20, x20), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52)] (⟨0, 0, 162, m, .fence (.restricted .mbarInit), false⟩ :: ⟨0, 0, 164, m, .shfl, false⟩ :: ⟨0, 0, 170, (m + 1), .elect, false⟩ :: ⟨0, 0, 178, (m + 2), .init (ansAt 0) 1, true⟩ :: ⟨0, 0, 181, (m + 2), .init (backAt 0) 802, true⟩ :: ⟨0, 0, 183, (m + 2), .init (ansAt 1) 1, true⟩ :: ⟨0, 0, 185, (m + 2), .init (backAt 1) 802, true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.fence (pc := 162) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 163) (ns := [t.2.val, 31]) (w := (ln t)) h rfl rfl rfl rfl rfl ((a_low (k := 5) rfl (by decide)).trans rfl) ?_
  refine Go.shfl (pc := 164) h rfl rfl rfl (by omega) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 165) (ns := [(wp t), 4]) (w := (ind (¬wp t = 4))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.past (pc := 166) h rfl rfl rfl (ind_zero (not_not_intro hw)) ?_
  refine Go.alu (pc := 167) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 168) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 169) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect0 (pc := 170) h rfl rfl rfl (by omega) rfl ?_
  refine Go.aluYes (pc := 171) (ns := [1]) (v := 1) h rfl rfl rfl rfl rfl rfl rfl (ind_ne.2 hl) ?_
  refine Go.alu (pc := 172) (ns := [(el t)]) (w := (el t)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 173) (ns := [1, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 174) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 175) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 176) (ns := [(adr (rk k t.1) 0), 208]) (w := (adr (rk k t.1) 208)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 177) (ns := [1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.init (pc := 178) (o := 208) (cnt := 1) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 179) (ns := [(adr (rk k t.1) 0), 224]) (w := (adr (rk k t.1) 224)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 180) (ns := [802]) (w := 802) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.init (pc := 181) (o := 224) (cnt := 802) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 182) (ns := [(adr (rk k t.1) 0), 216]) (w := (adr (rk k t.1) 216)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 183) (o := 216) (cnt := 1) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 184) (ns := [(adr (rk k t.1) 0), 232]) (w := (adr (rk k t.1) 232)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 185) (o := 232) (cnt := 802) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.sel (b' := [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (20, x20), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (133, (ln t))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_g0 (h : Setup k d) {x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x20 x23 x24 x25 x27 x28 x30 x31 x52 x133 : Nat} (hw : ¬wp t = 5)
    (cont : Go k d t a n 218 (m + 1) 0 q [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (20, x20), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (133, x133)] F) :
    Go k d t a (n + 5) 186 m 0 q [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (20, x20), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (133, x133)] (⟨0, 0, 186, m, .fence (.restricted .mbarInit), false⟩ :: ⟨0, 0, 188, m, .shfl, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.fence (pc := 186) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 187) (ns := [(rk k t.1)]) (w := (rk k t.1)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.shfl (pc := 188) h rfl rfl rfl (by omega) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 189) (ns := [(wp t), 5]) (w := (ind (¬wp t = 5))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.taken (pc := 190) h rfl rfl rfl (ind_ne.2 hw) ?_
  refine Go.sel (b' := [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (20, x20), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (133, x133)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_g10 (h : Setup k d) {x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x20 x23 x24 x25 x27 x28 x30 x31 x52 x133 : Nat} (hw : wp t = 5) (hl : ¬ln t = el t)
    (cont : Go k d t a n 218 (m + 2) 0 { q with fl := decide (ln t = el t) } [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (20, x20), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (133, x133)] F) :
    Go k d t a (n + 21) 186 m 0 q [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (20, x20), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (133, x133)] (⟨0, 0, 186, m, .fence (.restricted .mbarInit), false⟩ :: ⟨0, 0, 188, m, .shfl, false⟩ :: ⟨0, 0, 194, (m + 1), .elect, false⟩ :: ⟨0, 0, 202, (m + 2), .init (tfullAt 0) 1, true⟩ :: ⟨0, 0, 205, (m + 2), .init (temptyAt 0) 256, true⟩ :: ⟨0, 0, 207, (m + 2), .init (tfullAt 1) 1, true⟩ :: ⟨0, 0, 209, (m + 2), .init (temptyAt 1) 256, true⟩ :: ⟨0, 0, 211, (m + 2), .init (tfullAt 2) 1, true⟩ :: ⟨0, 0, 213, (m + 2), .init (temptyAt 2) 256, true⟩ :: ⟨0, 0, 215, (m + 2), .init (tfullAt 3) 1, true⟩ :: ⟨0, 0, 217, (m + 2), .init (temptyAt 3) 256, true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.fence (pc := 186) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 187) (ns := [(rk k t.1)]) (w := (rk k t.1)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.shfl (pc := 188) h rfl rfl rfl (by omega) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 189) (ns := [(wp t), 5]) (w := (ind (¬wp t = 5))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.past (pc := 190) h rfl rfl rfl (ind_zero (not_not_intro hw)) ?_
  refine Go.alu (pc := 191) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 192) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 193) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect0 (pc := 194) h rfl rfl rfl (by omega) rfl ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.past (pc := 195) h rfl rfl rfl (ind_zero hl) ?_
  refine Go.alu (pc := 196) (ns := [(el t)]) (w := (el t)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 197) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 198) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (20, x20), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (133, x133)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_g11 (h : Setup k d) {x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x20 x23 x24 x25 x27 x28 x30 x31 x52 x133 : Nat} (hw : wp t = 5) (hl : ln t = el t)
    (cont : Go k d t a n 218 (m + 2) 0 { q with fl := decide (ln t = el t) } [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (20, x20), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (133, x133)] F) :
    Go k d t a (n + 32) 186 m 0 q [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (20, x20), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (133, x133)] (⟨0, 0, 186, m, .fence (.restricted .mbarInit), false⟩ :: ⟨0, 0, 188, m, .shfl, false⟩ :: ⟨0, 0, 194, (m + 1), .elect, false⟩ :: ⟨0, 0, 202, (m + 2), .init (tfullAt 0) 1, true⟩ :: ⟨0, 0, 205, (m + 2), .init (temptyAt 0) 256, true⟩ :: ⟨0, 0, 207, (m + 2), .init (tfullAt 1) 1, true⟩ :: ⟨0, 0, 209, (m + 2), .init (temptyAt 1) 256, true⟩ :: ⟨0, 0, 211, (m + 2), .init (tfullAt 2) 1, true⟩ :: ⟨0, 0, 213, (m + 2), .init (temptyAt 2) 256, true⟩ :: ⟨0, 0, 215, (m + 2), .init (tfullAt 3) 1, true⟩ :: ⟨0, 0, 217, (m + 2), .init (temptyAt 3) 256, true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.fence (pc := 186) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 187) (ns := [(rk k t.1)]) (w := (rk k t.1)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.shfl (pc := 188) h rfl rfl rfl (by omega) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 189) (ns := [(wp t), 5]) (w := (ind (¬wp t = 5))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.past (pc := 190) h rfl rfl rfl (ind_zero (not_not_intro hw)) ?_
  refine Go.alu (pc := 191) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 192) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 193) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect0 (pc := 194) h rfl rfl rfl (by omega) rfl ?_
  refine Go.aluYes (pc := 195) (ns := [1]) (v := 1) h rfl rfl rfl rfl rfl rfl rfl (ind_ne.2 hl) ?_
  refine Go.alu (pc := 196) (ns := [(el t)]) (w := (el t)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 197) (ns := [1, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 198) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 199) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 200) (ns := [(adr (rk k t.1) 0), 240]) (w := (adr (rk k t.1) 240)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 201) (ns := [1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.init (pc := 202) (o := 240) (cnt := 1) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 203) (ns := [(adr (rk k t.1) 0), 272]) (w := (adr (rk k t.1) 272)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 204) (ns := [256]) (w := 256) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.init (pc := 205) (o := 272) (cnt := 256) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 206) (ns := [(adr (rk k t.1) 0), 248]) (w := (adr (rk k t.1) 248)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 207) (o := 248) (cnt := 1) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 208) (ns := [(adr (rk k t.1) 0), 280]) (w := (adr (rk k t.1) 280)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 209) (o := 280) (cnt := 256) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.sel (b' := [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (20, x20), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (133, x133), (160, (adr (rk k t.1) 0)), (162, 1), (164, 256)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 210) (ns := [(adr (rk k t.1) 0), 256]) (w := (adr (rk k t.1) 256)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 211) (o := 256) (cnt := 1) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 212) (ns := [(adr (rk k t.1) 0), 288]) (w := (adr (rk k t.1) 288)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 213) (o := 288) (cnt := 256) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 214) (ns := [(adr (rk k t.1) 0), 264]) (w := (adr (rk k t.1) 264)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 215) (o := 264) (cnt := 1) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 216) (ns := [(adr (rk k t.1) 0), 296]) (w := (adr (rk k t.1) 296)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 217) (o := 296) (cnt := 256) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.sel (b' := [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (20, x20), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (133, x133)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_h0 (h : Setup k d) {x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x20 x23 x24 x25 x27 x28 x30 x31 x52 x133 : Nat} (hw : ¬wp t = 3)
    (cont : Go k d t a n 241 (m + 1) 0 q [(2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (16, (wp t)), (20, x20), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (133, x133)] F) :
    Go k d t a (n + 5) 218 m 0 q [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (20, x20), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (133, x133)] (⟨0, 0, 218, m, .fence (.restricted .mbarInit), false⟩ :: ⟨0, 0, 220, m, .shfl, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.fence (pc := 218) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 219) (ns := [(rk k t.1)]) (w := (rk k t.1)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.shfl (pc := 220) h rfl rfl rfl (by omega) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 221) (ns := [(wp t), 3]) (w := (ind (¬wp t = 3))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.taken (pc := 222) h rfl rfl rfl (ind_ne.2 hw) ?_
  refine Go.sel (b' := [(2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (16, (wp t)), (20, x20), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (133, x133)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_h10 (h : Setup k d) {x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x20 x23 x24 x25 x27 x28 x30 x31 x52 x133 : Nat} (hw : wp t = 3) (hl : ¬ln t = el t)
    (cont : Go k d t a n 241 (m + 2) 0 { q with fl := decide (ln t = el t) } [(2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (16, (wp t)), (20, x20), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (133, x133)] F) :
    Go k d t a (n + 17) 218 m 0 q [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (20, x20), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (133, x133)] (⟨0, 0, 218, m, .fence (.restricted .mbarInit), false⟩ :: ⟨0, 0, 220, m, .shfl, false⟩ :: ⟨0, 0, 226, (m + 1), .elect, false⟩ :: ⟨0, 0, 234, (m + 2), .init (goAt 0) 32, true⟩ :: ⟨0, 0, 236, (m + 2), .init (askedAt 0) 32, true⟩ :: ⟨0, 0, 238, (m + 2), .init (goAt 1) 32, true⟩ :: ⟨0, 0, 240, (m + 2), .init (askedAt 1) 32, true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.fence (pc := 218) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 219) (ns := [(rk k t.1)]) (w := (rk k t.1)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.shfl (pc := 220) h rfl rfl rfl (by omega) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 221) (ns := [(wp t), 3]) (w := (ind (¬wp t = 3))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.past (pc := 222) h rfl rfl rfl (ind_zero (not_not_intro hw)) ?_
  refine Go.alu (pc := 223) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 224) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 225) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect0 (pc := 226) h rfl rfl rfl (by omega) rfl ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.leave rfl (decide_eq_false hl) ?_
  refine Go.past (pc := 227) h rfl rfl rfl (ind_zero hl) ?_
  refine Go.alu (pc := 228) (ns := [(el t)]) (w := (el t)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 229) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 230) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (16, (wp t)), (20, x20), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (133, x133)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_h11 (h : Setup k d) {x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x20 x23 x24 x25 x27 x28 x30 x31 x52 x133 : Nat} (hw : wp t = 3) (hl : ln t = el t)
    (cont : Go k d t a n 241 (m + 2) 0 { q with fl := decide (ln t = el t) } [(2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (16, (wp t)), (20, x20), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (133, x133)] F) :
    Go k d t a (n + 23) 218 m 0 q [(1, (rk k t.1)), (2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (15, (wp t)), (16, (wp t)), (20, x20), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (133, x133)] (⟨0, 0, 218, m, .fence (.restricted .mbarInit), false⟩ :: ⟨0, 0, 220, m, .shfl, false⟩ :: ⟨0, 0, 226, (m + 1), .elect, false⟩ :: ⟨0, 0, 234, (m + 2), .init (goAt 0) 32, true⟩ :: ⟨0, 0, 236, (m + 2), .init (askedAt 0) 32, true⟩ :: ⟨0, 0, 238, (m + 2), .init (goAt 1) 32, true⟩ :: ⟨0, 0, 240, (m + 2), .init (askedAt 1) 32, true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.fence (pc := 218) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 219) (ns := [(rk k t.1)]) (w := (rk k t.1)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.shfl (pc := 220) h rfl rfl rfl (by omega) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 221) (ns := [(wp t), 3]) (w := (ind (¬wp t = 3))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.past (pc := 222) h rfl rfl rfl (ind_zero (not_not_intro hw)) ?_
  refine Go.alu (pc := 223) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 224) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 225) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect0 (pc := 226) h rfl rfl rfl (by omega) rfl ?_
  refine Go.aluYes (pc := 227) (ns := [1]) (v := 1) h rfl rfl rfl rfl rfl rfl rfl (ind_ne.2 hl) ?_
  refine Go.alu (pc := 228) (ns := [(el t)]) (w := (el t)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 229) (ns := [1, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 230) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 231) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 232) (ns := [(adr (rk k t.1) 0), 304]) (w := (adr (rk k t.1) 304)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 233) (ns := [32]) (w := 32) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.init (pc := 234) (o := 304) (cnt := 32) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 235) (ns := [(adr (rk k t.1) 0), 320]) (w := (adr (rk k t.1) 320)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 236) (o := 320) (cnt := 32) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 237) (ns := [(adr (rk k t.1) 0), 312]) (w := (adr (rk k t.1) 312)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 238) (o := 312) (cnt := 32) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 239) (ns := [(adr (rk k t.1) 0), 328]) (w := (adr (rk k t.1) 328)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.init (pc := 240) (o := 328) (cnt := 32) h rfl rfl rfl (by omega) (fun _ => decide_eq_true hl) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.sel (b' := [(2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, t.2.val), (16, (wp t)), (20, x20), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (133, x133)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_i00 (h : Setup k d) {x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x23 x24 x25 x27 x28 x30 x31 x52 x133 : Nat} (hw : ¬wp t = 0)
    (cont : Go k d t a n 252 m 0 q [(2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (20, 0), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (133, x133), (193, (ind (wp t = 2)))] F) :
    Go k d t a (n + 7) 241 m 0 q [(2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (20, 0), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (133, x133)] (⟨0, 0, 243, m, .fence (.restricted .mbarInit), false⟩ :: ⟨0, 0, 251, m, .fence (.restricted .mbarInit), false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.alu (pc := 241) (ns := [(wp t), 0]) (w := (ind (¬wp t = 0))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.alu (pc := 242) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.fence (pc := 243) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 244) (ns := [(ind (¬wp t = 0)), 1]) (w := 1) h rfl rfl rfl rfl rfl indOr1 ?_
  refine Go.taken (pc := 245) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 250) (ns := [(wp t), 2]) (w := (ind (wp t = 2))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.fence (pc := 251) h rfl rfl rfl (by omega) nofun ?_
  refine Go.sel (b' := [(2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (20, 0), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (133, x133), (193, (ind (wp t = 2)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_i01 (h : Setup k d) {x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x23 x24 x25 x27 x28 x30 x31 x52 x133 : Nat} (hw : ¬wp t = 0)
    (cont : Go k d t a n 252 m 0 q [(2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (20, 1), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (133, x133), (193, (ind (wp t = 2)))] F) :
    Go k d t a (n + 7) 241 m 0 q [(2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (20, 1), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (133, x133)] (⟨0, 0, 243, m, .fence (.restricted .mbarInit), false⟩ :: ⟨0, 0, 251, m, .fence (.restricted .mbarInit), false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.alu (pc := 241) (ns := [(wp t), 0]) (w := (ind (¬wp t = 0))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.alu (pc := 242) (ns := [1, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.fence (pc := 243) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 244) (ns := [(ind (¬wp t = 0)), 0]) (w := (ind (¬wp t = 0))) h rfl rfl rfl rfl rfl indOr0 ?_
  refine Go.taken (pc := 245) h rfl rfl rfl (ind_ne.2 hw) ?_
  refine Go.alu (pc := 250) (ns := [(wp t), 2]) (w := (ind (wp t = 2))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.fence (pc := 251) h rfl rfl rfl (by omega) nofun ?_
  refine Go.sel (b' := [(2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (20, 1), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (133, x133), (193, (ind (wp t = 2)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_i10 (h : Setup k d) {x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x23 x24 x25 x27 x28 x30 x31 x52 x133 : Nat} (hw : wp t = 0)
    (cont : Go k d t a n 252 m 0 q [(2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (20, 0), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (133, x133), (193, (ind (wp t = 2)))] F) :
    Go k d t a (n + 7) 241 m 0 q [(2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (20, 0), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (133, x133)] (⟨0, 0, 243, m, .fence (.restricted .mbarInit), false⟩ :: ⟨0, 0, 251, m, .fence (.restricted .mbarInit), false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.alu (pc := 241) (ns := [(wp t), 0]) (w := (ind (¬wp t = 0))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.alu (pc := 242) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.fence (pc := 243) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 244) (ns := [(ind (¬wp t = 0)), 1]) (w := 1) h rfl rfl rfl rfl rfl indOr1 ?_
  refine Go.taken (pc := 245) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 250) (ns := [(wp t), 2]) (w := (ind (wp t = 2))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.fence (pc := 251) h rfl rfl rfl (by omega) nofun ?_
  refine Go.sel (b' := [(2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (20, 0), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (133, x133), (193, (ind (wp t = 2)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_i11 (h : Setup k d) {x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x23 x24 x25 x27 x28 x30 x31 x52 x133 : Nat} (hw : wp t = 0)
    (cont : Go k d t a n 252 m 0 q [(2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (20, 1), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (133, x133), (193, (ind (wp t = 2)))] F) :
    Go k d t a (n + 11) 241 m 0 q [(2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (20, 1), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (133, x133)] (⟨0, 0, 243, m, .fence (.restricted .mbarInit), false⟩ :: ⟨0, 0, 249, m, .init doneAt 32, false⟩ :: ⟨0, 0, 251, m, .fence (.restricted .mbarInit), false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.alu (pc := 241) (ns := [(wp t), 0]) (w := (ind (¬wp t = 0))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.alu (pc := 242) (ns := [1, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.fence (pc := 243) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 244) (ns := [(ind (¬wp t = 0)), 0]) (w := (ind (¬wp t = 0))) h rfl rfl rfl rfl rfl indOr0 ?_
  refine Go.past (pc := 245) h rfl rfl rfl (ind_zero (not_not_intro hw)) ?_
  refine Go.alu (pc := 246) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 247) (ns := [(adr (rk k t.1) 0), 336]) (w := (adr (rk k t.1) 336)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 248) (ns := [32]) (w := 32) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.init (pc := 249) (o := 336) (cnt := 32) h rfl rfl rfl (by omega) nofun (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl ?_
  refine Go.alu (pc := 250) (ns := [(wp t), 2]) (w := (ind (wp t = 2))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.fence (pc := 251) h rfl rfl rfl (by omega) nofun ?_
  refine Go.sel (b' := [(2, x2), (3, x3), (4, x4), (5, x5), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (20, 1), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (133, x133), (193, (ind (wp t = 2)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_j00 (h : Setup k d) {x6 x7 x8 x9 x10 x11 x12 x13 x14 x20 x27 x28 x30 x31 x52 x133 : Nat} (hw : wp t = 0) (hr : rk k t.1 = 0) (hx : cx k t.1 % 2 = 0) (hy : cy k t.1 % 2 = 0)
    (cont : Go k d t a n 283 (m + 1) 1 q [(6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (20, x20), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (133, x133), (194, (cx k t.1)), (196, 5), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (200, 15), (201, 3)] F) :
    Go k d t a (n + 31) 252 m 0 q [(2, (cx k t.1)), (3, (cx k t.1 % 2)), (4, (cy k t.1 % 2)), (5, 0), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (20, x20), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (133, x133), (193, (ind (wp t = 2)))] (⟨0, 0, 252, m, .clu true, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.cluArr (pc := 252) h rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 253) (ns := [(cx k t.1)]) (w := (cx k t.1)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 254) (ns := [5]) (w := 5) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 255) (ns := [5, ((rk k t.1) % 2)]) (w := 5) h rfl rfl rfl rfl rfl (by rw [hr]; rfl) ?_
  refine Go.alu (pc := 256) (ns := [(cx k t.1 % 2)]) (w := (cx k t.1 % 2)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 257) (ns := [(cy k t.1 % 2)]) (w := (cy k t.1 % 2)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 258) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 259) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 260) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 261) h rfl rfl rfl (ind_zero (by omega)) ?_
  refine Go.alu (pc := 262) (ns := [(wp t), 0]) (w := (ind (¬wp t = 0))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.alu (pc := 263) (ns := [(cx k t.1 % 2), 1]) (w := 0) h rfl rfl rfl rfl rfl ((a_gtu ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 264) (ns := [(cy k t.1 % 2), 0]) (w := 0) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 265) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 266) (ns := [0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 267) (ns := [1, 0, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 268) (ns := [(cy k t.1 % 2), 1]) (w := 1) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.alu (pc := 269) (ns := [0, 1]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 270) (ns := [0, 4, 0]) (w := 4) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 271) (ns := [4, 1]) (w := 5) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 272) (ns := [0, 2, 0]) (w := 2) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 273) (ns := [2, 5]) (w := 7) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 274) (ns := [0, 8, 0]) (w := 8) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 275) (ns := [8, 7]) (w := 15) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (20, x20), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (133, x133), (194, (cx k t.1)), (196, 5), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (200, 15), (201, 0), (202, (ind (¬wp t = 0)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.past (pc := 276) h rfl rfl rfl (ind_zero (not_not_intro hw)) ?_
  refine Go.alu (pc := 277) (ns := [(cx k t.1 % 2), 4294967294]) (w := 0) h rfl rfl rfl rfl rfl (bitOff (by omega)) ?_
  refine Go.alu (pc := 278) (ns := [(cy k t.1 % 2), 1]) (w := 0) h rfl rfl rfl rfl rfl (shlLit (P := 2) (by decide) (by omega)) ?_
  refine Go.alu (pc := 279) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 280) (ns := [3]) (w := 3) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 281) (ns := [3, 0]) (w := 3) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 282) (ns := [3]) (w := 3) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (20, x20), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (133, x133), (194, (cx k t.1)), (196, 5), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (200, 15), (201, 3)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_j01 (h : Setup k d) {x6 x7 x8 x9 x10 x11 x12 x13 x14 x20 x27 x28 x30 x31 x52 x133 : Nat} (hw : wp t = 0) (hr : rk k t.1 = 1) (hx : cx k t.1 % 2 = 1) (hy : cy k t.1 % 2 = 0)
    (cont : Go k d t a n 283 (m + 1) 1 q [(6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (20, x20), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (133, x133), (194, (cx k t.1)), (196, 10), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (200, 15), (201, 3)] F) :
    Go k d t a (n + 31) 252 m 0 q [(2, (cx k t.1)), (3, (cx k t.1 % 2)), (4, (cy k t.1 % 2)), (5, 0), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (20, x20), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (133, x133), (193, (ind (wp t = 2)))] (⟨0, 0, 252, m, .clu true, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.cluArr (pc := 252) h rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 253) (ns := [(cx k t.1)]) (w := (cx k t.1)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 254) (ns := [5]) (w := 5) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 255) (ns := [5, ((rk k t.1) % 2)]) (w := 10) h rfl rfl rfl rfl rfl (by rw [hr]; rfl) ?_
  refine Go.alu (pc := 256) (ns := [(cx k t.1 % 2)]) (w := (cx k t.1 % 2)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 257) (ns := [(cy k t.1 % 2)]) (w := (cy k t.1 % 2)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 258) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 259) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 260) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 261) h rfl rfl rfl (ind_zero (by omega)) ?_
  refine Go.alu (pc := 262) (ns := [(wp t), 0]) (w := (ind (¬wp t = 0))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.alu (pc := 263) (ns := [(cx k t.1 % 2), 1]) (w := 0) h rfl rfl rfl rfl rfl ((a_gtu ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 264) (ns := [(cy k t.1 % 2), 0]) (w := 0) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 265) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 266) (ns := [0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 267) (ns := [1, 0, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 268) (ns := [(cy k t.1 % 2), 1]) (w := 1) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.alu (pc := 269) (ns := [0, 1]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 270) (ns := [0, 4, 0]) (w := 4) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 271) (ns := [4, 1]) (w := 5) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 272) (ns := [0, 2, 0]) (w := 2) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 273) (ns := [2, 5]) (w := 7) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 274) (ns := [0, 8, 0]) (w := 8) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 275) (ns := [8, 7]) (w := 15) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (20, x20), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (133, x133), (194, (cx k t.1)), (196, 10), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (200, 15), (201, 0), (202, (ind (¬wp t = 0)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.past (pc := 276) h rfl rfl rfl (ind_zero (not_not_intro hw)) ?_
  refine Go.alu (pc := 277) (ns := [(cx k t.1 % 2), 4294967294]) (w := 0) h rfl rfl rfl rfl rfl (bitOff (by omega)) ?_
  refine Go.alu (pc := 278) (ns := [(cy k t.1 % 2), 1]) (w := 0) h rfl rfl rfl rfl rfl (shlLit (P := 2) (by decide) (by omega)) ?_
  refine Go.alu (pc := 279) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 280) (ns := [3]) (w := 3) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 281) (ns := [3, 0]) (w := 3) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 282) (ns := [3]) (w := 3) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (20, x20), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (133, x133), (194, (cx k t.1)), (196, 10), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (200, 15), (201, 3)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_j02 (h : Setup k d) {x6 x7 x8 x9 x10 x11 x12 x13 x14 x20 x27 x28 x30 x31 x52 x133 : Nat} (hw : wp t = 0) (hr : rk k t.1 = 2) (hx : cx k t.1 % 2 = 0) (hy : cy k t.1 % 2 = 1)
    (cont : Go k d t a n 283 (m + 1) 1 q [(6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (20, x20), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (133, x133), (194, (cx k t.1)), (196, 5), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (200, 15), (201, 12)] F) :
    Go k d t a (n + 31) 252 m 0 q [(2, (cx k t.1)), (3, (cx k t.1 % 2)), (4, (cy k t.1 % 2)), (5, 0), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (20, x20), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (133, x133), (193, (ind (wp t = 2)))] (⟨0, 0, 252, m, .clu true, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.cluArr (pc := 252) h rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 253) (ns := [(cx k t.1)]) (w := (cx k t.1)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 254) (ns := [5]) (w := 5) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 255) (ns := [5, ((rk k t.1) % 2)]) (w := 5) h rfl rfl rfl rfl rfl (by rw [hr]; rfl) ?_
  refine Go.alu (pc := 256) (ns := [(cx k t.1 % 2)]) (w := (cx k t.1 % 2)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 257) (ns := [(cy k t.1 % 2)]) (w := (cy k t.1 % 2)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 258) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 259) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 260) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 261) h rfl rfl rfl (ind_zero (by omega)) ?_
  refine Go.alu (pc := 262) (ns := [(wp t), 0]) (w := (ind (¬wp t = 0))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.alu (pc := 263) (ns := [(cx k t.1 % 2), 1]) (w := 0) h rfl rfl rfl rfl rfl ((a_gtu ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 264) (ns := [(cy k t.1 % 2), 0]) (w := 1) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.alu (pc := 265) (ns := [0, 1]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 266) (ns := [0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 267) (ns := [1, 0, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 268) (ns := [(cy k t.1 % 2), 1]) (w := 0) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 269) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 270) (ns := [0, 4, 0]) (w := 4) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 271) (ns := [4, 1]) (w := 5) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 272) (ns := [0, 2, 0]) (w := 2) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 273) (ns := [2, 5]) (w := 7) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 274) (ns := [0, 8, 0]) (w := 8) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 275) (ns := [8, 7]) (w := 15) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (20, x20), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (133, x133), (194, (cx k t.1)), (196, 5), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (200, 15), (201, 0), (202, (ind (¬wp t = 0)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.past (pc := 276) h rfl rfl rfl (ind_zero (not_not_intro hw)) ?_
  refine Go.alu (pc := 277) (ns := [(cx k t.1 % 2), 4294967294]) (w := 0) h rfl rfl rfl rfl rfl (bitOff (by omega)) ?_
  refine Go.alu (pc := 278) (ns := [(cy k t.1 % 2), 1]) (w := 2) h rfl rfl rfl rfl rfl (shlLit (P := 2) (by decide) (by omega)) ?_
  refine Go.alu (pc := 279) (ns := [2, 0]) (w := 2) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 280) (ns := [3]) (w := 3) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 281) (ns := [3, 2]) (w := 12) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 282) (ns := [12]) (w := 12) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (20, x20), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (133, x133), (194, (cx k t.1)), (196, 5), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (200, 15), (201, 12)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_j03 (h : Setup k d) {x6 x7 x8 x9 x10 x11 x12 x13 x14 x20 x27 x28 x30 x31 x52 x133 : Nat} (hw : wp t = 0) (hr : rk k t.1 = 3) (hx : cx k t.1 % 2 = 1) (hy : cy k t.1 % 2 = 1)
    (cont : Go k d t a n 283 (m + 1) 1 q [(6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (20, x20), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (133, x133), (194, (cx k t.1)), (196, 10), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (200, 15), (201, 12)] F) :
    Go k d t a (n + 31) 252 m 0 q [(2, (cx k t.1)), (3, (cx k t.1 % 2)), (4, (cy k t.1 % 2)), (5, 0), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (20, x20), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (133, x133), (193, (ind (wp t = 2)))] (⟨0, 0, 252, m, .clu true, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.cluArr (pc := 252) h rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 253) (ns := [(cx k t.1)]) (w := (cx k t.1)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 254) (ns := [5]) (w := 5) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 255) (ns := [5, ((rk k t.1) % 2)]) (w := 10) h rfl rfl rfl rfl rfl (by rw [hr]; rfl) ?_
  refine Go.alu (pc := 256) (ns := [(cx k t.1 % 2)]) (w := (cx k t.1 % 2)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 257) (ns := [(cy k t.1 % 2)]) (w := (cy k t.1 % 2)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 258) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 259) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 260) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 261) h rfl rfl rfl (ind_zero (by omega)) ?_
  refine Go.alu (pc := 262) (ns := [(wp t), 0]) (w := (ind (¬wp t = 0))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.alu (pc := 263) (ns := [(cx k t.1 % 2), 1]) (w := 0) h rfl rfl rfl rfl rfl ((a_gtu ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 264) (ns := [(cy k t.1 % 2), 0]) (w := 1) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.alu (pc := 265) (ns := [0, 1]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 266) (ns := [0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 267) (ns := [1, 0, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 268) (ns := [(cy k t.1 % 2), 1]) (w := 0) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 269) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 270) (ns := [0, 4, 0]) (w := 4) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 271) (ns := [4, 1]) (w := 5) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 272) (ns := [0, 2, 0]) (w := 2) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 273) (ns := [2, 5]) (w := 7) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 274) (ns := [0, 8, 0]) (w := 8) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 275) (ns := [8, 7]) (w := 15) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (20, x20), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (133, x133), (194, (cx k t.1)), (196, 10), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (200, 15), (201, 0), (202, (ind (¬wp t = 0)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.past (pc := 276) h rfl rfl rfl (ind_zero (not_not_intro hw)) ?_
  refine Go.alu (pc := 277) (ns := [(cx k t.1 % 2), 4294967294]) (w := 0) h rfl rfl rfl rfl rfl (bitOff (by omega)) ?_
  refine Go.alu (pc := 278) (ns := [(cy k t.1 % 2), 1]) (w := 2) h rfl rfl rfl rfl rfl (shlLit (P := 2) (by decide) (by omega)) ?_
  refine Go.alu (pc := 279) (ns := [2, 0]) (w := 2) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 280) (ns := [3]) (w := 3) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 281) (ns := [3, 2]) (w := 12) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 282) (ns := [12]) (w := 12) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (20, x20), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (133, x133), (194, (cx k t.1)), (196, 10), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (200, 15), (201, 12)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_j10 (h : Setup k d) {x6 x7 x8 x9 x10 x11 x12 x13 x14 x20 x27 x28 x30 x31 x52 x133 : Nat} (hw : wp t ≠ 0 ∧ wp t ≠ 2) (hr : rk k t.1 = 0) (hx : cx k t.1 % 2 = 0) (hy : cy k t.1 % 2 = 0)
    (cont : Go k d t a n 283 (m + 1) 1 q [(6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (20, x20), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (133, x133), (194, (cx k t.1)), (196, 5), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (200, 15), (201, 0)] F) :
    Go k d t a (n + 25) 252 m 0 q [(2, (cx k t.1)), (3, (cx k t.1 % 2)), (4, (cy k t.1 % 2)), (5, 0), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (20, x20), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (133, x133), (193, (ind (wp t = 2)))] (⟨0, 0, 252, m, .clu true, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.cluArr (pc := 252) h rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 253) (ns := [(cx k t.1)]) (w := (cx k t.1)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 254) (ns := [5]) (w := 5) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 255) (ns := [5, ((rk k t.1) % 2)]) (w := 5) h rfl rfl rfl rfl rfl (by rw [hr]; rfl) ?_
  refine Go.alu (pc := 256) (ns := [(cx k t.1 % 2)]) (w := (cx k t.1 % 2)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 257) (ns := [(cy k t.1 % 2)]) (w := (cy k t.1 % 2)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 258) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 259) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 260) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 261) h rfl rfl rfl (ind_zero (by omega)) ?_
  refine Go.alu (pc := 262) (ns := [(wp t), 0]) (w := (ind (¬wp t = 0))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.alu (pc := 263) (ns := [(cx k t.1 % 2), 1]) (w := 0) h rfl rfl rfl rfl rfl ((a_gtu ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 264) (ns := [(cy k t.1 % 2), 0]) (w := 0) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 265) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 266) (ns := [0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 267) (ns := [1, 0, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 268) (ns := [(cy k t.1 % 2), 1]) (w := 1) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.alu (pc := 269) (ns := [0, 1]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 270) (ns := [0, 4, 0]) (w := 4) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 271) (ns := [4, 1]) (w := 5) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 272) (ns := [0, 2, 0]) (w := 2) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 273) (ns := [2, 5]) (w := 7) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 274) (ns := [0, 8, 0]) (w := 8) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 275) (ns := [8, 7]) (w := 15) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (20, x20), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (133, x133), (194, (cx k t.1)), (196, 5), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (200, 15), (201, 0), (202, (ind (¬wp t = 0)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.taken (pc := 276) h rfl rfl rfl (ind_ne.2 (by omega)) ?_
  refine Go.sel (b' := [(6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (20, x20), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (133, x133), (194, (cx k t.1)), (196, 5), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (200, 15), (201, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_j11 (h : Setup k d) {x6 x7 x8 x9 x10 x11 x12 x13 x14 x20 x27 x28 x30 x31 x52 x133 : Nat} (hw : wp t ≠ 0 ∧ wp t ≠ 2) (hr : rk k t.1 = 1) (hx : cx k t.1 % 2 = 1) (hy : cy k t.1 % 2 = 0)
    (cont : Go k d t a n 283 (m + 1) 1 q [(6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (20, x20), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (133, x133), (194, (cx k t.1)), (196, 10), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (200, 15), (201, 0)] F) :
    Go k d t a (n + 25) 252 m 0 q [(2, (cx k t.1)), (3, (cx k t.1 % 2)), (4, (cy k t.1 % 2)), (5, 0), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (20, x20), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (133, x133), (193, (ind (wp t = 2)))] (⟨0, 0, 252, m, .clu true, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.cluArr (pc := 252) h rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 253) (ns := [(cx k t.1)]) (w := (cx k t.1)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 254) (ns := [5]) (w := 5) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 255) (ns := [5, ((rk k t.1) % 2)]) (w := 10) h rfl rfl rfl rfl rfl (by rw [hr]; rfl) ?_
  refine Go.alu (pc := 256) (ns := [(cx k t.1 % 2)]) (w := (cx k t.1 % 2)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 257) (ns := [(cy k t.1 % 2)]) (w := (cy k t.1 % 2)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 258) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 259) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 260) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 261) h rfl rfl rfl (ind_zero (by omega)) ?_
  refine Go.alu (pc := 262) (ns := [(wp t), 0]) (w := (ind (¬wp t = 0))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.alu (pc := 263) (ns := [(cx k t.1 % 2), 1]) (w := 0) h rfl rfl rfl rfl rfl ((a_gtu ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 264) (ns := [(cy k t.1 % 2), 0]) (w := 0) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 265) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 266) (ns := [0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 267) (ns := [1, 0, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 268) (ns := [(cy k t.1 % 2), 1]) (w := 1) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.alu (pc := 269) (ns := [0, 1]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 270) (ns := [0, 4, 0]) (w := 4) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 271) (ns := [4, 1]) (w := 5) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 272) (ns := [0, 2, 0]) (w := 2) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 273) (ns := [2, 5]) (w := 7) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 274) (ns := [0, 8, 0]) (w := 8) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 275) (ns := [8, 7]) (w := 15) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (20, x20), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (133, x133), (194, (cx k t.1)), (196, 10), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (200, 15), (201, 0), (202, (ind (¬wp t = 0)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.taken (pc := 276) h rfl rfl rfl (ind_ne.2 (by omega)) ?_
  refine Go.sel (b' := [(6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (20, x20), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (133, x133), (194, (cx k t.1)), (196, 10), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (200, 15), (201, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_j12 (h : Setup k d) {x6 x7 x8 x9 x10 x11 x12 x13 x14 x20 x27 x28 x30 x31 x52 x133 : Nat} (hw : wp t ≠ 0 ∧ wp t ≠ 2) (hr : rk k t.1 = 2) (hx : cx k t.1 % 2 = 0) (hy : cy k t.1 % 2 = 1)
    (cont : Go k d t a n 283 (m + 1) 1 q [(6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (20, x20), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (133, x133), (194, (cx k t.1)), (196, 5), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (200, 15), (201, 0)] F) :
    Go k d t a (n + 25) 252 m 0 q [(2, (cx k t.1)), (3, (cx k t.1 % 2)), (4, (cy k t.1 % 2)), (5, 0), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (20, x20), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (133, x133), (193, (ind (wp t = 2)))] (⟨0, 0, 252, m, .clu true, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.cluArr (pc := 252) h rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 253) (ns := [(cx k t.1)]) (w := (cx k t.1)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 254) (ns := [5]) (w := 5) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 255) (ns := [5, ((rk k t.1) % 2)]) (w := 5) h rfl rfl rfl rfl rfl (by rw [hr]; rfl) ?_
  refine Go.alu (pc := 256) (ns := [(cx k t.1 % 2)]) (w := (cx k t.1 % 2)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 257) (ns := [(cy k t.1 % 2)]) (w := (cy k t.1 % 2)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 258) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 259) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 260) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 261) h rfl rfl rfl (ind_zero (by omega)) ?_
  refine Go.alu (pc := 262) (ns := [(wp t), 0]) (w := (ind (¬wp t = 0))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.alu (pc := 263) (ns := [(cx k t.1 % 2), 1]) (w := 0) h rfl rfl rfl rfl rfl ((a_gtu ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 264) (ns := [(cy k t.1 % 2), 0]) (w := 1) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.alu (pc := 265) (ns := [0, 1]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 266) (ns := [0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 267) (ns := [1, 0, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 268) (ns := [(cy k t.1 % 2), 1]) (w := 0) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 269) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 270) (ns := [0, 4, 0]) (w := 4) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 271) (ns := [4, 1]) (w := 5) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 272) (ns := [0, 2, 0]) (w := 2) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 273) (ns := [2, 5]) (w := 7) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 274) (ns := [0, 8, 0]) (w := 8) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 275) (ns := [8, 7]) (w := 15) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (20, x20), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (133, x133), (194, (cx k t.1)), (196, 5), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (200, 15), (201, 0), (202, (ind (¬wp t = 0)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.taken (pc := 276) h rfl rfl rfl (ind_ne.2 (by omega)) ?_
  refine Go.sel (b' := [(6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (20, x20), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (133, x133), (194, (cx k t.1)), (196, 5), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (200, 15), (201, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_j13 (h : Setup k d) {x6 x7 x8 x9 x10 x11 x12 x13 x14 x20 x27 x28 x30 x31 x52 x133 : Nat} (hw : wp t ≠ 0 ∧ wp t ≠ 2) (hr : rk k t.1 = 3) (hx : cx k t.1 % 2 = 1) (hy : cy k t.1 % 2 = 1)
    (cont : Go k d t a n 283 (m + 1) 1 q [(6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (20, x20), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (133, x133), (194, (cx k t.1)), (196, 10), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (200, 15), (201, 0)] F) :
    Go k d t a (n + 25) 252 m 0 q [(2, (cx k t.1)), (3, (cx k t.1 % 2)), (4, (cy k t.1 % 2)), (5, 0), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (20, x20), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (133, x133), (193, (ind (wp t = 2)))] (⟨0, 0, 252, m, .clu true, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.cluArr (pc := 252) h rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 253) (ns := [(cx k t.1)]) (w := (cx k t.1)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 254) (ns := [5]) (w := 5) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 255) (ns := [5, ((rk k t.1) % 2)]) (w := 10) h rfl rfl rfl rfl rfl (by rw [hr]; rfl) ?_
  refine Go.alu (pc := 256) (ns := [(cx k t.1 % 2)]) (w := (cx k t.1 % 2)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 257) (ns := [(cy k t.1 % 2)]) (w := (cy k t.1 % 2)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 258) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 259) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 260) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 261) h rfl rfl rfl (ind_zero (by omega)) ?_
  refine Go.alu (pc := 262) (ns := [(wp t), 0]) (w := (ind (¬wp t = 0))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.alu (pc := 263) (ns := [(cx k t.1 % 2), 1]) (w := 0) h rfl rfl rfl rfl rfl ((a_gtu ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 264) (ns := [(cy k t.1 % 2), 0]) (w := 1) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.alu (pc := 265) (ns := [0, 1]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 266) (ns := [0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 267) (ns := [1, 0, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 268) (ns := [(cy k t.1 % 2), 1]) (w := 0) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 269) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 270) (ns := [0, 4, 0]) (w := 4) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 271) (ns := [4, 1]) (w := 5) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 272) (ns := [0, 2, 0]) (w := 2) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 273) (ns := [2, 5]) (w := 7) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 274) (ns := [0, 8, 0]) (w := 8) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 275) (ns := [8, 7]) (w := 15) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (20, x20), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (133, x133), (194, (cx k t.1)), (196, 10), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (200, 15), (201, 0), (202, (ind (¬wp t = 0)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.taken (pc := 276) h rfl rfl rfl (ind_ne.2 (by omega)) ?_
  refine Go.sel (b' := [(6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (20, x20), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (133, x133), (194, (cx k t.1)), (196, 10), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (200, 15), (201, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_j20 (h : Setup k d) {x6 x7 x8 x9 x10 x11 x12 x13 x14 x20 x27 x28 x30 x31 x52 x133 : Nat} (hw : wp t = 2) (hr : rk k t.1 = 0) (hx : cx k t.1 % 2 = 0) (hy : cy k t.1 % 2 = 0)
    (cont : Go k d t a n 283 (m + 1) 1 q [(6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (20, x20), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (133, x133), (194, (cx k t.1)), (196, 5), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (200, 0), (201, 0)] F) :
    Go k d t a (n + 10) 252 m 0 q [(2, (cx k t.1)), (3, (cx k t.1 % 2)), (4, (cy k t.1 % 2)), (5, 0), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (20, x20), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (133, x133), (193, (ind (wp t = 2)))] (⟨0, 0, 252, m, .clu true, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.cluArr (pc := 252) h rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 253) (ns := [(cx k t.1)]) (w := (cx k t.1)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 254) (ns := [5]) (w := 5) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 255) (ns := [5, ((rk k t.1) % 2)]) (w := 5) h rfl rfl rfl rfl rfl (by rw [hr]; rfl) ?_
  refine Go.alu (pc := 256) (ns := [(cx k t.1 % 2)]) (w := (cx k t.1 % 2)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 257) (ns := [(cy k t.1 % 2)]) (w := (cy k t.1 % 2)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 258) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 259) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 260) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 261) h rfl rfl rfl (ind_ne.2 hw) ?_
  refine Go.sel (b' := [(6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (20, x20), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (133, x133), (194, (cx k t.1)), (196, 5), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (200, 0), (201, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_j21 (h : Setup k d) {x6 x7 x8 x9 x10 x11 x12 x13 x14 x20 x27 x28 x30 x31 x52 x133 : Nat} (hw : wp t = 2) (hr : rk k t.1 = 1) (hx : cx k t.1 % 2 = 1) (hy : cy k t.1 % 2 = 0)
    (cont : Go k d t a n 283 (m + 1) 1 q [(6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (20, x20), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (133, x133), (194, (cx k t.1)), (196, 10), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (200, 0), (201, 0)] F) :
    Go k d t a (n + 10) 252 m 0 q [(2, (cx k t.1)), (3, (cx k t.1 % 2)), (4, (cy k t.1 % 2)), (5, 0), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (20, x20), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (133, x133), (193, (ind (wp t = 2)))] (⟨0, 0, 252, m, .clu true, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.cluArr (pc := 252) h rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 253) (ns := [(cx k t.1)]) (w := (cx k t.1)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 254) (ns := [5]) (w := 5) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 255) (ns := [5, ((rk k t.1) % 2)]) (w := 10) h rfl rfl rfl rfl rfl (by rw [hr]; rfl) ?_
  refine Go.alu (pc := 256) (ns := [(cx k t.1 % 2)]) (w := (cx k t.1 % 2)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 257) (ns := [(cy k t.1 % 2)]) (w := (cy k t.1 % 2)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 258) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 259) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 260) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 261) h rfl rfl rfl (ind_ne.2 hw) ?_
  refine Go.sel (b' := [(6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (20, x20), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (133, x133), (194, (cx k t.1)), (196, 10), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (200, 0), (201, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_j22 (h : Setup k d) {x6 x7 x8 x9 x10 x11 x12 x13 x14 x20 x27 x28 x30 x31 x52 x133 : Nat} (hw : wp t = 2) (hr : rk k t.1 = 2) (hx : cx k t.1 % 2 = 0) (hy : cy k t.1 % 2 = 1)
    (cont : Go k d t a n 283 (m + 1) 1 q [(6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (20, x20), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (133, x133), (194, (cx k t.1)), (196, 5), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (200, 0), (201, 0)] F) :
    Go k d t a (n + 10) 252 m 0 q [(2, (cx k t.1)), (3, (cx k t.1 % 2)), (4, (cy k t.1 % 2)), (5, 0), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (20, x20), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (133, x133), (193, (ind (wp t = 2)))] (⟨0, 0, 252, m, .clu true, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.cluArr (pc := 252) h rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 253) (ns := [(cx k t.1)]) (w := (cx k t.1)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 254) (ns := [5]) (w := 5) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 255) (ns := [5, ((rk k t.1) % 2)]) (w := 5) h rfl rfl rfl rfl rfl (by rw [hr]; rfl) ?_
  refine Go.alu (pc := 256) (ns := [(cx k t.1 % 2)]) (w := (cx k t.1 % 2)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 257) (ns := [(cy k t.1 % 2)]) (w := (cy k t.1 % 2)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 258) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 259) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 260) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 261) h rfl rfl rfl (ind_ne.2 hw) ?_
  refine Go.sel (b' := [(6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (20, x20), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (133, x133), (194, (cx k t.1)), (196, 5), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (200, 0), (201, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_j23 (h : Setup k d) {x6 x7 x8 x9 x10 x11 x12 x13 x14 x20 x27 x28 x30 x31 x52 x133 : Nat} (hw : wp t = 2) (hr : rk k t.1 = 3) (hx : cx k t.1 % 2 = 1) (hy : cy k t.1 % 2 = 1)
    (cont : Go k d t a n 283 (m + 1) 1 q [(6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (20, x20), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (133, x133), (194, (cx k t.1)), (196, 10), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (200, 0), (201, 0)] F) :
    Go k d t a (n + 10) 252 m 0 q [(2, (cx k t.1)), (3, (cx k t.1 % 2)), (4, (cy k t.1 % 2)), (5, 0), (6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (20, x20), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (133, x133), (193, (ind (wp t = 2)))] (⟨0, 0, 252, m, .clu true, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  refine Go.cluArr (pc := 252) h rfl rfl rfl (by omega) ?_
  refine Go.alu (pc := 253) (ns := [(cx k t.1)]) (w := (cx k t.1)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 254) (ns := [5]) (w := 5) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 255) (ns := [5, ((rk k t.1) % 2)]) (w := 10) h rfl rfl rfl rfl rfl (by rw [hr]; rfl) ?_
  refine Go.alu (pc := 256) (ns := [(cx k t.1 % 2)]) (w := (cx k t.1 % 2)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 257) (ns := [(cy k t.1 % 2)]) (w := (cy k t.1 % 2)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 258) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 259) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 260) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 261) h rfl rfl rfl (ind_ne.2 hw) ?_
  refine Go.sel (b' := [(6, x6), (7, x7), (8, x8), (9, x9), (10, x10), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (20, x20), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (133, x133), (194, (cx k t.1)), (196, 10), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (200, 0), (201, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_k1 (h : Setup k d) {x8 x9 x11 x12 x13 x14 x20 x23 x24 x25 x27 x28 x30 x31 x52 x133 x196 x197 x198 x200 x201 : Nat} (ht : turned k)
    (cont : Go k d t a n 363 (m + 1) 2 q [(8, x8), (9, x9), (10, 262144), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (20, x20), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (133, x133), (194, (cx k t.1)), (196, x196), (197, x197), (198, x198), (200, x200), (201, x201), (220, (across2 k t.1 (fun _ => 0) 0)), (221, 0), (222, 0), (224, (down2 k t.1 (fun _ => 0) 0)), (281, (field k 1968 4)), (299, (ind (¬wp t = 2)))] F) :
    Go k d t a (n + 26) 283 m 1 q [(6, (cy k t.1)), (7, 0), (8, x8), (9, x9), (10, 262144), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (20, x20), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (133, x133), (194, (cx k t.1)), (196, x196), (197, x197), (198, x198), (200, x200), (201, x201)] (⟨0, 0, 362, m, .clu false, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have htd := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  have ho : field k 1968 4 = 1 := by rw [h.host.order]; simp [ht]
  have hh := h.half
  obtain ⟨gx, gy, hg, -, -, -, -, h5, h6⟩ := h.grid
  have hpl := h.place t.1.isLt; have h7 := hpl.2.1; have h8 := hpl.2.2.1; rw [hg] at h7 h8; simp only at h7 h8
  refine Go.alu (pc := 283) (ns := [(cy k t.1)]) (w := (cy k t.1)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 284) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.known (pc := 285) (o := 1956) (z := 0) h rfl rfl rfl rfl (by decide) (by decide) h.host.swizzle ?_
  refine Go.alu (pc := 286) (ns := [0, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 287) (ns := [(cx k t.1)]) (w := (cx k t.1)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 288) h rfl rfl rfl (by decide) ?_
  refine Go.known (pc := 343) (o := 1968) (z := (field k 1968 4)) h rfl rfl rfl rfl (by decide) (by decide) rfl ?_
  refine Go.alu (pc := 344) (ns := [(field k 1968 4), 1]) (w := 0) h rfl rfl rfl rfl rfl (by rw [ho]; rfl) ?_
  refine Go.past (pc := 345) h rfl rfl rfl rfl ?_
  refine Go.known (pc := 346) (o := 1952) (z := 0) h rfl rfl rfl rfl (by decide) (by decide) hh.2.2.2.2.2 ?_
  refine Go.known4 (pc := 347) (o := 1936) (z0 := 2147483648) (z1 := 0) (z2 := 2) (z3 := 2147483648) h rfl rfl rfl rfl (by decide) (by decide) hh.2.1 hh.2.2.1 hh.2.2.2.1 hh.2.2.2.2.1 ?_
  refine Go.known (pc := 348) (o := 1932) (z := 2) h rfl rfl rfl rfl (by decide) (by decide) hh.1 ?_
  refine Go.alu (pc := 349) (ns := [2, 1]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 350) (ns := [(cx k t.1), 2147483648]) (w := (cx k t.1 / 2)) h rfl rfl rfl rfl rfl (half (by omega)) ?_
  refine Go.alu (pc := 351) (ns := [(cx k t.1 / 2), 0]) (w := (cx k t.1 / 2)) h rfl rfl rfl rfl rfl ((a_shr_div (P := 1) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 352) (ns := [(cx k t.1), (cx k t.1 / 2), 0]) (w := (cx k t.1 / 2)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 353) (ns := [2, 1]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 354) (ns := [(cy k t.1), 2147483648]) (w := (cy k t.1 / 2)) h rfl rfl rfl rfl rfl (half (by omega)) ?_
  refine Go.alu (pc := 355) (ns := [(cy k t.1 / 2), 0]) (w := (cy k t.1 / 2)) h rfl rfl rfl rfl rfl ((a_shr_div (P := 1) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 356) (ns := [(cy k t.1), (cy k t.1 / 2), 0]) (w := (cy k t.1 / 2)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 357) (ns := [(cy k t.1 / 2), (cx k t.1 / 2)]) (w := (ofInt 32 ((cy k t.1 / 2 : Nat) - (cx k t.1 / 2 : Nat) : Int))) h rfl rfl rfl rfl rfl (a_sub ..) ?_
  refine Go.alu (pc := 358) (ns := [(ofInt 32 ((cy k t.1 / 2 : Nat) - (cx k t.1 / 2 : Nat) : Int)), 2, (cx k t.1)]) (w := (down2 k t.1 (fun _ => 0) 0)) h rfl rfl rfl rfl rfl ((turnd rfl (by omega)).trans (by simp only [down2, corner, ht, ite_true]; omega)) ?_
  refine Go.alu (pc := 359) (ns := [(cx k t.1 / 2), (cy k t.1 / 2)]) (w := (ofInt 32 ((cx k t.1 / 2 : Nat) - (cy k t.1 / 2 : Nat) : Int))) h rfl rfl rfl rfl rfl (a_sub ..) ?_
  refine Go.alu (pc := 360) (ns := [(ofInt 32 ((cx k t.1 / 2 : Nat) - (cy k t.1 / 2 : Nat) : Int)), 2, (cy k t.1)]) (w := (across2 k t.1 (fun _ => 0) 0)) h rfl rfl rfl rfl rfl ((turnd rfl (by omega)).trans (by simp only [across2, corner, ht, ite_true]; omega)) ?_
  refine Go.sel (b' := [(8, x8), (9, x9), (10, 262144), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (20, x20), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (133, x133), (194, (cx k t.1)), (196, x196), (197, x197), (198, x198), (200, x200), (201, x201), (220, (across2 k t.1 (fun _ => 0) 0)), (221, 0), (222, 0), (224, (down2 k t.1 (fun _ => 0) 0)), (281, (field k 1968 4))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 361) (ns := [(wp t), 2]) (w := (ind (¬wp t = 2))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.cluWait (pc := 362) h rfl rfl rfl (by omega) ?_
  refine Go.sel (b' := [(8, x8), (9, x9), (10, 262144), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (20, x20), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (133, x133), (194, (cx k t.1)), (196, x196), (197, x197), (198, x198), (200, x200), (201, x201), (220, (across2 k t.1 (fun _ => 0) 0)), (221, 0), (222, 0), (224, (down2 k t.1 (fun _ => 0) 0)), (281, (field k 1968 4)), (299, (ind (¬wp t = 2)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem open_k0 (h : Setup k d) {x8 x9 x11 x12 x13 x14 x20 x23 x24 x25 x27 x28 x30 x31 x52 x133 x196 x197 x198 x200 x201 : Nat} (ht : ¬turned k)
    (cont : Go k d t a n 363 (m + 1) 2 q [(8, x8), (9, x9), (10, 262144), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (20, x20), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (133, x133), (194, (cx k t.1)), (196, x196), (197, x197), (198, x198), (200, x200), (201, x201), (220, (across2 k t.1 (fun _ => 0) 0)), (221, 0), (222, 0), (224, (down2 k t.1 (fun _ => 0) 0)), (281, (field k 1968 4)), (299, (ind (¬wp t = 2)))] F) :
    Go k d t a (n + 11) 283 m 1 q [(6, (cy k t.1)), (7, 0), (8, x8), (9, x9), (10, 262144), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (20, x20), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (133, x133), (194, (cx k t.1)), (196, x196), (197, x197), (198, x198), (200, x200), (201, x201)] (⟨0, 0, 362, m, .clu false, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have htd := h.tid t; have hwp : wp t = t.2.val / 32 := rfl
  have ho : field k 1968 4 = 0 := by rw [h.host.order]; simp [ht]
  have hh := h.half
  obtain ⟨gx, gy, hg, -, -, -, -, h5, h6⟩ := h.grid
  have hpl := h.place t.1.isLt; have h7 := hpl.2.1; have h8 := hpl.2.2.1; rw [hg] at h7 h8; simp only at h7 h8
  have e1 : cx k t.1 = down2 k t.1 (fun _ => 0) 0 := (by simp only [down2, corner, ht, ite_false]; omega)
  have e2 : cy k t.1 = across2 k t.1 (fun _ => 0) 0 := (by simp only [across2, corner, ht, ite_false]; omega)
  refine Go.alu (pc := 283) (ns := [(cy k t.1)]) (w := (cy k t.1)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 284) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.known (pc := 285) (o := 1956) (z := 0) h rfl rfl rfl rfl (by decide) (by decide) h.host.swizzle ?_
  refine Go.alu (pc := 286) (ns := [0, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 287) (ns := [(cx k t.1)]) (w := (cx k t.1)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 288) h rfl rfl rfl (by decide) ?_
  refine Go.known (pc := 343) (o := 1968) (z := (field k 1968 4)) h rfl rfl rfl rfl (by decide) (by decide) rfl ?_
  refine Go.alu (pc := 344) (ns := [(field k 1968 4), 1]) (w := 1) h rfl rfl rfl rfl rfl (by rw [ho]; rfl) ?_
  refine Go.taken (pc := 345) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(8, x8), (9, x9), (10, 262144), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (20, x20), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (133, x133), (194, (cx k t.1)), (196, x196), (197, x197), (198, x198), (200, x200), (201, x201), (220, (across2 k t.1 (fun _ => 0) 0)), (221, 0), (222, 0), (224, (down2 k t.1 (fun _ => 0) 0)), (281, (field k 1968 4))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, congrArg some e2, rfl, rfl, congrArg some e1, rfl, trivial⟩ ?_
  refine Go.alu (pc := 361) (ns := [(wp t), 2]) (w := (ind (¬wp t = 2))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.cluWait (pc := 362) h rfl rfl rfl (by omega) ?_
  refine Go.sel (b' := [(8, x8), (9, x9), (10, 262144), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (20, x20), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (133, x133), (194, (cx k t.1)), (196, x196), (197, x197), (198, x198), (200, x200), (201, x201), (220, (across2 k t.1 (fun _ => 0) 0)), (221, 0), (222, 0), (224, (down2 k t.1 (fun _ => 0) 0)), (281, (field k 1968 4)), (299, (ind (¬wp t = 2)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

end
end Lachesis.GemmListener
