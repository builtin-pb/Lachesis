import Kernels.MegaMoeEightGpus.Loops
import Kernels.MegaMoeEightGpus.Tasks
import Kernels.MegaMoeEightGpus.GWho
import Kernels.MegaMoeEightGpus.Heard
import Kernels.MegaMoeEightGpus.TotalDef
import Kernels.MegaMoeEightGpus.ArithRow
import Kernels.MegaMoeEightGpus.Say

/-! # What the lanes that pull know of the experts

Lane `l` of warps 0 to 3 waits for the sums of experts `l` and `l + 32` (491, 512) and works out how high their blocks are; a warp hears an expert's numbers from the lane that has them (563, 580). -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

/-- What a division gives. -/
theorem div_is {x y n : Nat} (h : AluOp.gives (.div 32 false) [x, y] n = true) (hy : y % 2 ^ 32 ≠ 0) : n = x % 2 ^ 32 / (y % 2 ^ 32) := by
  have e1 : AluOp.gives (.div 32 false) [x, y] n = (match (if y % 2 ^ 32 = 0 then some (fun n => decide (n < 2 ^ 32)) else none : Option (Nat → Bool)) with | some ok => ok n | none => n == x % 2 ^ 32 / (y % 2 ^ 32)) := rfl
  rw [e1, ite_eq_right hy] at h
  exact beq_iff_eq.1 h

/-- **The kernel's experts get at most as many rows as the ranks have**, six for each of 2,048. -/
theorem rows_small (h : Setup k C) : ∑ e ∈ Finset.range 48, rowsFor k C e ≤ 98304 := by
  have h1 : ∀ s : Fin 8, ∑ e ∈ Finset.range 48, C.sent k.j s k.r e ≤ 12288 := fun s => by
    obtain ⟨_, hC, -⟩ := h.all
    obtain ⟨_, -, -, hR⟩ := hC.kernels k.j k.rows h.rows s s.isLt
    have hr := hR.rows
    simp only [Calls.sent]
    rw [← Finset.card_biUnion fun e _ e' _ hne => Finset.disjoint_left.2 fun x hx hx' => hne (by simp only [Calls.places, Finset.mem_filter] at hx hx'; omega)]
    refine (Finset.card_le_card (Finset.biUnion_subset.2 fun e _ => Finset.filter_subset _ _)).trans ?_
    rw [Finset.card_product, Finset.card_range, Finset.card_range, h.rows, Option.getD_some]; omega
  simp only [rowsFor]
  rw [Finset.sum_comm]
  exact (Finset.sum_le_card_nsmul _ _ 12288 fun s _ => h1 s).trans (by simp)
theorem World.rows_le (W : World k C) {e : Nat} (h : e < 48) : rowsFor k C e ≤ 98304 := (Finset.single_le_sum (f := rowsFor k C) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 h)).trans (rows_small W.set)

local notation "N" => rowsFor k C

/-- The experts' rows that lane `l` waits for at 512: of expert `l + 32`, if there is one. -/
def upper (k : Job) (C : Calls) (l : Nat) : Nat := if l < 16 then rowsFor k C (l + 32) else 0
theorem World.upper_le (W : World k C) (l : Nat) : upper k C l ≤ 98304 := by
  unfold upper; split; exacts [W.rows_le (by omega), Nat.zero_le _]

def mostT (v : Nat) : Term := .ternary .selp (.lit 1) (.binary (.shr 32 false) (.binary (.mulHi 32 false) (.binary (.add 32) (.var v) (.lit 191)) (.lit 2863311531)) (.lit 7)) (.binary (.setp .lt 32 false) (.binary (.add 32) (.var v) (.lit 191)) (.lit 192))
def perT (v : Nat) : Term := .binary (.and 32) (.binary (.max 32 false) (.binary (.add 32) (.var v) (.lit 15)) (.lit 16)) (.lit 4294967280)
theorem line500 : line 500 = (none, .alu (.div 32 false) 365 [.reg 364, .reg 362]) ∧ rd (bankAt 500) (.reg 364) = some (.binary (.add 32) (.binary (.add 32) (.var 105376) (mostT 105376)) (.lit 4294967295)) ∧ rd (bankAt 500) (.reg 362) = some (mostT 105376) := by decide +kernel
theorem line521 : line 521 = (none, .alu (.div 32 false) 386 [.reg 385, .reg 383]) ∧ rd (bankAt 521) (.reg 385) = some (.binary (.add 32) (.binary (.add 32) (.var 105632) (mostT 105632)) (.lit 4294967295)) ∧ rd (bankAt 521) (.reg 383) = some (mostT 105632) := by decide +kernel
theorem sum_heads : predT 493 = [487, 492] ∧ predT 514 = [508, 513] ∧ headOf 492 ≤ 487 ∧ headOf 513 ≤ 508 := by decide +kernel
theorem sum_edges : (105376, some (Term.unary (.cvt 32 64 false) (.var 4028))) ∈ edge 492 493 ∧ (105632, some (Term.lit 0)) ∈ edge 508 514 ∧ (105632, some (Term.unary (.cvt 32 64 false) (.var 4196))) ∈ edge 513 514 := by decide +kernel
theorem sum_tests : (line 487 = (some (350, true), .bra 493) ∧ look (bankAt 487) 350 = some (.binary (.setp .gt 32 false) (.unary .mov (.var 2)) (.lit 47))) ∧ (line 508 = (some (371, true), .bra 514) ∧ look (bankAt 508) 371 = some (.binary (.setp .gt 32 false) (.binary (.add 32) (.unary .mov (.var 2)) (.lit 32)) (.lit 47))) := by decide +kernel
/-- The lines behind both sums. -/
def pullD : List (Nat × Nat) := [(527, 1088), (6487, 6492)]
theorem sum_doms : domOk 493 ((494, 527) :: pullD) = true ∧ domOk 514 ((515, 527) :: pullD) = true ∧ domOk 500 ((501, 527) :: pullD) = true ∧ domOk 521 ((522, 527) :: pullD) = true := by decide +kernel
theorem sum_low {x n : Nat} (h : n ≤ 98304) (hx : x = 2 ^ 35 + n) : x % 2 ^ 64 % 2 ^ 32 = n := by omega

theorem most_num {n : Nat} (h : n < 4294967105) : (if (if (n + 191) % 2 ^ 32 % 2 ^ 32 < 192 % 2 ^ 32 then 1 else 0) = 0 then (n + 191) % 2 ^ 32 % 2 ^ 32 * (2863311531 % 2 ^ 32) / 2 ^ 32 % 2 ^ 32 / 2 ^ 7 else 1) = max 1 (Arith.blk n) := by
  rw [← Arith.most_value h, ← Arith.blk_value h]
  generalize hx : (n + 191) % 2 ^ 32 = x
  have hx : x < 2 ^ 32 := by omega
  rw [Nat.mod_eq_of_lt hx, show 192 % 2 ^ 32 = 192 from rfl, show 2863311531 % 2 ^ 32 = 2863311531 from rfl]
  have : x * 2863311531 / 2 ^ 32 < 2 ^ 32 := by omega
  rw [Nat.mod_eq_of_lt this]
  by_cases h3 : x < 192
  · rw [ite_eq_left h3, ite_eq_left h3, ite_eq_right Nat.one_ne_zero]
  · rw [ite_eq_right h3, ite_eq_right h3, ite_eq_left rfl]
theorem mostT_eval {ρ : Valuation} {v n : Nat} (h : ρ v = n) (hn : n ≤ 98304) : (mostT v).eval ρ = max 1 (Arith.blk n) := by
  simp only [mostT, Term.eval, h, op_add, op_lt, op_sel, op_shr _ _ _ (show 7 ≤ 32 by decide) (show 7 < 2 ^ 32 by decide)]
  rw [op_hi]
  exact most_num (by omega)
theorem perT_eval {ρ : Valuation} {v n : Nat} (h : ρ v = (n + max 1 (Arith.blk n) - 1) / max 1 (Arith.blk n)) (hn : n ≤ 98304) : (perT v).eval ρ = Arith.per n := by
  have h1 : (n + max 1 (Arith.blk n) - 1) / max 1 (Arith.blk n) ≤ n + max 1 (Arith.blk n) := (Nat.div_le_self ..).trans (Nat.sub_le ..)
  have h2 : Arith.blk n ≤ 98304 := by unfold Arith.blk; omega
  simp only [perT, Term.eval, h, op_add, op_max, op_and]
  unfold Arith.per
  generalize (n + max 1 (Arith.blk n) - 1) / max 1 (Arith.blk n) = x at *
  rw [show max ((x + 15) % 2 ^ 32 % 2 ^ 32) (16 % 2 ^ 32) = max (x + 15) 16 by omega, Arith.mask16 (by omega)]
  exact Nat.mod_eq_of_lt (by omega)

namespace World
/-- A head's own number is kept while the thread stays behind the head. -/
theorem held_own (W : World k C) {t : Thread k} {j i v : Nat} (H : Nat) {D : List (Nat × Nat)} (hv : headOfVar v = some H) (hv' : 100000 ≤ v) (hj : j ≤ i) (hi : i ≤ (W.runs t).length) (hs : ∀ m, j < m → m ≤ i → within D (W.pc t m) = true) (hD : within D H = false) : W.ρ t i v = W.ρ t j v :=
  (W.way t).same hv hv' hj hi fun q h1 h2 h3 => by have := hs q h1 h2; rw [show W.pc t q = H from h3, hD] at this; cases this

/-- Not line 0's: a record before it. -/
theorem before_head {t : Thread k} {j q : Nat} (hK : W.pc t j = q) (hq : 0 < q ∧ q < 6503) : ∃ m, j = m + 1 := by
  cases j with
  | zero => have h1 := (W.way t).pc0; have h2 := (W.way t).code.cases; change W.pc t 0 = _ at h1; omega
  | succ m => exact ⟨m, rfl⟩

theorem knows_low (S : Sums W) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hl : W.pc t i < tlen) (hr : within ((494, 527) :: pullD) (W.pc t i) = true) : W.ρ t i 105376 = N (ln t) := by
  have T := W.way t
  obtain ⟨j, hj, hK, hs⟩ := T.since_dom sum_doms.1 hi.le hr hl
  rw [held_own W 493 rfl (by decide) hj.le hi.le hs (by decide)]
  have hK : W.pc t j = 493 := hK
  obtain ⟨m, rfl⟩ := before_head hK (by decide)
  have hm : m < (W.runs t).length := by omega
  have hpr := came_from W hm hK (by decide) (by decide) (by decide +kernel)
  rw [sum_heads.1] at hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
  have hln : W.ρ t m 2 = ln t := ln_num hm.le
  have h32 := ln_lt t
  rcases hpr with h | h
  · have hb := (took_br hm h sum_tests.1.1 sum_tests.1.2).1 (by rw [hK]; decide)
    simp only [Term.eval, hln, op_gt, op_mov] at hb
    rw [ite_eq_right (by omega)] at hb; exact absurd rfl hb
  · have e1 := edge_far W hm h hK rfl sum_edges.1 (by decide)
    obtain ⟨m1, m2, m3, -⟩ := T.at_ (q := 491) hm.le h (by decide) (sum_heads.2.2.1.trans (by decide)) (by decide)
    have h9 := S.lane t (m - (492 - 491)) m3 (hp.mono (by omega)) m2
    rw [show m - (492 - 491) + 1 = m by omega] at h9
    simp only [Term.eval, op_cvt] at e1
    rw [e1]; exact sum_low (W.rows_le (show ln t < 48 by omega)) h9

theorem knows_high (S : Sums W) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hl : W.pc t i < tlen) (hr : within ((515, 527) :: pullD) (W.pc t i) = true) : W.ρ t i 105632 = upper k C (ln t) := by
  have T := W.way t
  obtain ⟨j, hj, hK, hs⟩ := T.since_dom sum_doms.2.1 hi.le hr hl
  rw [held_own W 514 rfl (by decide) hj.le hi.le hs (by decide)]
  have hK : W.pc t j = 514 := hK
  obtain ⟨m, rfl⟩ := before_head hK (by decide)
  have hm : m < (W.runs t).length := by omega
  have hpr := came_from W hm hK (by decide) (by decide) (by decide +kernel)
  rw [sum_heads.2.1] at hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
  have hln : W.ρ t m 2 = ln t := ln_num hm.le
  have h32 := ln_lt t
  rcases hpr with h | h
  · have e1 : W.ρ t (m + 1) 105632 = 0 := edge_far W hm h hK rfl sum_edges.2.1 rfl
    have hb := (took_br hm h sum_tests.2.1 sum_tests.2.2).1 (by rw [hK]; decide)
    simp only [Term.eval, hln, op_gt, op_mov, op_add] at hb
    rw [e1, upper, ite_eq_right]
    intro h16
    rw [ite_eq_right (by omega)] at hb; exact hb rfl
  · have e1 := edge_far W hm h hK rfl sum_edges.2.2 (by decide)
    have hb := T.passed1 (i := m) (p := 513) (q := 508) (r := 371) (u := 514) hm.le h (by decide) sum_heads.2.2.2 (by decide) sum_tests.2.1 sum_tests.2.2 (by decide)
    simp only [Term.eval, hln, op_gt, op_mov, op_add] at hb
    have h16 : ln t < 16 := by
      by_contra h16; rw [ite_eq_left (by omega)] at hb; cases hb
    obtain ⟨m1, m2, m3, -⟩ := T.at_ (q := 512) hm.le h (by decide) (sum_heads.2.2.2.trans (by decide)) (by decide)
    have h9 := S.lane2 t (m - (513 - 512)) m3 (hp.mono (by omega)) m2
    rw [show m - (513 - 512) + 1 = m by omega] at h9
    simp only [Term.eval, op_cvt] at e1
    rw [e1, upper, ite_eq_left h16, Nat.add_comm]; exact sum_low (W.rows_le (show 32 + ln t < 48 by omega)) h9

/-- What a quotient's line gave stays behind it. -/
theorem quo_kept {t : Thread k} {i K x a b v n : Nat} {D : List (Nat × Nat)} (hi : i < (W.runs t).length) (hp : W.Past t i) (hl : W.pc t i < tlen) (hr : within D (W.pc t i) = true) (hd : domOk K D = true) (hD : within D K = false) (hK : K < len)
    (h1 : line K = (none, .alu (.div 32 false) x [.reg a, .reg b])) (h2 : rd (bankAt K) (.reg a) = some (.binary (.add 32) (.binary (.add 32) (.var v) (mostT v)) (.lit 4294967295))) (h3 : rd (bankAt K) (.reg b) = some (mostT v))
    (hn : ∀ j < (W.runs t).length, W.Past t j → W.pc t j = K → W.ρ t j v = n) (h98 : n ≤ 98304) : W.ρ t i (ans K 0) = (n + max 1 (Arith.blk n) - 1) / max 1 (Arith.blk n) := by
  have T := W.way t
  obtain ⟨m, hm, hpc, hs⟩ := T.since_dom hd hi.le hr hl
  have hpc : W.pc t m = K := hpc
  have hml : m < (W.runs t).length := by omega
  rw [T.hold_ans (K := K) (i := m + 1) (by decide) hK hm hi.le fun q h3 h4 h5 => by
    have := hs q (by omega) h4.le; rw [h5, hD] at this; cases this]
  have hpm := hp.mono hm.le
  have hn := hn m hml hpm hpc
  obtain ⟨n', vs, g1, g2, g3⟩ := alu_gives hml hpm (by rw [hpc]; exact h1)
  have Nx := W.nx (List.getElem?_eq_getElem hml)
  have v1 := rd_ok Nx.win Nx.lt32 Nx.on.2 (a := .reg a) (by rw [show (W.st t m).pc = K from hpc]; exact h2)
  have v2 := rd_ok Nx.win Nx.lt32 Nx.on.2 (a := .reg b) (by rw [show (W.st t m).pc = K from hpc]; exact h3)
  simp only [List.mapM_cons, List.mapM_nil, v1, v2, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at g2
  have hb : Arith.blk n ≤ 513 := by unfold Arith.blk; omega
  subst g2
  have e2 := mostT_eval hn h98
  simp only [Term.eval, e2, hn, op_add] at g3
  have g6 := div_is g3 (by omega)
  have g7 := T.gave (i := m) hml (k := 0) (r := x) (by rw [show (W.st t m).pc = K from hpc, h1]; rfl) (by decide)
  rw [show (W.st t m).pc = K from hpc, g1] at g7
  rw [g7, Option.getD_some, g6, Nat.mod_mod, ← Arith.ceil_value (by omega)]
  exact congrArg _ (Nat.mod_eq_of_lt (by omega))

/-- **The rows of a full block** of the two experts that a lane has. -/
theorem knows_per (S : Sums W) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hl : W.pc t i < tlen) (hr : within pullD (W.pc t i) = true) : (perT 4100).eval (W.ρ t i) = Arith.per (N (ln t)) ∧ (perT 4268).eval (W.ρ t i) = Arith.per (upper k C (ln t)) := by
  have h32 := ln_lt t
  have wid : ∀ x, within (x :: pullD) (W.pc t i) = true := fun x => by
    rw [show x :: pullD = [x] ++ pullD from rfl, within, List.any_append, Bool.or_eq_true]; exact .inr hr
  have h1 := W.rows_le (show ln t < 48 by omega)
  have h2 := W.upper_le (ln t)
  constructor
  · refine perT_eval (quo_kept (K := 500) hi hp hl (wid (501, 527)) sum_doms.2.2.1 (by decide) (by decide) line500.1 line500.2.1 line500.2.2 (fun j a b e => knows_low S a b ?_ ?_) h1) h1 <;> rw [e] <;> decide
  · refine perT_eval (quo_kept (K := 521) hi hp hl (wid (522, 527)) sum_doms.2.2.2 (by decide) (by decide) line521.1 line521.2.1 line521.2.2 (fun j a b e => knows_high S a b ?_ ?_) h2) h2 <;> rw [e] <;> decide
end World

/-! ## What a warp hears of the next expert -/

theorem line563a : line 563 = (none, .shfl .idx 420 421 (.reg 418) (.reg 419) (.imm 31) (.imm 4294967295)) := by decide +kernel
theorem line563b : rd (bankAt 563) (.reg 418) = some (.ternary .selp (.var 105632) (.ternary .selp (.var 105376) (.lit 0) (.binary (.setp .eq 32 false) (.binary (.add 32) (.var 106145) (.lit 1)) (.unary .mov (.var 2)))) (.binary (.setp .eq 32 false) (.var 106145) (.binary (.add 32) (.unary .mov (.var 2)) (.lit 31)))) := by decide +kernel
theorem line563c : rd (bankAt 563) (.reg 419) = some (.binary (.and 32) (.binary (.add 32) (.var 106145) (.lit 1)) (.lit 31)) := by decide +kernel
theorem line563d : sharedVar 106145 = true := by decide +kernel
theorem line580a : line 580 = (none, .shfl .idx 403 431 (.reg 429) (.reg 430) (.imm 31) (.imm 4294967295)) := by decide +kernel
theorem line580b : rd (bankAt 580) (.reg 429) = some (.ternary .selp (perT 4268) (.ternary .selp (perT 4100) (.lit 0) (.binary (.setp .eq 32 false) (.var 106400) (.unary .mov (.var 2)))) (.binary (.setp .eq 32 false) (.var 106400) (.binary (.add 32) (.unary .mov (.var 2)) (.lit 32)))) := by decide +kernel
theorem line580c : rd (bankAt 580) (.reg 430) = some (.binary (.and 32) (.var 106400) (.lit 31)) := by decide +kernel
theorem line580d : sharedVar 106400 = true := by decide +kernel
theorem and31 (x : Nat) : (x &&& 31) % 2 ^ 32 = x % 32 := by rw [show (31 : Nat) = 2 ^ 5 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]; omega

/-- Of two experts that a lane has, it says the one that is asked for. -/
theorem pick_of {f : Nat → Nat} {l e a b x y : Nat} (he : e < 48) (hl : l = e % 32) (ha : a = f l) (hb : b = f (l + 32)) (hx : (x ≠ 0) = (e = l + 32)) (hy : (y ≠ 0) = (e = l)) : (if x = 0 then (if y = 0 then 0 else a) else b) = f e := by
  by_cases h : e = l + 32
  · rw [ite_eq_right (hx.mpr h), hb, h]
  · rw [ite_eq_left (not_not.1 fun hc => h (hx.mp hc)), ite_eq_right (hy.mpr (by omega)), ha]; congr 1; omega

namespace World
/-- The next expert's rows. -/
theorem told563 (S : Sums W) {t : Thread k} {i p : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = p) (hh : headOf p ≤ 563) (h1 : 563 < p) (h2 : p < 570) {e : Nat} (he : e < 48) (hq : (W.ρ t i 106145 + 1) % 2 ^ 32 = e) : W.ρ t i 4604 = N e := by
  obtain ⟨m1, m2, m3, m4⟩ := ans_seen W hi hpc hh h1
  have a1 := line563a; have a2 := line563b; have a3 := line563c; have a4 := line563d
  have hold : W.ρ t i 106145 = W.ρ t (i - (p - 563)) 106145 := (W.way t).still' (q := 563) hi.le hpc (by unfold len; omega) hh h1.le (t := .var 106145) (by simp only [Term.avoids, Bool.or_eq_true, blt_dec, ble_dec, decide_eq_true_eq]; unfold ans; omega)
  rw [hold] at hq
  generalize i - (p - 563) = i0 at m1 m2 m3 m4 hold hq
  have hpi := hp.mono m2.le
  have hx : AluOp.apply (.and 32) [AluOp.apply (.add 32) [W.ρ t i0 106145, 1], 31] = e % 32 := by rw [op_and, op_add, hq, and31]
  obtain ⟨n, ⟨u, i', c1, c2, c3, c4, c5, c6, c7, c8⟩, g5⟩ := shfl_idx m1 hpi (hp i0 m2) (by rw [m3]; exact a1) (by decide) (by rw [m3]; exact a2) (by rw [m3]; exact a3) (by simp only [Term.eval, hx]; omega)
  simp only [Term.eval, hx] at c3
  have d1 : W.ρ t i0 106145 = W.ρ u i' 106145 := same_at c1 c2 m1 c4 hpi c5 c7 (by rw [m3, a1]; rfl) c6 a4
  have hu : W.pc u i' = 563 := c7.trans m3
  have hn := knows_low S c4 c5 (by rw [hu]; decide) (by rw [hu]; decide)
  have hn' := knows_high S c4 c5 (by rw [hu]; decide) (by rw [hu]; decide)
  have hln : W.ρ u i' 2 = ln u := ln_num c4.le
  have : W.ρ t i 4604 = n % 2 ^ 32 := by
    rw [show (4604 : Nat) = ans 563 0 from rfl, m4 0 (by decide), a1]
    change ((W.st t (i0 + 1)).regs 420).getD 0 = _
    rw [g5, Option.getD_some]
  have h32 := ln_lt u
  rw [d1] at hq
  rw [this, c8]
  simp only [Term.eval, hn, hn', hln, op_sel, op_mov, op_add, hq, op_eq]
  have key := pick_of (f := fun e => if e < 48 then N e else 0) (l := ln u) (e := e) (a := N (ln u)) (b := upper k C (ln u)) (x := if W.ρ u i' 106145 % 2 ^ 32 = (ln u + 31) % 2 ^ 32 % 2 ^ 32 then 1 else 0) (y := if e % 2 ^ 32 = ln u % 2 ^ 32 then 1 else 0)
    he c3 (by simp only [ite_eq_left (show ln u < 48 by omega)]) (by simp only [upper]; split <;> split <;> first | rfl | omega) (by split <;> simp <;> omega) (by split <;> simp <;> omega)
  rw [key]; simp only [he, ite_true]
  exact Nat.mod_eq_of_lt (by have := W.rows_le he; omega)

/-- The rows of a full block of the expert that a warp has come to. -/
theorem told580 (S : Sums W) {t : Thread k} {i p : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = p) (hh : headOf p ≤ 580) (h1 : 580 < p) (h2 : p < 591) (he : W.ρ t i 106400 < 48) : W.ρ t i (ans 580 0) = Arith.per (N (W.ρ t i 106400)) := by
  obtain ⟨m1, m2, m3, m4⟩ := ans_seen W hi hpc hh h1
  have a1 := line580a; have a2 := line580b; have a3 := line580c; have a4 := line580d
  have hold : W.ρ t i 106400 = W.ρ t (i - (p - 580)) 106400 := (W.way t).still' (q := 580) hi.le hpc (by unfold len; omega) hh h1.le (t := .var 106400) (by simp only [Term.avoids, Bool.or_eq_true, blt_dec, ble_dec, decide_eq_true_eq]; unfold ans; omega)
  rw [hold] at he ⊢
  generalize i - (p - 580) = i0 at m1 m2 m3 m4 hold he
  obtain ⟨e, hq⟩ : ∃ e, W.ρ t i0 106400 = e := ⟨_, rfl⟩
  rw [hq] at he ⊢
  have hpi := hp.mono m2.le
  have hx : AluOp.apply (.and 32) [W.ρ t i0 106400, 31] = e % 32 := by rw [op_and, hq, and31]
  obtain ⟨n, ⟨u, i', c1, c2, c3, c4, c5, c6, c7, c8⟩, g5⟩ := shfl_idx m1 hpi (hp i0 m2) (by rw [m3]; exact a1) (by decide) (by rw [m3]; exact a2) (by rw [m3]; exact a3) (by simp only [Term.eval, hx]; omega)
  simp only [Term.eval, hx] at c3
  have d1 : W.ρ t i0 106400 = W.ρ u i' 106400 := same_at c1 c2 m1 c4 hpi c5 c7 (by rw [m3, a1]; rfl) c6 a4
  have hu : W.pc u i' = 580 := c7.trans m3
  obtain ⟨hn, hn'⟩ := knows_per S c4 c5 (by rw [hu]; decide) (by rw [hu]; decide)
  have hln : W.ρ u i' 2 = ln u := ln_num c4.le
  have : W.ρ t i (ans 580 0) = n % 2 ^ 32 := by
    rw [m4 0 (by decide), a1]
    change ((W.st t (i0 + 1)).regs 403).getD 0 = _
    rw [g5, Option.getD_some]
  have h32 := ln_lt u
  rw [d1] at hq
  rw [this, c8]
  rw [show ∀ ρ a b x y, Term.eval ρ (.ternary .selp a (.ternary .selp b (.lit 0) x) y) = if y.eval ρ = 0 then (if x.eval ρ = 0 then 0 else b.eval ρ) else a.eval ρ from fun _ _ _ _ _ => rfl, hn, hn']
  simp only [Term.eval, hln, op_mov, op_add, hq, op_eq]
  have key := pick_of (f := fun e => if e < 48 then Arith.per (N e) else Arith.per 0) (l := ln u) (e := e) (a := Arith.per (N (ln u))) (b := Arith.per (upper k C (ln u))) (x := if e % 2 ^ 32 = (ln u + 32) % 2 ^ 32 % 2 ^ 32 then 1 else 0) (y := if e % 2 ^ 32 = ln u % 2 ^ 32 then 1 else 0)
    he c3 (by simp only [ite_eq_left (show ln u < 48 by omega)]) (by simp only [upper]; split <;> split <;> first | rfl | omega) (by split <;> simp <;> omega) (by split <;> simp <;> omega)
  rw [key]; simp only [he, ite_true]
  exact Nat.mod_eq_of_lt (by have := (Arith.per_is (N e)).2.1; omega)
end World
end Lachesis.MegaMoeEightGpus
