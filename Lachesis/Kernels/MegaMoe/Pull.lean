import Kernels.MegaMoe.TaskV

/-! # The first part's lanes: the expert, its rows, the place that a lane fetches for

A lane has a place `p`. It goes through the experts from the one it stands at, keeping where an expert's places start (`S`) and end, until `p` is before the end; so `p` is one of the expert's `N e`. -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat}

/-- The rows of the first `m` experts. -/
def cum (N : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => cum N m + nOf N m
theorem cum_le (N : Nat → Nat) (h : N 0 + N 1 + N 2 + N 3 + N 4 + N 5 + N 6 + N 7 + N 8 + N 9 + N 10 + N 11 + N 12 + N 13 + N 14 + N 15 ≤ 17280) : ∀ m ≤ 16, cum N m ≤ 17280 := by
  intro m hm
  interval_cases m <;> simp only [cum, nOf, show (0 : Nat) < 16 by decide, show (1 : Nat) < 16 by decide, show (2 : Nat) < 16 by decide, show (3 : Nat) < 16 by decide, show (4 : Nat) < 16 by decide, show (5 : Nat) < 16 by decide, show (6 : Nat) < 16 by decide, show (7 : Nat) < 16 by decide, show (8 : Nat) < 16 by decide, show (9 : Nat) < 16 by decide, show (10 : Nat) < 16 by decide, show (11 : Nat) < 16 by decide, show (12 : Nat) < 16 by decide, show (13 : Nat) < 16 by decide, show (14 : Nat) < 16 by decide, show (15 : Nat) < 16 by decide, ite_true] <;> omega

/-- What lane `l` holds of expert `e`'s total. -/
def lane0 (N : Nat → Nat) (l e : Nat) : Nat := if l = 0 then N e else 0

/-- On coming to the scan. -/
def KB (N : Nat → Nat) (ok : Prop) (l : Nat) (ρ : Valuation) : Prop := ρ 105121 ≤ 20000 ∧ ρ 105132 ≤ ρ 105121 ∧ (ρ 105122 = 4294967295 ∧ ρ 105128 = 0 ∧ ρ 105130 = 4294967295 ∨
  ρ 105122 ≤ 15 ∧ ρ 105130 = ρ 105122 ∧ ρ 105128 ≤ cum N (ρ 105122 + 1) ∧ ρ 105128 ≤ ρ 105132 + N (ρ 105122) ∧ (ok → ρ 105131 = lane0 N l (ρ 105122)))
/-- At each step of it. -/
def KC (N : Nat → Nat) (ρ : Valuation) : Prop := ρ 105377 ≤ ρ 105121 ∧ (ρ 105376 = 4294967295 ∧ ρ 105377 = 0 ∨ ρ 105376 ≤ 15 ∧ ρ 105377 ≤ cum N (ρ 105376 + 1))
/-- Behind it. -/
def KD (N : Nat → Nat) (ρ : Valuation) : Prop := ρ 105632 ≤ 15 → ρ 105634 ≤ ρ 105121 ∧ ρ 105121 < ρ 105633 ∧ ρ 105633 ≤ ρ 105634 + N (ρ 105632) ∧ ρ 105633 ≤ cum N (ρ 105632 + 1)

theorem pull_heads : predT 395 = [394, 851] ∧ predT 399 = [398, 415] ∧ predT 416 = [396, 402, 415] ∧ predT 616 = [417] ∧ predT 629 = [623, 628] ∧ predT 630 = [617, 629] ∧ predT 634 = [633, 5928] ∧ predT 5924 = [643] ∧ predT 348 = [342, 347] ∧
    headOf 398 = 395 ∧ headOf 415 = 399 ∧ headOf 396 = 395 ∧ headOf 402 = 399 ∧ headOf 417 = 416 ∧ headOf 623 = 616 ∧ headOf 628 = 616 ∧ headOf 617 = 616 ∧ headOf 629 = 629 ∧ headOf 633 = 630 ∧ headOf 643 = 634 ∧ headOf 347 ≤ 342 := by decide +kernel
theorem pull1 : (105121, some (Term.unary .mov (.binary (.add 32) (.binary (.shl 32) (.unary .mov (.var 3)) (.lit 2)) (.var 284)))) ∈ edge 394 395 ∧ (105122, some (Term.lit 4294967295)) ∈ edge 394 395 ∧ (105128, some (Term.lit 0)) ∈ edge 394 395 ∧ (105130, some (Term.lit 4294967295)) ∈ edge 394 395 ∧ (105132, some (Term.lit 0)) ∈ edge 394 395 := by decide +kernel
theorem pull2 : (105121, some (Term.binary (.add 32) (.var 105121) (.lit 592))) ∈ edge 851 395 ∧ (105122, some (Term.unary .mov (.var 105632))) ∈ edge 851 395 ∧ (105128, some (Term.var 105633)) ∈ edge 851 395 ∧ (105130, some (Term.var 105632)) ∈ edge 851 395 ∧ (105132, some (Term.var 105634)) ∈ edge 851 395 ∧ (105131, some (Term.var 109729)) ∈ edge 851 395 := by decide +kernel
theorem pull3 : (105377, some (Term.unary .mov (.var 105128))) ∈ edge 398 399 ∧ (105376, some (Term.unary .mov (.var 105122))) ∈ edge 398 399 ∧ (105377, some (Term.binary (.add 32) (.var 3380) (.unary .mov (.var 105377)))) ∈ edge 415 399 ∧ (105376, some (Term.binary (.add 32) (.var 105376) (.lit 1))) ∈ edge 415 399 := by decide +kernel
theorem pull4 : (105634, some (Term.var 105132)) ∈ edge 396 416 ∧ (105633, some (Term.var 105128)) ∈ edge 396 416 ∧ (105632, some (Term.var 105130)) ∈ edge 396 416 ∧ (105632, some (Term.binary (.add 32) (.var 105376) (.lit 1))) ∈ edge 402 416 ∧
    (105634, some (Term.unary .mov (.unary .mov (.var 105377)))) ∈ edge 415 416 ∧ (105633, some (Term.unary .mov (.binary (.add 32) (.var 3380) (.unary .mov (.var 105377))))) ∈ edge 415 416 ∧ (105632, some (Term.binary (.add 32) (.var 105376) (.lit 1))) ∈ edge 415 416 := by decide +kernel
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 1000 in
theorem pull5 : (109729, some (Term.var 105131)) ∈ edge 617 630 ∧ (109729, some (Term.var 109472)) ∈ edge 629 630 ∧ (109472, some (Term.lit 0)) ∈ edge 623 629 ∧ (109472, some (Term.unary (.cvt 32 64 false) (.var 5116))) ∈ edge 628 629 ∧
    (109984, some (Term.lit 0)) ∈ edge 633 634 ∧ (109985, some (Term.unary .mov (.var 109729))) ∈ edge 633 634 ∧ (109986, some (Term.unary .mov (.binary (.sub 32) (.var 105121) (.var 105634)))) ∈ edge 633 634 ∧ (104864, some (Term.lit 0)) ∈ edge 342 348 ∧ (104864, some (Term.unary (.cvt 32 64 false) (.var 2868))) ∈ edge 347 348 := by decide +kernel
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 1000 in
theorem pull_tests : (line 342 = (some (243, true), .bra 348) ∧ look (bankAt 342) 243 = some (.binary (.setp .gt 32 false) (.unary .mov (.var 2)) (.lit 15))) ∧ (line 396 = (some (295, true), .bra 416) ∧ look (bankAt 396) 295 = some (.binary (.setp .lt 32 false) (.var 105121) (.var 105128))) ∧
    (line 402 = (some (297, true), .bra 416) ∧ look (bankAt 402) 297 = some (.binary (.setp .gt 32 false) (.binary (.add 32) (.var 105376) (.lit 1)) (.lit 15))) ∧ (line 415 = (some (306, true), .bra 399) ∧ look (bankAt 415) 306 = some (.binary (.setp .ge 32 false) (.var 105121) (.binary (.add 32) (.var 3380) (.unary .mov (.var 105377))))) ∧
    (line 417 = (some (307, true), .bra 616) ∧ look (bankAt 417) 307 = some (.binary (.setp .lt 32 false) (.var 105632) (.lit 16))) ∧ (line 617 = (some (457, true), .bra 630) ∧ look (bankAt 617) 457 = some (.binary (.setp .eq 32 false) (.var 105122) (.var 105632))) ∧
    (line 623 = (some (458, true), .bra 629) ∧ look (bankAt 623) 458 = some (.binary (.setp .ne 32 false) (.unary .mov (.var 2)) (.lit 0))) ∧ (line 643 = (some (479, true), .bra 5924) ∧ look (bankAt 643) 479 = some (.binary (.setp .ge 32 false) (.var 109986) (.binary (.mulLo 32) (.var 5220) (.var 5212)))) := by decide +kernel
theorem line410 : line 410 = (none, .shfl .idx 304 305 (.reg 303) (.reg 294) (.imm 31) (.imm 4294967295)) ∧ rd (bankAt 410) (.reg 303) = some (.ternary .selp (.var 104864) (.lit 0) (.binary (.setp .eq 32 false) (.binary (.add 32) (.var 105376) (.lit 1)) (.unary .mov (.var 2)))) ∧ rd (bankAt 410) (.reg 294) = some (.binary (.add 32) (.var 105376) (.lit 1)) ∧ sharedVar 105376 = true ∧ sharedVar 105632 = true := by decide +kernel
theorem pull_doms : domOk 348 [(349, 852), (5924, 5929)] = true ∧ domOk 630 [(631, 852), (5924, 5929)] = true ∧ domOk 634 [(635, 678), (5924, 5929)] = true ∧ domOk 5924 [(5925, 5929)] = true := by decide +kernel
theorem pull_owners : ([(104864, 348), (105121, 395), (105632, 416), (105633, 416), (105634, 416), (109729, 630), (109984, 634), (109985, 634), (109986, 634)].all fun (v, H) => (List.range len).all fun p => !ownBy p v || Nat.beq p H) = true := by decide +kernel

namespace World
/-- A head's own number is kept while the thread stays behind the head. -/
theorem held_own (W : World k d C) {t : Thread k} {j i H v : Nat} {D : List (Nat × Nat)} (hv : (v, H) ∈ [(104864, 348), (105121, 395), (105632, 416), (105633, 416), (105634, 416), (109729, 630), (109984, 634), (109985, 634), (109986, 634)]) (hj : j ≤ i) (hi : i ≤ (W.runs t).length) (hs : ∀ m, j < m → m ≤ i → within D (W.pc t m) = true) (hD : within D H = false) : W.ρ t i v = W.ρ t j v := by
  have h := List.all_eq_true.1 pull_owners _ hv
  refine (W.way t).hold (H := H) (fun q hq ho => ?_) ?_ hj hi fun q h1 h2 h3 => ?_
  · have := List.all_eq_true.1 h q (List.mem_range.2 hq); rw [ho] at this; simpa using this
  · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hv; omega
  · have := hs q h1 h2; rw [show W.pc t q = H from h3, hD] at this; cases this

/-- A lane of the first part knows its expert's rows. -/
theorem knows_d (TN : Lanes W N) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hr : within [(349, 852), (5924, 5929)] (W.pc t i) = true) : W.ρ t i 104864 = nOf N (ln t) := by
  have T := W.way t
  obtain ⟨j, hj, hK, hs⟩ := T.since_dom pull_doms.1 hi.le hr (T.pc_lt hi)
  rw [held_own W (.head _) hj.le hi.le hs (by decide)]
  have hK : W.pc t j = 348 := hK
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := by
    cases j with
    | zero => exact absurd (T.pc0.symm.trans hK) (by decide)
    | succ m => exact ⟨m, rfl⟩
  have hm : m < (W.runs t).length := by omega
  have hpr := came_from W hm hK (by decide) (by decide +kernel)
  obtain ⟨-, -, -, -, -, -, -, -, p, -, -, -, -, -, -, -, -, -, -, -, a5⟩ := pull_heads
  obtain ⟨-, -, -, -, -, -, -, a1, a2⟩ := pull5
  obtain ⟨⟨a3, a4⟩, -⟩ := pull_tests
  rw [p] at hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
  have hln : W.ρ t m 2 = ln t := ln_num hm.le
  have h32 := ln_lt t
  rcases hpr with h | h
  · have e1 : W.ρ t (m + 1) 104864 = 0 := edge_far W hm h hK rfl a1 rfl
    have hb := (took_br hm h a3 a4).1 (by rw [hK]; decide)
    simp only [Term.eval, hln, op_gt, op_mov] at hb
    rw [e1, nOf, ite_eq_right]
    intro h16
    rw [ite_eq_right (by omega)] at hb; exact hb rfl
  · have e1 := edge_far W hm h hK rfl a2 (by decide)
    have hb := T.passed1 (i := m) (p := 347) (q := 342) (r := 243) (u := 348) hm.le h (by decide) a5 (by decide) a3 a4 (by decide)
    simp only [Term.eval, hln, op_gt, op_mov] at hb
    have h16 : ln t < 16 := by
      by_contra h16; rw [ite_eq_left (by omega)] at hb; cases hb
    obtain ⟨m1, m2, m3, -⟩ := T.at_ (q := 346) hm.le h (by decide) (a5.trans (by decide)) (by decide)
    have h9 := TN.lane t (m - (347 - 346)) m3 (hp.mono (by omega)) m2
    rw [show m - (347 - 346) + 1 = m by omega] at h9
    simp only [Term.eval, op_cvt] at e1
    rw [e1, nOf, ite_eq_left h16, ← h9]
    exact cvt_low _

/-- The next expert's rows, as lane by lane they are told. -/
theorem told410 (TN : Lanes W N) {t : Thread k} {i p : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = p) (hh : headOf p ≤ 410) (h1 : 410 < p) (hq : (W.ρ t i 105376 + 1) % 2 ^ 32 ≤ 15) (hpl : p < len) : W.ρ t i 3380 = N ((W.ρ t i 105376 + 1) % 2 ^ 32) := by
  obtain ⟨m1, m2, m3, m4⟩ := ans_seen W hi hpc hh h1
  obtain ⟨a1, a2, a3, a4, -⟩ := line410
  have hold : W.ρ t i 105376 = W.ρ t (i - (p - 410)) 105376 := (W.way t).still' (q := 410) hi.le hpc hpl hh h1.le (t := .var 105376) (by simp only [Term.avoids, Bool.or_eq_true, blt_dec, ble_dec, decide_eq_true_eq]; unfold ans; unfold len at hpl; omega)
  rw [hold] at hq ⊢
  generalize i - (p - 410) = i0 at m1 m2 m3 m4 hold hq
  have hpi := hp.mono m2.le
  obtain ⟨n, ⟨u, i', c1, c2, c3, c4, c5, c6, c7, c8⟩, g5⟩ := shfl_idx m1 hpi (hp i0 m2) (by rw [m3]; exact a1) (by decide) (by rw [m3]; exact a2) (by rw [m3]; exact a3) (by simp only [Term.eval, op_add]; omega)
  simp only [Term.eval, op_add] at c3
  have d1 : W.ρ t i0 105376 = W.ρ u i' 105376 := same_at c1 c2 m1 c4 hpi c5 c7 (by rw [m3, a1]; rfl) c6 a4
  have hn := knows_d TN c4 c5 (by rw [c7, m3]; decide)
  have hln : W.ρ u i' 2 = ln u := ln_num c4.le
  have hN := TN.each _ (show (W.ρ t i0 105376 + 1) % 2 ^ 32 < 16 by omega)
  have : W.ρ t i 3380 = n % 2 ^ 32 := by
    rw [show (3380 : Nat) = ans 410 0 from rfl, m4 0 (by decide), a1]
    change ((W.st t (i0 + 1)).regs 304).getD 0 = _
    rw [g5, Option.getD_some]
  rw [this, c8]
  simp only [Term.eval, hn, hln, op_add, op_eq, op_sel, op_mov, ← d1, c3, Nat.mod_mod, ite_true]
  rw [ite_eq_right (by decide), nOf, ite_eq_left (by omega), Nat.mod_eq_of_lt (by omega)]
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.told410
