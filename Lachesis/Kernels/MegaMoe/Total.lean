import Kernels.MegaMoe.Pick

/-! # From the experts' totals to every task's numbers -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

theorem region1201 : domOk 1201 [(1202, 1367), (2580, 2727)] = true ∧ domOk 1208 [(1209, 1367), (2580, 2727)] = true ∧ ((List.range len).all fun p => !ownBy p 119200 || Nat.beq p 1201) = true := by decide +kernel
theorem edges1201 : predT 1201 = [1195, 1200] ∧ (119200, some (Term.lit 0)) ∈ edge 1195 1201 ∧ (119200, some (Term.unary (.cvt 32 64 false) (.var 9692))) ∈ edge 1200 1201 ∧ line 1195 = (some (884, true), .bra 1201) ∧ look (bankAt 1195) 884 = some (.binary (.setp .gt 32 false) (.unary .mov (.var 2)) (.lit 15)) ∧ headOf 1200 ≤ 1195 ∧ headOf 1195 ≤ 1195 := by decide +kernel
def mostT : Term := .ternary .selp (.lit 1) blkT (.binary (.setp .lt 32 false) (.binary (.add 32) (.var 119200) (.lit 239)) (.lit 240))
theorem line1208 : line 1208 = (none, .alu (.div 32 false) 898 [.reg 897, .reg 895]) ∧ rd (bankAt 1208) (.reg 897) = some (.binary (.add 32) (.binary (.add 32) (.var 119200) mostT) (.lit 4294967295)) ∧ rd (bankAt 1208) (.reg 895) = some mostT := by decide +kernel
theorem line1213 : line 1213 = (none, .redux (.add 32) 0 903 (.reg 893) (.reg 902)) ∧ rd (bankAt 1213) (.reg 893) = some blkT := by decide +kernel
theorem most_eval (ρ : Valuation) {n : Nat} (h : ρ 119200 = n) (hn : n ≤ 17280) : mostT.eval ρ = most n := by
  unfold mostT most
  simp only [Term.eval, h, op_add, op_lt, op_sel, Nat.mod_mod]
  rw [blk_eval, h]
  rw [show 240 % 2 ^ 32 = 240 by rfl]
  by_cases h1 : (n + 239) % 2 ^ 32 < 240
  · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_right (by decide)]
  · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_left rfl]
theorem cvt_low (x : Nat) : x % 2 ^ 64 % 2 ^ 32 = x % 2 ^ 32 := by omega
theorem div_low {n m : Nat} (hn : n ≤ 17280) (h1 : 1 ≤ m) (h2 : m ≤ 73) : ((n + m) % 2 ^ 32 + 4294967295) % 2 ^ 32 % 2 ^ 32 / (m % 2 ^ 32) = (n + m - 1) / m := by
  rw [show ((n + m) % 2 ^ 32 + 4294967295) % 2 ^ 32 % 2 ^ 32 = n + m - 1 by omega, show m % 2 ^ 32 = m by omega]
theorem div_is {x y n : Nat} (h : AluOp.gives (.div 32 false) [x, y] n = true) (hy : y % 2 ^ 32 ≠ 0) : n = x % 2 ^ 32 / (y % 2 ^ 32) := by
  have e1 : AluOp.gives (.div 32 false) [x, y] n = (match (if y % 2 ^ 32 = 0 then some (fun n => decide (n < 2 ^ 32)) else none : Option (Nat → Bool)) with | some ok => ok n | none => n == x % 2 ^ 32 / (y % 2 ^ 32)) := rfl
  rw [e1, ite_eq_right hy] at h
  exact beq_iff_eq.1 h

/-- Lane 0 waits for the total of the expert that it stands at. -/
def Whole (W : World k d C) (N : Nat → Nat) : Prop := ∀ (t : Thread k) (i : Nat), i < (W.runs t).length → W.Past t (i + 1) → W.pc t i = 627 → W.ρ t i 105632 ≤ 15 → W.ρ t (i + 1) (ans 627 0) % 2 ^ 32 = N (W.ρ t i 105632)

/-- **What lanes are told of the experts' rows** before their block's first barrier or its scheduler's first task: `N e` rows of expert `e`, 17,280 at most of all. -/
structure Lanes (W : World k d C) (N : Nat → Nat) : Prop where
  /-- The scheduler's lane `e` waits for expert `e`'s. -/
  sched : ∀ (t : Thread k) (i : Nat), i < (W.runs t).length → W.Past t (i + 1) → W.pc t i = 1199 → W.ρ t (i + 1) (ans 1199 0) % 2 ^ 32 = N (ln t)
  /-- So does a lane of the first part. -/
  lane : ∀ (t : Thread k) (i : Nat), i < (W.runs t).length → W.Past t (i + 1) → W.pc t i = 346 → W.ρ t (i + 1) (ans 346 0) % 2 ^ 32 = N (ln t)
  small : N 0 + N 1 + N 2 + N 3 + N 4 + N 5 + N 6 + N 7 + N 8 + N 9 + N 10 + N 11 + N 12 + N 13 + N 14 + N 15 ≤ 17280
/-- And wherever else a total is read. -/
structure Totals (W : World k d C) (N : Nat → Nat) : Prop extends Lanes W N where
  whole : Whole W N

/-- The rows of expert `e` among the first `n`. -/
def rowsOf (C : Call) (n e : Nat) : Nat := (List.range n).countP fun i => C.expert i == e

/-- No row is of two experts. -/
theorem rowsOf_sum (C : Call) (n : Nat) : rowsOf C n 0 + rowsOf C n 1 + rowsOf C n 2 + rowsOf C n 3 + rowsOf C n 4 + rowsOf C n 5 + rowsOf C n 6 + rowsOf C n 7 + rowsOf C n 8 + rowsOf C n 9 + rowsOf C n 10 + rowsOf C n 11 + rowsOf C n 12 + rowsOf C n 13 + rowsOf C n 14 + rowsOf C n 15 ≤ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    obtain ⟨g, hg, h1⟩ : ∃ g : Nat → Nat, (∀ e, rowsOf C (n + 1) e = rowsOf C n e + g e) ∧ g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 + g 9 + g 10 + g 11 + g 12 + g 13 + g 14 + g 15 ≤ 1 := by
      refine ⟨fun e => if C.expert n = e then 1 else 0, fun e => ?_, ?_⟩
      · simp only [rowsOf, List.range_succ, List.countP_append, List.countP_singleton, beq_iff_eq]
      · generalize C.expert n = c
        by_cases hc : c < 16
        · interval_cases c <;> decide
        · simp only [show ∀ e < 16, c ≠ e by omega, ite_false, Nat.reduceLT, le_refl, Nat.add_zero, zero_le]
    rw [hg 0, hg 1, hg 2, hg 3, hg 4, hg 5, hg 6, hg 7, hg 8, hg 9, hg 10, hg 11, hg 12, hg 13, hg 14, hg 15]
    omega

theorem rows_small (h : Setup k d C) : rowsOf C (rows k) 0 + rowsOf C (rows k) 1 + rowsOf C (rows k) 2 + rowsOf C (rows k) 3 + rowsOf C (rows k) 4 + rowsOf C (rows k) 5 + rowsOf C (rows k) 6 + rowsOf C (rows k) 7 + rowsOf C (rows k) 8 + rowsOf C (rows k) 9 + rowsOf C (rows k) 10 + rowsOf C (rows k) 11 + rowsOf C (rows k) 12 + rowsOf C (rows k) 13 + rowsOf C (rows k) 14 + rowsOf C (rows k) 15 ≤ 17280 :=
  (rowsOf_sum C _).trans (by have := h.host.rows_; omega)
theorem Lanes.each {N : Nat → Nat} (T : Lanes W N) : ∀ e < 16, N e ≤ 17280 := by
  have := T.small
  intro e he; interval_cases e <;> omega

namespace World
variable {N : Nat → Nat}

/-- A lane of the scheduler knows its expert's rows. -/
theorem knows_n (TN : Lanes W N) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hr : within [(1202, 1367), (2580, 2727)] (W.pc t i) = true) : W.ρ t i 119200 = nOf N (ln t) := by
  have T := W.way t
  obtain ⟨j, hj, hK, hs⟩ := T.since_dom region1201.1 hi.le hr (T.pc_lt hi)
  have hv : ∀ q < len, ownBy q 119200 = true → q = 1201 := fun q hq ho => by
    have := List.all_eq_true.1 region1201.2.2 q (List.mem_range.2 hq)
    rw [ho] at this; simpa using this
  rw [T.hold hv (by decide) hj.le hi.le fun m h1 h2 h3 => by
    have := hs m h1 h2; rw [h3] at this; revert this; decide]
  have hK : W.pc t j = 1201 := hK
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := by
    cases j with
    | zero => exact absurd (T.pc0.symm.trans hK) (by decide)
    | succ m => exact ⟨m, rfl⟩
  have hm : m < (W.runs t).length := by omega
  have hpr := came_from W hm hK (by decide) (by decide +kernel)
  obtain ⟨p, a1, a2, a3, a4, a5, a6⟩ := edges1201
  rw [p] at hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
  have hln : W.ρ t m 2 = ln t := ln_num hm.le
  have h32 := ln_lt t
  rcases hpr with h | h
  · have e1 : W.ρ t (m + 1) 119200 = 0 := edge_far W hm h hK rfl a1 rfl
    have hb := (took_br hm h a3 a4).1 (by rw [hK]; decide)
    simp only [Term.eval, hln, op_gt, op_mov] at hb
    rw [e1, nOf, ite_eq_right]
    intro h16
    rw [ite_eq_right (by omega)] at hb; exact hb rfl
  · have e1 := edge_far W hm h hK rfl a2 (by decide)
    have hb := T.passed1 (i := m) (p := 1200) (q := 1195) (r := 884) (u := 1201) hm.le h (by decide) a5 (by decide) a3 a4 (by decide)
    simp only [Term.eval, hln, op_gt, op_mov] at hb
    have h16 : ln t < 16 := by
      by_contra h16; rw [ite_eq_left (by omega)] at hb; cases hb
    obtain ⟨m1, m2, m3, -⟩ := T.at_ (q := 1199) hm.le h (by decide) (by omega) (by decide)
    have h9 := TN.sched t (m - (1200 - 1199)) m3 (hp.mono (by omega)) m2
    rw [show m - (1200 - 1199) + 1 = m by omega] at h9
    simp only [Term.eval, op_cvt] at e1
    rw [e1, nOf, ite_eq_left h16, ← h9]
    exact cvt_low _

theorem knows2 (TN : Lanes W N) {s b : Nat} (hs : (s, b) ∈ picks) : Knows2 W N s := by
  intro u j hj hp h1 h2
  have T := W.way u
  have hr : within [(1209, 1367), (2580, 2727)] (W.pc u j) = true ∧ within [(1202, 1367), (2580, 2727)] (W.pc u j) = true := by
    simp only [picks, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hs
    simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; omega
  refine ⟨knows_n TN hj hp hr.2, ?_⟩
  obtain ⟨m, hm, hK, hs'⟩ := T.since_dom region1201.2.1 hj.le hr.1 (T.pc_lt hj)
  have hK : W.pc u m = 1208 := hK
  have hml : m < (W.runs u).length := by omega
  rw [show (9764 : Nat) = ans 1208 0 from rfl, T.hold_ans (K := 1208) (i := m + 1) (by decide) (by decide) hm hj.le fun q h3 h4 h5 => by
    have := hs' q (by omega) h4.le; rw [h5] at this; revert this; decide]
  have hpm := hp.mono hm.le
  have hn := knows_n TN hml hpm (by rw [hK]; decide)
  have hle := nOf_le TN.each (ln u)
  obtain ⟨n', vs, g1, g2, g3⟩ := alu_gives hml hpm (by rw [hK]; exact line1208.1)
  obtain ⟨y1, y2, rfl⟩ := two_vals g2
  have Nx := W.nx (List.getElem?_eq_getElem hml)
  have v1 := rd_ok Nx.win Nx.lt32 Nx.on.2 (a := .reg 897) (by rw [show (W.st u m).pc = 1208 from hK]; exact line1208.2.1)
  have v2 := rd_ok Nx.win Nx.lt32 Nx.on.2 (a := .reg 895) (by rw [show (W.st u m).pc = 1208 from hK]; exact line1208.2.2)
  simp only [List.mapM_cons, List.mapM_nil, v1, v2, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq, List.cons.injEq, and_true] at g2
  obtain ⟨g4, g5⟩ := g2
  have hmo := most_eval (W.ρ u m) hn hle
  have hm73 : 1 ≤ most (nOf N (ln u)) ∧ most (nOf N (ln u)) ≤ 73 := by
    generalize nOf N (ln u) = n at hle
    unfold most; rw [blk_low hle]; split <;> omega
  rw [hmo] at g5
  simp only [Term.eval] at g4
  rw [hmo, hn, op_add, op_add] at g4
  subst g4; subst g5
  have g6 := div_is g3 (by omega)
  rw [ans_is W hml (by decide) (by rw [hK]; decide), hK, line1208.1]
  change ((W.st u (m + 1)).regs 898).getD 0 = _
  rw [g1, Option.getD_some, g6]
  exact div_low hle hm73.1 hm73.2

theorem _root_.Lachesis.MegaMoe.sum_list (f : Nat → Nat) (S : Nat → Nat) (h0 : S 0 = 0) (h : ∀ m, S (m + 1) = S m + f m) : ∀ m, ((List.range m).map f).sum = S m
  | 0 => by simp [h0]
  | m + 1 => by rw [List.range_succ, List.map_append, List.sum_append, sum_list f S h0 h m, h]; simp

/-- **The sum that the scheduler takes for the number of blocks is right**, or not yet there. -/
theorem sum_right (TN : Lanes W N) {t : Thread k} : ∀ i ≤ (W.runs t).length, W.Past t i → W.ρ t i 9804 ≤ sumTo N 32 := by
  intro i
  induction i with
  | zero => intro _ _; rw [zero_at W t (by decide)]; exact Nat.zero_le _
  | succ j ih =>
    intro hj hp
    have hj : j < (W.runs t).length := hj
    have hpj := hp.mono (Nat.le_succ j)
    by_cases hc : W.ρ t (j + 1) 9804 = W.ρ t j 9804
    · rw [hc]; exact ih hj.le hpj
    · obtain ⟨c1, c2, c3⟩ := ans_change W hj (by decide) hc
      have hpc : W.pc t j = 1213 := by unfold ans at c1 c2; omega
      obtain ⟨ins, g1, g2⟩ := sum_all hj hpj (hp j (Nat.lt_succ_self j)) (by rw [hpc]; exact line1213.1) (by rw [hpc]; exact line1213.2)
      rw [hpc] at c3
      rw [c3, line1213.1]
      change ((W.st t (j + 1)).regs 903).getD 0 ≤ _
      rw [g1, Option.getD_some]
      have hB := sum_blk TN.small
      have g3 : ∀ q : Fin 32, (ins q).map (·.arg) = some (blk (nOf N q.val)) := fun q => by
        obtain ⟨n, ⟨u, i', -, -, d3, d4, d5, -, d7, d8⟩, d9⟩ := g2 q
        have hq := sumTo_mono N (show q.val + 1 ≤ 32 from q.isLt)
        have : sumTo N (q.val + 1) = sumTo N q.val + blk (nOf N q.val) := rfl
        rw [d9, d8, blk_eval, knows_n TN d4 d5 (by rw [d7, hpc]; decide), d3, Nat.mod_eq_of_lt (by omega)]
      unfold reduxOf
      refine (fold_add _ _).trans ?_
      rw [Nat.zero_add, show (fun k => (ins k).map (·.arg)) = fun q : Fin 32 => some (blk (nOf N q.val)) from funext g3, show (fun q : Fin 32 => some (blk (nOf N q.val))) = some ∘ fun q : Fin 32 => blk (nOf N q.val) from rfl, List.filterMap_eq_map,
        show (fun q : Fin 32 => blk (nOf N q.val)) = (fun q => blk (nOf N q)) ∘ Fin.val from rfl, ← List.map_map, show (List.finRange 32).map Fin.val = List.range 32 by decide, sum_list _ (sumTo N) rfl fun _ => rfl]
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.sum_right
