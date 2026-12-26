import Kernels.MegaMoe.Total

/-! # A task that is one has 1 to 240 rows -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

def lim3 : Term := .binary (.shl 32) (.var 9804) (.lit 3)
def quoT (a c : Nat) : Term := .binary (.shr 32 false) (.var a) (.lit c)
theorem edges1317 : predT 1317 = [1298, 1316] ∧ (120482, some (Term.binary (.setp .ge 32 false) (.var 10412) lim3)) ∈ edge 1298 1317 ∧ (120481, some (Term.ternary .selp (quoT 10412 3) (.lit 0) (.binary (.setp .lt 32 false) (.var 10412) lim3))) ∈ edge 1298 1317 ∧
    (120482, some (Term.binary (.setp .ge 32 false) (.var 10580) lim3)) ∈ edge 1316 1317 ∧ (120481, some (Term.ternary .selp (.ternary .selp (quoT 10412 3) (.lit 0) (.binary (.setp .lt 32 false) (.var 10412) lim3)) (quoT 10580 3) (.binary (.setp .ge 32 false) (.var 10580) lim3))) ∈ edge 1316 1317 := by decide +kernel
theorem edges2620b : (137890, some (Term.ternary .selp (quoT 20836 2) (.var 137121) (.binary (.setp .lt 32 false) (.var 20836) limT))) ∈ edge 2601 2620 ∧ (137890, some (Term.ternary .selp (.ternary .selp (quoT 20836 2) (.var 137121) (.binary (.setp .lt 32 false) (.var 20836) limT)) (quoT 21004 2) (.binary (.setp .ge 32 false) (.var 21004) limT))) ∈ edge 2619 2620 := by decide +kernel
theorem edges1360 : predT 1360 = [1350, 1359] ∧ (120738, some (Term.var 10972)) ∈ edge 1359 1360 ∧ line 1350 = (some (1024, true), .bra 1360) ∧ look (bankAt 1350) 1024 = some (.binary (.setp .eq 32 false) (.var 10860) (.lit 0)) ∧ headOf 1350 = 1317 ∧ headOf 1359 = 1317 ∧ line 1318 = (some (973, true), .bra 2580) ∧ look (bankAt 1318) 973 = some (.var 120482) := by decide +kernel
theorem edges2671 : predT 2671 = [2661, 2670] ∧ (138146, some (Term.var 21460)) ∈ edge 2670 2671 ∧ line 2661 = (some (2047, true), .bra 2671) ∧ look (bankAt 2661) 2047 = some (.binary (.setp .eq 32 false) (.var 21348) (.lit 0)) ∧ headOf 2661 = 2620 ∧ headOf 2670 = 2620 ∧ line 2629 = (some (1994, true), .bra 2678) ∧ look (bankAt 2629) 1994 = some (.var 137888) := by decide +kernel
theorem edges2678b : (138409, some (Term.var 120738)) ∈ edge 1366 2678 ∧ (138409, some (Term.var 138146)) ∈ edge 2677 2678 ∧ headOf 1366 = 1360 ∧ headOf 2677 = 2671 := by decide +kernel

/-- A number below a limit is of a block below the sum. -/
theorem quo_lt {a B c : Nat} (hB : B ≤ 88) (hc : c ≤ 3) (h : a % 2 ^ 32 < B * 2 ^ c % 2 ^ 32 % 2 ^ 32) : a % 2 ^ 32 / 2 ^ c < B := by
  interval_cases c <;> omega

namespace World
variable {N : Nat → Nat}

/-- A first claim that holds has a block of the sum's. -/
theorem claim_one (TN : Lanes W N) {t : Thread k} {j : Nat} (hj : j < (W.runs t).length) (hp : W.Past t (j + 1)) (hq : W.pc t (j + 1) = 1317) (h0 : W.ρ t (j + 1) 120482 = 0) : W.ρ t (j + 1) 120481 < sumTo N 32 := by
  have hpr := came_from W hj hq (by decide) (by decide +kernel)
  have hB := sum_blk TN.small
  have hS := sum_right TN j hj.le (hp.mono (Nat.le_succ j))
  obtain ⟨p, a1, a2, b1, b2⟩ := edges1317
  rw [p] at hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
  rcases hpr with h | h
  · have e1 := edge_far W hj h hq rfl a1 (by decide)
    have e2 := edge_far W hj h hq rfl a2 (by decide)
    simp only [Term.eval, lim3, quoT, op_ge, op_lt, op_sel, op_shl _ _ _ (show 3 ≤ 32 by decide) (show 3 < 2 ^ 32 by decide), op_shr _ _ _ (show 3 ≤ 32 by decide) (show 3 < 2 ^ 32 by decide)] at e1 e2
    rw [h0] at e1
    by_cases hc : W.ρ t j 10412 % 2 ^ 32 < W.ρ t j 9804 * 2 ^ 3 % 2 ^ 32 % 2 ^ 32
    · rw [ite_eq_left hc, ite_eq_right (by decide)] at e2
      rw [e2]; exact (quo_lt (by omega) (by decide) hc).trans_le hS
    · rw [ite_eq_left (Nat.le_of_not_lt hc)] at e1; cases e1
  · have e1 := edge_far W hj h hq rfl b1 (by decide)
    have e2 := edge_far W hj h hq rfl b2 (by decide)
    simp only [Term.eval, lim3, quoT, op_ge, op_lt, op_sel, op_shl _ _ _ (show 3 ≤ 32 by decide) (show 3 < 2 ^ 32 by decide), op_shr _ _ _ (show 3 ≤ 32 by decide) (show 3 < 2 ^ 32 by decide)] at e1 e2
    rw [h0] at e1
    by_cases hc : W.ρ t j 10580 % 2 ^ 32 < W.ρ t j 9804 * 2 ^ 3 % 2 ^ 32 % 2 ^ 32
    · rw [ite_eq_right (Nat.not_le_of_lt hc), ite_eq_left rfl] at e2
      rw [e2]; exact (quo_lt (by omega) (by decide) hc).trans_le hS
    · rw [ite_eq_left (Nat.le_of_not_lt hc)] at e1; cases e1

theorem claim_two (TN : Lanes W N) {t : Thread k} {j : Nat} (hj : j < (W.runs t).length) (hp : W.Past t (j + 1)) (hq : W.pc t (j + 1) = 2620) (h0 : W.ρ t (j + 1) 137888 = 0) : W.ρ t (j + 1) 137890 < sumTo N 32 := by
  have hpr := came_from W hj hq (by decide) (by decide +kernel)
  have hB := sum_blk TN.small
  have hS := sum_right TN j hj.le (hp.mono (Nat.le_succ j))
  obtain ⟨p, a1, -, b1, -⟩ := edges2620
  obtain ⟨a2, b2⟩ := edges2620b
  rw [p] at hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
  rcases hpr with h | h
  · have e1 := edge_far W hj h hq rfl a1 (by decide)
    have e2 := edge_far W hj h hq rfl a2 (by decide)
    simp only [Term.eval, limT, quoT, op_ge, op_lt, op_sel, op_shl _ _ _ (show 2 ≤ 32 by decide) (show 2 < 2 ^ 32 by decide), op_shr _ _ _ (show 2 ≤ 32 by decide) (show 2 < 2 ^ 32 by decide)] at e1 e2
    rw [h0] at e1
    by_cases hc : W.ρ t j 20836 % 2 ^ 32 < W.ρ t j 9804 * 2 ^ 2 % 2 ^ 32 % 2 ^ 32
    · rw [ite_eq_left hc, ite_eq_right (by decide)] at e2
      rw [e2]; exact (quo_lt (by omega) (by decide) hc).trans_le hS
    · rw [ite_eq_left (Nat.le_of_not_lt hc)] at e1; cases e1
  · have e1 := edge_far W hj h hq rfl b1 (by decide)
    have e2 := edge_far W hj h hq rfl b2 (by decide)
    simp only [Term.eval, limT, quoT, op_ge, op_lt, op_sel, op_shl _ _ _ (show 2 ≤ 32 by decide) (show 2 < 2 ^ 32 by decide), op_shr _ _ _ (show 2 ≤ 32 by decide) (show 2 < 2 ^ 32 by decide)] at e1 e2
    rw [h0] at e1
    by_cases hc : W.ρ t j 21004 % 2 ^ 32 < W.ρ t j 9804 * 2 ^ 2 % 2 ^ 32 % 2 ^ 32
    · rw [ite_eq_right (Nat.not_le_of_lt hc), ite_eq_left rfl] at e2
      rw [e2]; exact (quo_lt (by omega) (by decide) hc).trans_le hS
    · rw [ite_eq_left (Nat.le_of_not_lt hc)] at e1; cases e1

/-- Past the test of a claim, its block is one of the sum's. -/
theorem claimed (TN : Lanes W N) {t : Thread k} {i p s b q c r u : Nat} (hs : (s, b, q, c, r, u) ∈ [(1324, 120481, 1317, 120482, 973, 2580), (2635, 137890, 2620, 137888, 1994, 2678)]) (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = p) (hh : headOf p = q) (h1 : s ≤ p) (hl : p < len) : W.ρ t i b < sumTo N 32 := by
  have hqp : q < p := by simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hs; omega
  obtain ⟨g1, g⟩ := at_head W hi.le hpc hl hh hqp
  have hpos : i - (p - q) ≠ 0 := fun h => by
    rw [h] at g1; have := (W.way t).pc0.symm.trans g1
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hs; omega
  obtain ⟨m, hm⟩ : ∃ m, i - (p - q) = m + 1 := ⟨i - (p - q) - 1, by omega⟩
  rw [hm] at g1 g
  have hmj : m < (W.runs t).length := by omega
  have hpm : W.Past t (m + 1) := hp.mono (by omega)
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hs
  obtain ⟨-, -, -, -, -, -, a1, a2⟩ := edges1360
  obtain ⟨-, -, -, -, -, -, b1, b2⟩ := edges2671
  rcases hs with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · have h0 : W.ρ t i 120482 = 0 := (W.way t).passed1 (q := 1318) (r := 973) (u := 2580) (c := .var 120482) hi.le hpc hl (by omega) (by omega) a1 a2 (by simp only [Term.avoids, Bool.or_eq_true, blt_dec, ble_dec, decide_eq_true_eq]; unfold ans; unfold len at hl; omega)
    rw [g 120481 (.inl (by decide))]; exact claim_one TN hmj hpm g1 (by rw [← g 120482 (.inl (by decide))]; exact h0)
  · have h0 : W.ρ t i 137888 = 0 := (W.way t).passed1 (q := 2629) (r := 1994) (u := 2678) (c := .var 137888) hi.le hpc hl (by omega) (by omega) b1 b2 (by simp only [Term.avoids, Bool.or_eq_true, blt_dec, ble_dec, decide_eq_true_eq]; unfold ans; unfold len at hl; omega)
    rw [g 137890 (.inl (by decide))]; exact claim_two TN hmj hpm g1 (by rw [← g 137888 (.inl (by decide))]; exact h0)

theorem rows_one (TN : Lanes W N) {t : Thread k} {j : Nat} (hj : j < (W.runs t).length) (hp : W.Past t (j + 1)) (hq : W.pc t (j + 1) = 1360) : 1 ≤ W.ρ t (j + 1) 120738 ∧ W.ρ t (j + 1) 120738 ≤ 240 := by
  have hpr := came_from W hj hq (by decide) (by decide +kernel)
  have hB := sum_blk TN.small
  have hpj := hp.mono (Nat.le_succ j)
  obtain ⟨p, a1, a2, a3, a4, a5, -, -⟩ := edges1360
  rw [p] at hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
  rcases hpr with h | h
  · exfalso
    have hb := claimed TN (p := 1350) (.head _) hj hpj h a4 (by decide) (by decide)
    obtain ⟨e, he, -, -, h4⟩ := voted TN.each hB (s := 1324) (.head _) (knows2 TN (.head _)) hj hpj h (by decide) (by decide) hb
    have hc := (took_br hj h a2 a3).1 (by rw [hq]; decide)
    simp only [Term.eval, op_eq] at hc
    rw [show W.ρ t j 10860 = 2 ^ e from h4, ite_eq_right] at hc
    · exact hc rfl
    · have : 2 ^ e < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) (by omega)
      rw [Nat.mod_eq_of_lt this]; exact Nat.pos_iff_ne_zero.1 (Nat.two_pow_pos e)
  · have hb := claimed TN (p := 1359) (.head _) hj hpj h a5 (by decide) (by decide)
    obtain ⟨e, he, h2, h3, -, h5⟩ := picked TN.each hB (s := 1324) (.head _) (knows2 TN (.head _)) hj hp h hb
    have e1 : W.ρ t (j + 1) 120738 = W.ρ t (j + 1) 10972 := by
      rw [(W.way t).enters' hj h hq rfl a1, ans_is W hj (by decide) (by rw [h]; decide), h]; rfl
    have hstep : sumTo N (e + 1) = sumTo N e + blk (N e) := by simp [sumTo, nOf, he]
    have hpos : 0 < N e := by
      by_contra h0; rw [show N e = 0 by omega, show blk 0 = 0 by decide] at hstep; omega
    obtain ⟨c1, c2, -⟩ := step239 hpos (TN.each e he) (q := W.ρ t j 120481 - sumTo N e) (by omega)
    rw [e1, show W.ρ t (j + 1) 10972 = _ from h5]; exact ⟨c1, c2⟩

theorem rows_two (TN : Lanes W N) {t : Thread k} {j : Nat} (hj : j < (W.runs t).length) (hp : W.Past t (j + 1)) (hq : W.pc t (j + 1) = 2671) : 1 ≤ W.ρ t (j + 1) 138146 ∧ W.ρ t (j + 1) 138146 ≤ 240 := by
  have hpr := came_from W hj hq (by decide) (by decide +kernel)
  have hB := sum_blk TN.small
  have hpj := hp.mono (Nat.le_succ j)
  obtain ⟨p, a1, a2, a3, a4, a5, -, -⟩ := edges2671
  rw [p] at hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
  rcases hpr with h | h
  · exfalso
    have hb := claimed TN (p := 2661) (.tail _ (.head _)) hj hpj h a4 (by decide) (by decide)
    obtain ⟨e, he, -, -, h4⟩ := voted TN.each hB (s := 2635) (.tail _ (.head _)) (knows2 TN (.tail _ (.head _))) hj hpj h (by decide) (by decide) hb
    have hc := (took_br hj h a2 a3).1 (by rw [hq]; decide)
    simp only [Term.eval, op_eq] at hc
    rw [show W.ρ t j 21348 = 2 ^ e from h4, ite_eq_right] at hc
    · exact hc rfl
    · have : 2 ^ e < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) (by omega)
      rw [Nat.mod_eq_of_lt this]; exact Nat.pos_iff_ne_zero.1 (Nat.two_pow_pos e)
  · have hb := claimed TN (p := 2670) (.tail _ (.head _)) hj hpj h a5 (by decide) (by decide)
    obtain ⟨e, he, h2, h3, -, h5⟩ := picked TN.each hB (s := 2635) (.tail _ (.head _)) (knows2 TN (.tail _ (.head _))) hj hp h hb
    have e1 : W.ρ t (j + 1) 138146 = W.ρ t (j + 1) 21460 := by
      rw [(W.way t).enters' hj h hq rfl a1, ans_is W hj (by decide) (by rw [h]; decide), h]; rfl
    have hstep : sumTo N (e + 1) = sumTo N e + blk (N e) := by simp [sumTo, nOf, he]
    have hpos : 0 < N e := by
      by_contra h0; rw [show N e = 0 by omega, show blk 0 = 0 by decide] at hstep; omega
    obtain ⟨c1, c2, -⟩ := step239 hpos (TN.each e he) (q := W.ρ t j 137890 - sumTo N e) (by omega)
    rw [e1, show W.ρ t (j + 1) 21460 = _ from h5]; exact ⟨c1, c2⟩

/-- **A task that is one has 1 to 240 rows.** -/
theorem kind_rows (TN : Lanes W N) {t : Thread k} : ∀ i ≤ (W.runs t).length, W.Past t i → W.ρ t i 138404 = 0 ∨ 1 ≤ W.ρ t i 138409 ∧ W.ρ t i 138409 ≤ 240 := by
  intro i
  induction i with
  | zero => intro _ _; exact .inl (zero_at W t (by decide))
  | succ j ih =>
    intro hj hp
    have hj : j < (W.runs t).length := hj
    have hpj := hp.mono (Nat.le_succ j)
    by_cases hq : W.pc t (j + 1) = 2678
    · have hpr := came_from W hj hq (by decide) (by decide +kernel)
      obtain ⟨p, a1, a2, a3, a4, a5⟩ := edges2678
      obtain ⟨b1, b2, b3, b4⟩ := edges2678b
      rw [p] at hpr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
      have back : ∀ {p q v}, W.pc t j = p → headOf p = q → q < p → p < len → 0 < q → 100000 ≤ v → ∃ m, m < (W.runs t).length ∧ W.Past t (m + 1) ∧ W.pc t (m + 1) = q ∧ W.ρ t j v = W.ρ t (m + 1) v := fun {p q v} h1 h2 h3 h4 h5 h6 => by
        obtain ⟨g1, g⟩ := at_head W hj.le h1 h4 h2 h3
        obtain ⟨m, hm⟩ : ∃ m, j - (p - q) = m + 1 := by
          cases h : j - (p - q) with
          | zero => rw [h] at g1; have := (W.way t).pc0.symm.trans g1; omega
          | succ m => exact ⟨m, rfl⟩
        exact ⟨m, by omega, hpj.mono (by omega), by rw [← hm]; exact g1, by rw [← hm]; exact g v (.inl h6)⟩
      rcases hpr with h | h | h
      · right
        have e1 : W.ρ t (j + 1) 138409 = W.ρ t j 120738 := edge_far W hj h hq rfl b1 (by decide)
        obtain ⟨m, m1, m2, m3, m4⟩ := back (v := 120738) h b3 (by decide) (by decide) (by decide) (by decide)
        rw [e1, m4]; exact rows_one TN m1 m2 m3
      · exact .inl (edge_far W hj h hq rfl a3 rfl)
      · right
        have e1 : W.ρ t (j + 1) 138409 = W.ρ t j 138146 := edge_far W hj h hq rfl b2 (by decide)
        obtain ⟨m, m1, m2, m3, m4⟩ := back (v := 138146) h b4 (by decide) (by decide) (by decide) (by decide)
        rw [e1, m4]; exact rows_two TN m1 m2 m3
    · have k1 : W.ρ t (j + 1) 138404 = W.ρ t j 138404 := by_contra fun h => hq (head_change W hj (by decide) (by decide +kernel) h)
      have k2 : W.ρ t (j + 1) 138409 = W.ρ t j 138409 := by_contra fun h => hq (head_change W hj (by decide) (by decide +kernel) h)
      rw [k1, k2]; exact ih hj.le hpj
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.kind_rows
