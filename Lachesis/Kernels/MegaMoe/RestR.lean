import Kernels.MegaMoe.RestE

/-! # Every row of an expert's table is cleared -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {t u : Thread k} {i j : Nat}

/-- How many rows a lane clears, its last bits. -/
def cT (m : Nat) : Term := .binary (.and 32) cntT (.lit m)
theorem row_brs : (line 1024 = (some (764, true), .bra 1121) ∧ look (bankAt 1024) 764 = some (.binary (.setp .ge 32 false) (.unary .mov (.var 2)) (.binary (.min 32 false) (.unary (.cvt 32 64 false) (.var 8260)) (.lit 17280)))) ∧
    (line 1034 = (some (773, true), .bra 1080) ∧ look (bankAt 1034) 773 = some (.binary (.setp .lt 32 false) (.binary (.add 32) (.binary (.max 32 false) (.binary (.min 32 false) (.unary (.cvt 32 64 false) (.var 8260)) (.lit 17280)) (.binary (.add 32) (.unary .mov (.var 2)) (.lit 32))) (.unary (.not 32) (.unary .mov (.var 2)))) (.lit 224))) ∧
    (line 1076 = (some (803, true), .bra 1040) ∧ look (bankAt 1076) 803 = some (.binary (.setp .ne 32 false) (.binary (.add 32) (.var 115618) (.lit 8)) (.lit 0))) ∧
    (line 1079 = (some (804, true), .bra 1121) ∧ look (bankAt 1079) 804 = some (.binary (.setp .eq 32 false) (cT 7) (.lit 0))) ∧
    (line 1082 = (some (806, true), .bra 1102) ∧ look (bankAt 1082) 806 = some (.binary (.setp .lt 32 false) (cT 7) (.lit 4))) ∧
    (line 1101 = (some (819, true), .bra 1121) ∧ look (bankAt 1101) 819 = some (.binary (.setp .eq 32 false) (cT 3) (.lit 0))) ∧
    (line 1103 = (some (820, true), .bra 1117) ∧ look (bankAt 1103) 820 = some (.binary (.setp .eq 32 false) (cT 3) (.lit 1))) ∧
    (line 1116 = (some (829, true), .bra 1121) ∧ look (bankAt 1116) 829 = some (.unary (.not 1) (.binary (.setp .ne 32 false) (cT 1) (.lit 0)))) := by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem left_mod (n l : Nat) : left (n % 2 ^ 32) l = left n l := by rw [left_def, left_def, Nat.mod_mod]

namespace World
/-- Straight on, in a run that has ended. -/
theorem Ended.goes (E : W.Ended) {p n : Nat} (hf : flatOn p n = true) (h : W.pc t i = p) (hi : i < (W.runs t).length) (hp : p + n < len) : i + n < (W.runs t).length ∧ W.pc t (i + n) = p + n := by
  obtain ⟨h1, h2⟩ := ahead (t := t) (n := n) le_rfl hf h hi.le fun q hq => by rw [E.last t]; omega
  refine ⟨?_, h2⟩
  rcases Nat.lt_or_eq_of_le h1 with h3 | h3
  · exact h3
  · rw [h3, E.last t] at h2; omega

/-- The expert whose table a warp clears. -/
def cx (t : Thread k) : Nat := 4 * t.1.val + wp t - 4
/-- How many rows of its expert's table a lane clears. -/
def lft (C : Call) (t : Thread k) : Nat := left (rowsOf C (rows k) (cx t)) (ln t)
/-- The lane's `q`th row is cleared. -/
def RowDone (W : World k d C) (t : Thread k) (q : Nat) : Prop := ∀ o, 21140224 + 4 * (17280 * cx t + ln t + 32 * q) ≤ o → o < 21140224 + 4 * (17280 * cx t + ln t + 32 * q) + 4 → W.Cleared (MegaMoe.buf o)

theorem lft_at (hi : i < (W.runs t).length) (hp : W.Past t i) (h : 1021 ≤ W.pc t i ∧ W.pc t i < 1125) : left (W.ρ t i 8260) (W.ρ t i 2) = lft C t := by
  rw [ln_num hi.le, ← left_mod, told_rows hi hp h]; rfl

theorem Ended.row_store (E : W.Ended) (hw : wp t < 4) (h19 : cx t ≤ 15) (hi : i < (W.runs t).length) {x : Nat × Nat} (hx : x ∈ rowR) (hpc : W.pc t i = x.1) {t' : Term} {q : Nat} (hT : rowT x.1 = rowA t') (hv : t'.eval (W.ρ t i) = 17280 * cx t + ln t + 32 * q) (hq : ln t + 32 * q ≤ 17279) : RowDone W t q := fun o h1 h2 => by
  obtain ⟨l1, l2, l3, l4, l5⟩ := row_lines _ hx
  rw [hT] at l2
  exact E.cleared hw hi hpc l3 (by omega) l1 rfl l2 (fun hb => by rw [rowA_eval hb (buf_room W).2.1 hv (by omega), Nat.add_assoc]) (.inl rfl) (by omega) (by omega) h1 h2

/-- What a store past the loop reaches. -/
theorem _root_.Lachesis.MegaMoe.past_eval {ρ : Valuation} {v x e m : Nat} (he : expT.eval ρ = e) (h15 : e ≤ 15) (hv : ρ v = x) (hx : x + m ≤ 17279) :
    (Term.binary (.add 32) (.binary (.add 32) (.var v) (.binary (.mulLo 32) expT (.lit 17280))) (.lit m)).eval ρ = 17280 * e + x + m ∧ (Term.binary (.add 32) (.var v) (.binary (.mulLo 32) expT (.lit 17280))).eval ρ = 17280 * e + x := by
  simp only [Term.eval, op_add, op_mul, hv, he]; constructor <;> omega

/-- A thread is not at its end at a line of the text. -/
theorem Ended.in_ (E : W.Ended) {p : Nat} (hi : i < (W.runs t).length) (h : W.pc t (i + 1) = p) (hp : p < len) : i + 1 < (W.runs t).length := by
  by_contra h1
  rw [show i + 1 = (W.runs t).length by omega, E.last t] at h; omega

section
variable (E : W.Ended) (hw : wp t < 4) (hc : 4 ≤ 4 * t.1.val + wp t ∧ 4 * t.1.val + wp t ≤ 19) (hl : ln t < rowsOf C (rows k) (cx t))
include E hw hc hl

theorem Ended.row_facts : cx t ≤ 15 ∧ 1 ≤ lft C t ∧ ln t + 32 * (lft C t - 1) ≤ 17279 ∧ lft C t ≤ 540 := by
  have hN : rowsOf C (rows k) (cx t) ≤ 17280 := rows_le W
  exact ⟨by unfold cx; omega, left_le (n := rowsOf C (rows k) (cx t)) (ln_lt t) (by omega)⟩
theorem Ended.exp_at (hi : i < (W.runs t).length) (h : 1021 ≤ W.pc t i ∧ W.pc t i < 1125) : expT.eval (W.ρ t i) = cx t ∧ cntT.eval (W.ρ t i) = lft C t := by
  obtain ⟨h3, h4⟩ := who_num hi.le (E.past t i) (by omega)
  have h5 := told_rows hi (E.past t i) h
  have h6 : W.ρ t i 2 = ln t := ln_num hi.le
  have hN : rowsOf C (rows k) (cx t) ≤ 17280 := rows_le W
  refine ⟨by rw [exp_eval (by rw [h3, h4]; exact hc), h3, h4]; rfl, ?_⟩
  rw [cnt_eval (by rw [h6]; exact ln_lt t) (by rw [h6, h5]; change ln t < min (rowsOf C (rows k) (cx t)) 17280; have := ln_lt t; have := hl; omega), lft_at hi (E.past t i) h]

/-- A store of a block of lines, by what a number was at the block's head `H`. -/
theorem Ended.row_past {H v x m q : Nat} {r : Nat × Nat} (g1 : i < (W.runs t).length) (hr : r ∈ rowR) (g2 : W.pc t i = r.1) (hH : 1080 ≤ H) (hHr : H < r.1) (hh : headOf r.1 = H) (hv : W.ρ t (i - (r.1 - H)) v = x) (h100 : 100000 ≤ v) (hx : x + m = ln t + 32 * q) (hq : q < lft C t)
    (hT : rowT r.1 = rowA (.binary (.add 32) (.binary (.add 32) (.var v) (.binary (.mulLo 32) expT (.lit 17280))) (.lit m)) ∨ m = 0 ∧ rowT r.1 = rowA (.binary (.add 32) (.var v) (.binary (.mulLo 32) expT (.lit 17280)))) : RowDone W t q := by
  obtain ⟨f1, f2, f3, f4⟩ := E.row_facts hw hc hl
  obtain ⟨-, -, -, g3, g4⟩ := row_lines _ hr
  obtain ⟨-, st⟩ := at_head W g1.le g2 (by unfold len; omega) hh (by omega)
  have st := (st v (.inl h100)).trans hv
  have ex := (E.exp_at hw hc hl g1 (by rw [g2]; omega)).1
  have hq' : ln t + 32 * q ≤ 17279 := by omega
  obtain ⟨p1, p2⟩ := past_eval (m := m) ex f1 st (by omega)
  rcases hT with hT | ⟨rfl, hT⟩
  · exact E.row_store hw f1 g1 hr g2 hT (by rw [p1]; omega) hq'
  · exact E.row_store hw f1 g1 hr g2 hT (by rw [p2]; omega) hq'

theorem Ended.rows1117 (hi : i < (W.runs t).length) (hpc : W.pc t i = 1117) : RowDone W t (lft C t - 1) := by
  obtain ⟨f1, f2, f3, f4⟩ := E.row_facts hw hc hl
  obtain ⟨-, h1⟩ := head1117 hi.le (E.past t i) hpc
  rw [lft_at hi (E.past t i) (by rw [hpc]; decide), show W.ρ t i 2 = ln t from ln_num hi.le] at h1
  obtain ⟨g1, g2⟩ := E.goes (n := 3) (flat_le row_flat.2.2.2.2.2.2.2.2.2 (by decide)) hpc hi (by decide)
  exact E.row_past hw hc hl (r := (1120, 832)) (m := 0) (H := 1117) (v := 116384) g1 (by decide) g2 (by decide) (by decide) (by decide +kernel) h1 (by decide) (by omega) (by omega) (.inr ⟨rfl, rfl⟩)

theorem Ended.rows1102 (hi : i < (W.runs t).length) (hpc : W.pc t i = 1102) : ∀ q, lft C t / 4 * 4 ≤ q → q < lft C t → RowDone W t q := by
  obtain ⟨f1, f2, f3, f4⟩ := E.row_facts hw hc hl
  obtain ⟨-, -, -, -, -, -, ⟨b1, b2⟩, ⟨b3, b4⟩⟩ := row_brs
  obtain ⟨g1, g2⟩ := E.goes (n := 1) row_flat.2.2.2.2.2.2.2.1 hpc hi (by decide)
  obtain ⟨-, h1, h0⟩ := head1102 hi.le (E.past t i) hpc
  rw [lft_at hi (E.past t i) (by rw [hpc]; decide), show W.ρ t i 2 = ln t from ln_num hi.le] at h1
  rw [lft_at hi (E.past t i) (by rw [hpc]; decide)] at h0
  have cv := fun {j} (hj : j < (W.runs t).length) h => (E.exp_at (i := j) hw hc hl hj h).2
  intro q h3 h4
  by_cases hb : lft C t % 4 = 1
  · have g3 : W.pc t (i + 1 + 1) = 1117 := by
      by_contra hne
      have := (took_br g1 g2 b1 b2).2 hne
      simp only [cT, Term.eval, cv g1 (by rw [g2]; decide), op_eq, op_and, and3] at this
      rw [ite_eq_left (by omega)] at this; cases this
    obtain rfl : q = lft C t - 1 := by omega
    exact E.rows1117 hw hc hl (E.in_ g1 g3 (by decide)) g3
  have g3 : W.pc t (i + 1 + 1) = 1104 := by
    by_contra hne
    refine (took_br g1 g2 b1 b2).1 hne ?_
    simp only [cT, Term.eval, cv g1 (by rw [g2]; decide), op_eq, op_and, and3]
    exact ite_eq_right (by omega)
  have g4 := E.in_ g1 g3 (by decide)
  by_cases hq0 : q < lft C t / 4 * 4 + 2
  · rcases (by omega : q = lft C t / 4 * 4 ∨ q = lft C t / 4 * 4 + 1) with hq | hq
    · obtain ⟨g5, g6⟩ := E.goes (n := 3) (flat_le row_flat.2.2.2.2.2.2.2.2.1 (by decide)) g3 g4 (by decide)
      exact E.row_past hw hc hl (r := (1107, 823)) (m := 0) (H := 1102) (v := 116128) g5 (by decide) g6 (by decide) (by decide) (by decide +kernel) h1 (by decide) (by omega) h4 (.inr ⟨rfl, rfl⟩)
    · obtain ⟨g5, g6⟩ := E.goes (n := 7) (flat_le row_flat.2.2.2.2.2.2.2.2.1 (by decide)) g3 g4 (by decide)
      exact E.row_past hw hc hl (r := (1111, 826)) (m := 32) (H := 1102) (v := 116128) g5 (by decide) g6 (by decide) (by decide) (by decide +kernel) h1 (by decide) (by omega) h4 (.inl rfl)
  · obtain rfl : q = lft C t - 1 := by omega
    obtain ⟨g5, g6⟩ := E.goes (n := 12) row_flat.2.2.2.2.2.2.2.2.1 g3 g4 (by decide)
    have g7 : W.pc t (i + 1 + 1 + 12 + 1) = 1117 := by
      by_contra hne
      refine (took_br g5 g6 b3 b4).1 hne ?_
      simp only [cT, Term.eval, cv g5 (by rw [g6]; decide), op_ne, op_and, and1, not1]
      rw [ite_eq_left (by omega)]; rfl
    exact E.rows1117 hw hc hl (E.in_ g5 g7 (by decide)) g7

theorem Ended.rows1080 (hi : i < (W.runs t).length) (hpc : W.pc t i = 1080) : ∀ q, lft C t / 8 * 8 ≤ q → q < lft C t → RowDone W t q := by
  obtain ⟨f1, f2, f3, f4⟩ := E.row_facts hw hc hl
  obtain ⟨-, -, -, -, ⟨b1, b2⟩, ⟨b3, b4⟩, -⟩ := row_brs
  obtain ⟨g1, g2⟩ := E.goes (n := 2) row_flat.2.2.2.2.2.1 hpc hi (by decide)
  obtain ⟨-, h1, h0⟩ := head1080 hi.le (E.past t i) hpc
  rw [lft_at hi (E.past t i) (by rw [hpc]; decide), show W.ρ t i 2 = ln t from ln_num hi.le] at h1
  rw [lft_at hi (E.past t i) (by rw [hpc]; decide)] at h0
  have cv := fun {j} (hj : j < (W.runs t).length) h => (E.exp_at (i := j) hw hc hl hj h).2
  intro q h3 h4
  by_cases hb : lft C t % 8 < 4
  · have g3 : W.pc t (i + 2 + 1) = 1102 := by
      by_contra hne
      have := (took_br g1 g2 b1 b2).2 hne
      simp only [cT, Term.eval, cv g1 (by rw [g2]; decide), op_lt, op_and, and7] at this
      rw [ite_eq_left (by omega)] at this; cases this
    exact E.rows1102 hw hc hl (E.in_ g1 g3 (by decide)) g3 q (by omega) h4
  have g3 : W.pc t (i + 2 + 1) = 1083 := by
    by_contra hne
    refine (took_br g1 g2 b1 b2).1 hne ?_
    simp only [cT, Term.eval, cv g1 (by rw [g2]; decide), op_lt, op_and, and7]
    exact ite_eq_right (by omega)
  have g4 := E.in_ g1 g3 (by decide)
  have one : ∀ g < 4, ∀ {r : Nat}, (1086 + 4 * g, r) ∈ rowR → headOf (1086 + 4 * g) = 1080 → rowT (1086 + 4 * g) = rowA (.binary (.add 32) (.binary (.add 32) (.var 115872) (.binary (.mulLo 32) expT (.lit 17280))) (.lit (32 * g))) ∨ 32 * g = 0 ∧ rowT (1086 + 4 * g) = rowA (.binary (.add 32) (.var 115872) (.binary (.mulLo 32) expT (.lit 17280))) → RowDone W t (lft C t / 8 * 8 + g) := fun g hg r hr hh hT => by
    obtain ⟨g5, g6⟩ := E.goes (n := 3 + 4 * g) (flat_le row_flat.2.2.2.2.2.2.1 (by omega)) g3 g4 (by unfold len; omega)
    exact E.row_past hw hc hl (r := (1086 + 4 * g, r)) (m := 32 * g) (H := 1080) (v := 115872) (x := ln t + 32 * (lft C t / 8 * 8)) g5 hr (by omega) (by decide) (by simp only; omega) hh (by
      rw [show i + 2 + 1 + (3 + 4 * g) - ((1086 + 4 * g, r).1 - 1080) = i by simp only; omega]; exact h1) (by decide) (by omega) (by omega) hT
  by_cases hq0 : q < lft C t / 8 * 8 + 4
  · rcases (by omega : q = lft C t / 8 * 8 + 0 ∨ q = lft C t / 8 * 8 + 1 ∨ q = lft C t / 8 * 8 + 2 ∨ q = lft C t / 8 * 8 + 3) with rfl | rfl | rfl | rfl
    · exact one 0 (by decide) (r := 809) (by decide) (by decide +kernel) (.inr ⟨rfl, rfl⟩)
    · exact one 1 (by decide) (r := 812) (by decide) (by decide +kernel) (.inl rfl)
    · exact one 2 (by decide) (r := 815) (by decide) (by decide +kernel) (.inl rfl)
    · exact one 3 (by decide) (r := 818) (by decide) (by decide +kernel) (.inl rfl)
  · obtain ⟨g5, g6⟩ := E.goes (n := 18) row_flat.2.2.2.2.2.2.1 g3 g4 (by decide)
    have g7 : W.pc t (i + 2 + 1 + 18 + 1) = 1102 := by
      by_contra hne
      refine (took_br g5 g6 b3 b4).1 hne ?_
      simp only [cT, Term.eval, cv g5 (by rw [g6]; decide), op_eq, op_and, and3]
      exact ite_eq_right (by omega)
    exact E.rows1102 hw hc hl (E.in_ g5 g7 (by decide)) g7 q (by omega) h4

/-- **From a round of the loop on, all further rows are cleared.** -/
theorem Ended.rows1040 : ∀ (m n i : Nat), i < (W.runs t).length → W.pc t i = 1040 → At1040 (W.ρ t i) n → lft C t / 8 ≤ n + m → ∀ q, 8 * n ≤ q → q < lft C t → RowDone W t q := by
  obtain ⟨f1, f2, f3, f4⟩ := E.row_facts hw hc hl
  obtain ⟨-, -, ⟨b1, b2⟩, ⟨b3, b4⟩, -⟩ := row_brs
  intro m
  induction m with
  | zero =>
    intro n i hi hpc h hm
    obtain ⟨-, h1, -⟩ := h
    rw [lft_at hi (E.past t i) (by rw [hpc]; decide)] at h1; omega
  | succ m ih =>
  intro n i hi hpc h hm q h3 h4
  obtain ⟨hC, h1, h5, h6, h7⟩ := h
  obtain ⟨w1, w2⟩ := who_num hi.le (E.past t i) (by omega)
  rw [lft_at hi (E.past t i) (by rw [hpc]; decide)] at h1 h7
  rw [show W.ρ t i 2 = ln t from ln_num hi.le, w1, w2] at h6
  have h32 := ln_lt t
  have one : ∀ g < 8, ∀ {r : Nat}, (1043 + 4 * g, r) ∈ rowR → headOf (1043 + 4 * g) = 1040 → rowT (1043 + 4 * g) = rowA (.binary (.add 32) (.var 115617) (.lit (4294898176 + 32 * g))) → RowDone W t (8 * n + g) := fun g hg r hr hh hT => by
    obtain ⟨g5, g6⟩ := E.goes (n := 3 + 4 * g) (flat_le row_flat.2.2.2.1 (by omega)) hpc hi (by unfold len; omega)
    have g6 : W.pc t (i + (3 + 4 * g)) = 1043 + 4 * g := by omega
    obtain ⟨-, st⟩ := at_head W g5.le g6 (by unfold len; omega) hh (by omega)
    have st := st 115617 (.inl (by decide))
    rw [show i + (3 + 4 * g) - (1043 + 4 * g - 1040) = i by omega, h6] at st
    refine E.row_store hw f1 g5 hr g6 hT ?_ (by omega)
    simp only [Term.eval, op_add, st]
    unfold cx at f1 ⊢; omega
  obtain ⟨g1, g2⟩ := E.goes (n := 36) row_flat.2.2.2.1 hpc hi (by decide)
  by_cases hq0 : q < 8 * n + 8
  · obtain ⟨g, hg, rfl⟩ : ∃ g < 8, q = 8 * n + g := ⟨q - 8 * n, by omega, by omega⟩
    interval_cases g
    · exact one 0 (by decide) (r := 781) (by decide) (by decide +kernel) rfl
    · exact one 1 (by decide) (r := 784) (by decide) (by decide +kernel) rfl
    · exact one 2 (by decide) (r := 787) (by decide) (by decide +kernel) rfl
    · exact one 3 (by decide) (r := 790) (by decide) (by decide +kernel) rfl
    · exact one 4 (by decide) (r := 793) (by decide) (by decide +kernel) rfl
    · exact one 5 (by decide) (r := 796) (by decide) (by decide +kernel) rfl
    · exact one 6 (by decide) (r := 799) (by decide) (by decide +kernel) rfl
    · exact one 7 (by decide) (r := 802) (by decide) (by decide +kernel) rfl
  obtain ⟨-, st⟩ := at_head W g1.le g2 (by decide) (q := 1040) (by decide +kernel) (by decide)
  have st := st 115618 (.inl (by decide))
  rw [show i + 36 - (1040 + 36 - 1040) = i by omega, h7] at st
  by_cases hn : 8 * (n + 1) < lft C t / 8 * 8
  · have g3 : W.pc t (i + 36 + 1) = 1040 := by
      by_contra hne
      have := (took_br g1 g2 b1 b2).2 hne
      simp only [Term.eval, st, op_ne, op_add] at this
      rw [ite_eq_left (by omega)] at this; cases this
    have g4 := E.in_ g1 g3 (by decide)
    obtain ⟨n', h8⟩ := loop1040 g4.le (E.past t _) g3
    have h9 := h8.2.2.2.1
    have hx := edge_far W g1 g2 g3 (edge_eq% 1076 1040) (v := 115617) (by find) (by decide)
    obtain ⟨w1', w2'⟩ := who_num g4.le (E.past t _) (by omega)
    obtain ⟨-, st'⟩ := at_head W g1.le g2 (by decide) (q := 1040) (by decide +kernel) (by decide)
    have st' := st' 115617 (.inl (by decide))
    rw [show i + 36 - (1040 + 36 - 1040) = i by omega, h6] at st'
    simp only [Term.eval, op_add, st'] at hx
    rw [show W.ρ t (i + 36 + 1) 2 = ln t from ln_num g4.le, w1', w2', hx] at h9
    obtain rfl : n' = n + 1 := by omega
    exact ih (n + 1) _ g4 g3 h8 (by omega) q (by omega) h4
  · have g3 : W.pc t (i + 36 + 1) = 1077 := by
      by_contra hne
      refine (took_br g1 g2 b1 b2).1 hne ?_
      simp only [Term.eval, st, op_ne, op_add]
      exact ite_eq_right (by omega)
    obtain ⟨g5, g6⟩ := E.goes (n := 2) row_flat.2.2.2.2.1 g3 (E.in_ g1 g3 (by decide)) (by decide)
    have g7 : W.pc t (i + 36 + 1 + 2 + 1) = 1080 := by
      by_contra hne
      refine (took_br g5 g6 b3 b4).1 hne ?_
      simp only [cT, Term.eval, (E.exp_at hw hc hl g5 (by rw [g6]; decide)).2, op_eq, op_and, and7]
      exact ite_eq_right (by omega)
    exact E.rows1080 hw hc hl (E.in_ g5 g7 (by decide)) g7 q (by omega) h4

/-- **A lane that clears has cleared all its rows.** -/
theorem Ended.rows1025 (hi : i < (W.runs t).length) (hpc : W.pc t i = 1025) : ∀ q < lft C t, RowDone W t q := by
  obtain ⟨f1, f2, f3, f4⟩ := E.row_facts hw hc hl
  obtain ⟨-, ⟨b1, b2⟩, -⟩ := row_brs
  obtain ⟨g1, g2⟩ := E.goes (n := 9) row_flat.2.1 hpc hi (by decide)
  have hC := clears_from g1.le (E.past t _) (by omega)
  have hF := lft_at g1 (E.past t _) (by omega)
  have hln : W.ρ t (i + 9) 2 = ln t := ln_num g1.le
  intro q h4
  by_cases hb : lft C t < 8
  · have g3 : W.pc t (i + 9 + 1) = 1080 := by
      by_contra hne
      have := (took_br g1 g2 b1 b2).2 hne
      simp only [Term.eval, op_mov, op_add, op_lt, op_max, op_min, op_cvt, op_not, ite_eq_right_iff, Nat.one_ne_zero, imp_false, not_lt] at this
      have := left_eight hC this; omega
    exact E.rows1080 hw hc hl (E.in_ g1 g3 (by decide)) g3 q (by omega) h4
  have g3 : W.pc t (i + 9 + 1) = 1035 := by
    by_contra hne
    have := (took_br g1 g2 b1 b2).1 hne
    simp only [Term.eval, op_mov, op_add, op_lt, op_max, op_min, op_cvt, op_not] at this
    have := short_eval hC (ite10 this); omega
  obtain ⟨g5, g6⟩ := E.goes (n := 5) row_flat.2.2.1 g3 (E.in_ g1 g3 (by decide)) (by decide)
  obtain ⟨g7, g8⟩ := E.goes (n := 4) (flat_le row_flat.2.2.1 (by decide)) g3 (E.in_ g1 g3 (by decide)) (by decide)
  obtain ⟨n, h8⟩ := loop1040 g5.le (E.past t _) g6
  have h9 := h8.2.2.2.1
  have hx := edge_far W g7 g8 g6 (edge_eq% 1039 1040) (v := 115617) (by find) (by decide)
  obtain ⟨w1, w2⟩ := who_num g5.le (E.past t _) (by omega)
  obtain ⟨w3, w4⟩ := who_num g7.le (E.past t _) (by omega)
  have h32 := ln_lt t
  simp only [Term.eval, op_mov, op_add, op_mad, w3, w4, show W.ρ t (i + 9 + 1 + 4) 2 = ln t from ln_num g7.le] at hx
  rw [show W.ρ t (i + 9 + 1 + 5) 2 = ln t from ln_num g5.le, w1, w2, show i + 9 + 1 + 5 = i + 9 + 1 + 4 + 1 from rfl, hx] at h9
  obtain rfl : n = 0 := by omega
  exact E.rows1040 hw hc hl (lft C t / 8) 0 _ g5 g6 h8 (by omega) q (by omega) h4
end

theorem _root_.Lachesis.MegaMoe.row_tab : tabX 255 (blkWays 1 ++ [(1015, 1125)]) r1024 [(1024, 1)] = true := by decide +kernel
/-- **Every row of an expert's table is cleared.** -/
theorem Ended.clear_slot (E : W.Ended) {e s o : Nat} (he : e < 16) (hs : s < rowsOf C (rows k) e) (h1 : 21140224 + 4 * (17280 * e + s) ≤ o) (h2 : o < 21140224 + 4 * (17280 * e + s) + 4) : W.Cleared (MegaMoe.buf o) := by
  have hN : rowsOf C (rows k) e ≤ 17280 := rows_le W
  obtain ⟨t, t1, t2, t3⟩ := W.thread (e / 4 + 1) (e % 4) (s % 32) (by omega) (by omega) (by omega)
  have hcx : cx t = e := by unfold cx; omega
  have hc : 4 ≤ 4 * t.1.val + wp t ∧ 4 * t.1.val + wp t ≤ 19 := by omega
  have hw : wp t < 4 := by omega
  have hl : ln t < rowsOf C (rows k) (cx t) := by rw [hcx]; omega
  obtain ⟨i, hi, hpc⟩ := E.visits (t := t) row_tab rfl (mask_low hw) (shuns_app (ways1 (by omega)) fun x hx => by
    obtain rfl := List.mem_singleton.1 hx
    refine shun_br (r := 755) (c := (.binary (.setp .gt 32 false) (.binary (.add 32) (.binary (.add 32) (.binary (.shl 32) (.unary .mov (.var 3)) (.lit 2)) (.var 284)) (.lit 4294967292)) (.lit 15))) (by decide +kernel) (by decide +kernel) (fun i h1 _ h3 => ?_) (by decide)
    obtain ⟨-, a2, a3⟩ := on_day h3 (by decide) E h1
    simp only [Term.eval, op_mov, op_add, op_gt, op_shl _ _ _ (show 2 ≤ 32 by decide) (show 2 < 2 ^ 32 by decide), a2, a3, t1, t2]
    exact ite_eq_right (by omega))
  have g1 : W.pc t (i + 1) = 1025 := by
    by_contra hne
    refine (took_br hi hpc row_brs.1.1 row_brs.1.2).1 hne ?_
    have h5 := told_rows hi (E.past t i) (by omega)
    rw [show 4 * t.1.val + wp t - 4 = e from hcx] at h5
    simp only [Term.eval, op_mov, op_ge, op_min, op_cvt, show W.ρ t i 2 = ln t from ln_num hi.le]
    exact ite_eq_right (by omega)
  have hq : s / 32 < lft C t := by unfold lft; rw [hcx, left_def]; omega
  exact E.rows1025 hw hc hl (E.in_ hi g1 (by decide)) g1 _ hq o (by rw [hcx]; omega) (by rw [hcx]; omega)
end World
end Lachesis.MegaMoe
