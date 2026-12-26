import Kernels.MegaMoeEightGpus.GateS
import Kernels.MegaMoeEightGpus.Pull

/-!
# Which expert and block of rows a ticket is of

Lane `l` of the scheduler knows the rows of experts `l` and `32 + l`. By sums over the warp it knows how many blocks come before its experts' (`tops`), so of the 64 numbers of lanes one alone has a ticket's block among its own; its answer is told to all (`looked`). -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Arith

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

/-- The blocks of rows of all experts of the rank. -/
def expertBlks (k : Job) (C : Calls) : Nat := blocksTo k C 48
/-- The rows that lane `e` of the lookups' 64 has. -/
def rowsX (k : Job) (C : Calls) (e : Nat) : Nat := if e < 48 then rowsFor k C e else 0
theorem expert_few (h : Setup k C) : expertBlks k C ≤ 559 := off_le (rows_small h)
theorem rowsX_le (h : Setup k C) (e : Nat) : rowsX k C e ≤ 98304 := by
  unfold rowsX; split
  · rename_i he
    exact (Finset.single_le_sum (f := rowsFor k C) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 he)).trans (rows_small h)
  · exact Nat.zero_le _
/-- The sums over the lookups' lanes are those over the experts. -/
theorem offX (k : Job) (C : Calls) : ∀ {e}, e ≤ 48 → off (rowsX k C) e = blocksTo k C e := fun {e} he =>
  Finset.sum_congr rfl fun i hi => by rw [rowsX, ite_eq_left (by have := Finset.mem_range.1 hi; omega)]
theorem offX_all (k : Job) (C : Calls) : ∀ m, off (rowsX k C) (48 + m) = expertBlks k C
  | 0 => offX k C le_rfl
  | m + 1 => by rw [← Nat.add_assoc, off_succ, offX_all k C m, rowsX, ite_eq_right (by omega), show blk 0 = 0 by decide, Nat.add_zero]

namespace Look
def blkT (v : Nat) : Term := .binary (.shr 32 false) (.binary (.mulHi 32 false) (.binary (.add 32) (.var v) (.lit 191)) (.lit 2863311531)) (.lit 7)
def mostT (v : Nat) : Term := .ternary .selp (.lit 1) (blkT v) (.binary (.setp .lt 32 false) (.binary (.add 32) (.var v) (.lit 191)) (.lit 192))
def perA (a : Nat) : Term := .binary (.and 32) (.binary (.max 32 false) (.binary (.add 32) (.var (ans a 0)) (.lit 15)) (.lit 16)) (.lit 4294967280)
theorem blkT_eval {ρ : Valuation} {v n : Nat} (h : ρ v = n) (hn : n ≤ 98304) : (blkT v).eval ρ = blk n := by
  simp only [blkT, Term.eval, op_shr _ _ _ (show 7 ≤ 32 by decide) (show 7 < 2 ^ 32 by decide), op_hi 32, op_add, h]
  have h1 := blk_value (n := n) (by omega)
  have : (n + 191) % 2 ^ 32 = n + 191 := by omega
  rw [this] at h1
  rw [show 2863311531 % 2 ^ 32 = 2863311531 from rfl, Nat.mod_mod, this, Nat.mod_eq_of_lt (a := (n + 191) * 2863311531 / 2 ^ 32) (by omega)]; exact h1
theorem mostT_eval {ρ : Valuation} {v n : Nat} (h : ρ v = n) (hn : n ≤ 98304) : (mostT v).eval ρ = max 1 (blk n) := by
  have h1 := blkT_eval h hn
  change AluOp.apply .selp [1, (blkT v).eval ρ, AluOp.apply (.setp .lt 32 false) [AluOp.apply (.add 32) [ρ v, 191], 192]] = _
  have h2 := most_value (n := n) (by omega)
  rw [h1, h, op_add, op_lt, op_sel, ← h2, Nat.mod_mod, show 192 % 2 ^ 32 = 192 from rfl]
  by_cases h3 : (n + 191) % 2 ^ 32 < 192
  · rw [ite_eq_left h3, ite_eq_left h3, ite_eq_right (by decide)]
  · rw [ite_eq_right h3, ite_eq_right h3, ite_eq_left rfl]
theorem perT_eval {ρ : Valuation} {a n : Nat} (h : ρ (ans a 0) = (n + max 1 (blk n) - 1) / max 1 (blk n)) (hn : n ≤ 98304) : (perA a).eval ρ = per n := by
  have h1 : (n + max 1 (blk n) - 1) / max 1 (blk n) ≤ n + max 1 (blk n) := (Nat.div_le_self ..).trans (Nat.sub_le ..)
  have h2 : blk n ≤ 98304 := by unfold blk; omega
  simp only [perA, Term.eval, h, op_add, op_max, op_and]
  unfold per
  generalize (n + max 1 (blk n) - 1) / max 1 (blk n) = x at *
  rw [show max ((x + 15) % 2 ^ 32 % 2 ^ 32) (16 % 2 ^ 32) = max (x + 15) 16 by omega, mask16 (by omega)]
  exact Nat.mod_eq_of_lt (by omega)
end Look
open Look

theorem owned23 : headOfVar 136608 = some 2723 ∧ headOfVar 136864 = some 2745 := by decide +kernel
theorem know_text : predT 2723 = [2717, 2722] ∧ predT 2745 = [2739, 2744] ∧ headOf 2722 ≤ 2717 ∧ headOf 2744 ≤ 2739 ∧ (cutOf 2723).isSome = true ∧ (cutOf 2745).isSome = true := by decide +kernel
theorem know_edges : (136608, some (Term.unary (.cvt 32 64 false) (.var (ans 2721 0)))) ∈ edge 2722 2723 ∧ (136864, some (Term.lit 0)) ∈ edge 2739 2745 ∧ (136864, some (Term.unary (.cvt 32 64 false) (.var (ans 2743 0)))) ∈ edge 2744 2745 := by decide +kernel
def far1 : Term := .binary (.setp .gt 32 false) (.unary .mov (.var 2)) (.lit 47)
def far2 : Term := .binary (.setp .gt 32 false) (.binary (.add 32) (.unary .mov (.var 2)) (.lit 32)) (.lit 47)
theorem know_brs : brOk 2717 2723 far1 = true ∧ brOk 2739 2745 far2 = true := by decide +kernel
theorem div_lines : (line 2730 = (none, .alu (.div 32 false) 2099 [.reg 2098, .reg 2096]) ∧ rd (bankAt 2730) (.reg 2098) = some (.binary (.add 32) (.binary (.add 32) (.var 136608) (mostT 136608)) (.lit 4294967295)) ∧ rd (bankAt 2730) (.reg 2096) = some (mostT 136608)) ∧
    (line 2752 = (none, .alu (.div 32 false) 2121 [.reg 2120, .reg 2118]) ∧ rd (bankAt 2752) (.reg 2120) = some (.binary (.add 32) (.binary (.add 32) (.var 136864) (mostT 136864)) (.lit 4294967295)) ∧ rd (bankAt 2752) (.reg 2118) = some (mostT 136864)) := by decide +kernel
theorem dom2730 : domOk 2730 [(2731, 3245)] = true := by decide +kernel
theorem dom2752 : domOk 2752 [(2753, 3245)] = true := by decide +kernel

theorem sum_word {x n : Nat} (h : n ≤ 98304) (hx : x = 2 ^ 35 + n) : x % 2 ^ 64 % 2 ^ 32 = n := by omega

namespace World
/-- **Lane `l` knows the rows of expert `l`**, -/
theorem knows1 (S : Sums W) {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (hr : within [(2723, 3245)] (W.pc t i) = true) : W.ρ t i 136608 = rowsX k C (ln t) := by
  have T := W.way t
  have h32 := ln_lt t
  have hr' : 2723 ≤ W.pc t i ∧ W.pc t i < 3245 := by simpa only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] using hr
  obtain ⟨j, hj, hK, hs⟩ : ∃ j ≤ i, W.pc t j = 2723 ∧ ∀ m, j < m → m ≤ i → W.pc t m ≠ 2723 := by
    rcases Nat.lt_or_eq_of_le hr'.1 with h | h
    · obtain ⟨j, a, b, c⟩ := T.since_dom dom2723 hi (by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; exact ⟨h, hr'.2⟩) (by change W.pc t i < _; unfold tlen; omega)
      exact ⟨j, a.le, b, fun m h1 h2 h3 => by have := c m h1 h2; rw [show (W.st t m).pc = 2723 from h3] at this; cases this⟩
    · exact ⟨i, le_rfl, h.symm, fun m h1 h2 => by omega⟩
  rw [T.same owned23.1 (by decide) hj hi hs]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (not_first W (t := t) (i := j) (by rw [hK]; decide))
  have hm : m < (W.runs t).length := by omega
  have hpr := came_from W hm hK (by decide) (by decide) know_text.2.2.2.2.1
  rw [know_text.1] at hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
  have hln : W.ρ t m 2 = ln t := ln_num hm.le
  rcases hpr with h | h
  · obtain ⟨r, l1, l2⟩ := brOk_is know_brs.1
    have hb := (took_br hm h l1 l2).1 (by rw [hK]; decide)
    simp only [far1, Term.eval, hln, op_gt, op_mov] at hb
    have := ite10 hb; omega
  · have e1 := edge_far W hm h hK rfl know_edges.1 (by decide)
    obtain ⟨m1, m2, m3, -⟩ := T.at_ (q := 2721) hm.le h (by decide) (know_text.2.2.1.trans (by decide)) (by decide)
    have h9 := S.sched t (m - (2722 - 2721)) m3 (hp.mono (by omega)) m2
    rw [show m - (2722 - 2721) + 1 = m by omega] at h9
    simp only [Term.eval, op_cvt] at e1
    have hl := rowsX_le (C := C) W.set (ln t)
    rw [rowsX, ite_eq_left (by omega)] at hl ⊢
    rw [e1]; exact sum_word hl h9
/-- and of expert `32 + l`, if there is one. -/
theorem knows2 (S : Sums W) {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (hr : within [(2745, 3245)] (W.pc t i) = true) : W.ρ t i 136864 = rowsX k C (32 + ln t) := by
  have T := W.way t
  have h32 := ln_lt t
  have hr' : 2745 ≤ W.pc t i ∧ W.pc t i < 3245 := by simpa only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] using hr
  obtain ⟨j, hj, hK, hs⟩ : ∃ j ≤ i, W.pc t j = 2745 ∧ ∀ m, j < m → m ≤ i → W.pc t m ≠ 2745 := by
    rcases Nat.lt_or_eq_of_le hr'.1 with h | h
    · obtain ⟨j, a, b, c⟩ := T.since_dom dom2745 hi (by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; exact ⟨h, hr'.2⟩) (by change W.pc t i < _; unfold tlen; omega)
      exact ⟨j, a.le, b, fun m h1 h2 h3 => by have := c m h1 h2; rw [show (W.st t m).pc = 2745 from h3] at this; cases this⟩
    · exact ⟨i, le_rfl, h.symm, fun m h1 h2 => by omega⟩
  rw [T.same owned23.2 (by decide) hj hi hs]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (not_first W (t := t) (i := j) (by rw [hK]; decide))
  have hm : m < (W.runs t).length := by omega
  have hpr := came_from W hm hK (by decide) (by decide) know_text.2.2.2.2.2
  rw [know_text.2.1] at hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
  have hln : W.ρ t m 2 = ln t := ln_num hm.le
  obtain ⟨r, l1, l2⟩ := brOk_is know_brs.2
  rcases hpr with h | h
  · have hb := (took_br hm h l1 l2).1 (by rw [hK]; decide)
    simp only [far2, Term.eval, hln, op_gt, op_mov, op_add] at hb
    have := ite10 hb
    rw [edge_far W hm h hK rfl know_edges.2.1 rfl, rowsX, ite_eq_right (by omega)]; rfl
  · have e1 := edge_far W hm h hK rfl know_edges.2.2 (by decide)
    have hb := T.passed1 (i := m) (p := 2744) (q := 2739) hm.le h (by decide) know_text.2.2.2.1 (by decide) l1 l2 (by decide)
    simp only [far2, Term.eval, hln, op_gt, op_mov, op_add] at hb
    have := ite01 hb
    obtain ⟨m1, m2, m3, -⟩ := T.at_ (q := 2743) hm.le h (by decide) (know_text.2.2.2.1.trans (by decide)) (by decide)
    have h9 := S.sched2 t (m - (2744 - 2743)) m3 (hp.mono (by omega)) m2
    rw [show m - (2744 - 2743) + 1 = m by omega] at h9
    simp only [Term.eval, op_cvt] at e1
    have hl := rowsX_le (C := C) W.set (32 + ln t)
    rw [rowsX, ite_eq_left (by omega)] at hl ⊢
    rw [e1]; exact sum_word hl h9
end World
end Lachesis.MegaMoeEightGpus
