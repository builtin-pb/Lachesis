import Kernels.MegaMoeEightGpus.GateC
import Kernels.MegaMoeEightGpus.Params

/-!
# The numbers that a scheduler goes by

The rows of its rank, the experts' rows and blocks: so each claim goes by the right number of tickets (`goesA` to `goesD`), and the shared expert's second products always come behind the experts'. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Arith

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

/-- The blocks of rows of the shared expert. -/
def sharedBlks (k : Job) : Nat := blk k.rows
theorem shared_few (h : Setup k C) : Rows k.rows ∧ 5 ≤ sharedBlks k ∧ sharedBlks k ≤ 11 := by
  have := shared_blk h.host.rows
  exact ⟨h.host.rows, by unfold sharedBlks; omega⟩

theorem dom1109 : domOk 1109 [(1110, 1211), (2626, 3245)] = true := by decide +kernel
theorem dom3118 : domOk 3118 [(3119, 3215)] = true := by decide +kernel
theorem dom2627 : domOk 2627 [(2628, 2715)] = true := by decide +kernel
theorem dom2723 : domOk 2723 [(2724, 3245)] = true := by decide +kernel
theorem dom2745 : domOk 2745 [(2746, 3245)] = true := by decide +kernel
theorem dom2735 : domOk 2735 [(2736, 3245)] = true := by decide +kernel
theorem dom2757 : domOk 2757 [(2758, 3245)] = true := by decide +kernel

namespace World
/-- **A line's number stays**, where the text comes to it no more. -/
theorem since_ans {t : Thread k} {K x v : Nat} {l : List (Nat × Nat)} (ok : domOk K l = true) (hn : within l K = false) (hK : K < len) (hd : (Instr.dsts (line K).2)[0]? = some x) {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (hl : W.pc t i < tlen) (hin : within l (W.pc t i) = true)
    (h : ∀ j < (W.runs t).length, W.Past t (j + 1) → W.pc t j = K → (W.st t (j + 1)).regs x = some v) : W.ρ t i (ans K 0) = v := by
  have T := W.way t
  obtain ⟨j, j1, j2, j3⟩ := T.since_dom ok hi hin hl
  have hj : j < (W.runs t).length := by omega
  have j2 : W.pc t j = K := j2
  rw [show W.ρ t i (ans K 0) = W.ρ t (j + 1) (ans K 0) from T.hold_ans (K := K) (k := 0) (i := j + 1) (j := i) (by decide) hK (by omega) hi fun m h1 h2 h3 => by
    have := j3 m (by omega) (by omega)
    rw [h3, hn] at this; cases this]
  have g := T.gave hj (k := 0) (r := x) (by rw [show (W.st t j).pc = K from j2]; exact hd) (by decide)
  rw [show (W.st t j).pc = K from j2, h j hj (hp.mono (by omega)) j2] at g
  exact g

theorem rows_low (h : Setup k C) : k.rows < 2 ^ 32 := by have := h.host.rows; omega
/-- The rank's rows, as the scheduler has them. -/
theorem sched_rows {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (hin : within [(1110, 1211), (2626, 3245)] (W.pc t i) = true) (hl : W.pc t i < tlen) : W.ρ t i (ans 1109 0) = k.rows :=
  since_ans dom1109 (by decide) (by decide) (x := 825) (by decide +kernel) hi hp hl hin fun j hj hpj hpc => by
    rw [param p1109 hj (hpj j (Nat.lt_succ_self j)) (hpj.mono (Nat.le_succ j)) hpc]
    have := rows_low W.set
    unfold Job.rows at this
    simp only [Nat.field]
    norm_num
    unfold Job.rows; omega
theorem sched_rows2 {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (hin : within [(3119, 3215)] (W.pc t i) = true) (hl : W.pc t i < tlen) : W.ρ t i (ans 3118 0) = k.rows :=
  since_ans dom3118 (by decide) (by decide) (x := 2456) (by decide +kernel) hi hp hl hin fun j hj hpj hpc => by
    rw [param p3118 hj (hpj j (Nat.lt_succ_self j)) (hpj.mono (Nat.le_succ j)) hpc]
    have := rows_low W.set
    unfold Job.rows at this
    simp only [Nat.field]
    norm_num
    unfold Job.rows; omega

theorem last_text : brOk 2627 2715 (.binary (.setp .lt 32 false) (.binary (.add 32) (.var (ans 1109 0)) (.lit 4294966911)) (.lit 4294966720)) = true ∧ brOk 3121 3215 (.binary (.setp .gt 32 false) (.binary (.add 32) (.var (ans 3118 0)) (.lit 4294966911)) (.lit 4294966719)) = true := by decide +kernel
/-- **The loop that would give out the shared expert's second products before the experts' is never entered.** -/
theorem dead {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (hin : within [(2628, 2715)] (W.pc t i) = true) : False := by
  have hl : W.pc t i < tlen := by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at hin; unfold tlen; omega
  obtain ⟨j, j1, j2, j3⟩ := (W.way t).since_dom dom2627 hi hin hl
  have j2 : W.pc t j = 2627 := j2
  have hj : j < (W.runs t).length := by omega
  have h1 := j3 (j + 1) (by omega) (by omega)
  obtain ⟨r, l1, l2⟩ := brOk_is last_text.1
  have h2 := (took_br hj j2 l1 l2).2 fun h => by rw [show (W.st t (j + 1)).pc = 2715 from h] at h1; cases h1
  simp only [Term.eval, op_add, op_lt, sched_rows hj.le (hp.mono (by omega)) (by rw [j2]; decide) (by rw [j2]; decide)] at h2
  have h3 := (shared_last W.set.host.rows).1
  rw [Nat.mod_mod] at h2
  exact ite01 h2 h3
/-- Nor is the one behind them passed by. -/
theorem goes_last {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : W.pc t i = 3121) : W.pc t (i + 1) = 3122 := by
  by_contra hne
  obtain ⟨r, l1, l2⟩ := brOk_is last_text.2
  have h2 := (took_br hi h l1 l2).1 hne
  simp only [Term.eval, op_add, op_gt, sched_rows2 hi.le hp (by rw [h]; decide) (by rw [h]; decide)] at h2
  have h3 := (shared_last W.set.host.rows).2
  rw [Nat.mod_mod] at h2
  exact h3 (ite10 h2)
end World

theorem bit_lt {x y : Term} (ρ : Valuation) : (Term.binary (.setp .lt 32 false) x y).eval ρ ≤ 1 := by simp only [Term.eval, op_lt]; split <;> omega
theorem blkT8_num {ρ : Valuation} {n : Nat} (h : ρ (ans 1109 0) = n) (hn : n ≤ 98304) : blkT8.eval ρ = blk n := by
  simp only [blkT8, rowsT8, Term.eval, op_shr _ _ _ (show 7 ≤ 32 by decide) (show 7 < 2 ^ 32 by decide), op_hi 32, op_add, h]
  have h1 := blk_value (n := n) (by omega)
  rw [show 2863311531 % 2 ^ 32 = 2863311531 from rfl, Nat.mod_mod, ← h1]
  have : (n + 191) % 2 ^ 32 = n + 191 := by omega
  rw [this]; omega

theorem limS_num {two : Bool} {ρ : Valuation} {n : Nat} (h : ρ (ans 1109 0) = n) (hn : n ≤ 98304) : (limS two).eval ρ = Arith.lim (blk n) two := by
  simp only [limS, Term.eval, op_mul, blkT8_num h hn, lim_wide]
  have : blk n ≤ 513 := by unfold blk; omega
  rcases wide_is two with h | h <;> rw [h] <;> omega

variable {t : Thread k}
/-- **The shared expert's claims go by its rank's rows.** -/
theorem goesA : clA.Goes W t (Arith.lim (sharedBlks k) false) (2 * Arith.lim (sharedBlks k) false < 148) := fun j hj hp h1 h2 => by
  have h1 : 1131 ≤ W.pc t j := h1
  have h2 : W.pc t j < 1184 := h2
  have hr := sched_rows hj.le hp (by simp only [within, List.any_cons, Bool.or_eq_true, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; omega) (by unfold tlen; omega)
  obtain ⟨h3, -⟩ := shared_few W.set
  refine ⟨limS_num hr (by unfold Rows at h3; omega), ?_⟩
  have h4 := shared_steal h3
  change (Term.binary (.setp .lt 32 false) rowsT8 (.lit 1344)).eval _ ≠ 0 ↔ 2 * (12 * blk k.rows) < 148
  simp only [rowsT8, Term.eval, op_lt, op_add, hr, Nat.mod_mod]
  rw [← h4.1, show 1344 % 2 ^ 32 = 1344 from rfl]
  exact ⟨ite10, fun h => by rw [ite_eq_left h]; decide⟩
theorem goesD : clD.Goes W t (Arith.lim (sharedBlks k) true) (2 * Arith.lim (sharedBlks k) true < 148) := fun j hj hp h1 h2 => by
  have h1 : 3126 ≤ W.pc t j := h1
  have h2 : W.pc t j < 3188 := h2
  have hr := sched_rows hj.le hp (by simp only [within, List.any_cons, List.any_nil, Bool.or_eq_true, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; omega) (by unfold tlen; omega)
  have hr2 := sched_rows2 hj.le hp (by simp only [within, List.any_cons, List.any_nil, Bool.or_eq_true, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; omega) (by unfold tlen; omega)
  obtain ⟨h3, -⟩ := shared_few W.set
  refine ⟨limS_num hr (by unfold Rows at h3; omega), ?_⟩
  have h4 := shared_steal h3
  change (Term.binary (.setp .lt 32 false) (.binary (.add 32) (.var (ans 3118 0)) (.lit 191)) (.lit 1152)).eval _ ≠ 0 ↔ 2 * (14 * blk k.rows) < 148
  simp only [Term.eval, op_lt, op_add, hr2, Nat.mod_mod]
  rw [← h4.2.2.1, show 1152 % 2 ^ 32 = 1152 from rfl]
  exact ⟨ite10, fun h => by rw [ite_eq_left h]; decide⟩
theorem lim_low {two : Bool} {B : Nat} (h : B ≤ 559) : Arith.lim B two < 2 ^ 32 := by rw [lim_wide]; rcases wide_is two with h | h <;> rw [h] <;> omega
theorem fitA : clA.Fit W t (Arith.lim (sharedBlks k) false) (2 * Arith.lim (sharedBlks k) false < 148) := ⟨textA, saysA, goesA, lim_low (by have := (shared_few W.set).2; omega), fun _ => bit_lt _⟩
theorem fitD : clD.Fit W t (Arith.lim (sharedBlks k) true) (2 * Arith.lim (sharedBlks k) true < 148) := ⟨textD, saysD, goesD, lim_low (by have := (shared_few W.set).2; omega), fun _ => bit_lt _⟩
end Lachesis.MegaMoeEightGpus
