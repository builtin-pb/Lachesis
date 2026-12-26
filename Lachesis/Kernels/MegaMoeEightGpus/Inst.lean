import Kernels.MegaMoeEightGpus.Moves
import Kernels.MegaMoeEightGpus.Unit

/-!
# The word that instructs the matrix unit

A task's start (2094 … 2149) puts the task's rows, 16 at a time, into one of two words, one for the experts' matrices and one for the shared experts', and joins to it which kind of matrix it is. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

/-- Whether the task is of the experts, as the text asks. -/
def mineT : Term := .binary (.setp .lt 32 false) (.var 16908) (.lit 3)
/-- The word with this task's rows in it. -/
def withRowsT : Term := .binary (.or 16) (.binary (.and 16) (.binary (.shr 16 false) (.unary (.cvt 16 32 false) (.binary (.add 32) (.var 16972) (.lit 15))) (.lit 2)) (.lit 124)) (.binary (.and 16) (.ternary .selp (.var 129186) (.var 129184) mineT) (.lit 65409))
def minesT : Term := .ternary .selp withRowsT (.var 129186) mineT
def othersT : Term := .ternary .selp (.var 129184) withRowsT mineT
theorem inst_raw : raw 2149 = some (.ternary .selp (.binary (.pack 16) (.lit 640) minesT) (.binary (.pack 16) (.lit 0) othersT) mineT) := by decide +kernel
theorem inst_edges : ([1978, 2093, 2143].all fun p => decide ((129184, some othersT) ∈ edge p 2094) && decide ((129186, some minesT) ∈ edge p 2094) && othersT.avoids (ans p 0) (ans p 8) && minesT.avoids (ans p 0) (ans p 8)) = true := by decide +kernel
theorem inst_first : (129184, some (.lit 4272)) ∈ edge 1973 2094 ∧ (129186, some (.lit 4272)) ∈ edge 1973 2094 ∧ predT 2094 = [1973, 1978, 2093, 2143] ∧ headOf 2149 = 2094 ∧ headOf 2150 ≤ 2149 := by decide +kernel
theorem inst_dom : domOk 2149 [(1974, 2094), (2150, 2377)] = true ∧ domOk 2094 [(1974, 2094), (2095, 2377)] = true := by decide +kernel
theorem inst_line : Warp.succs 2149 (line 2149).1 (line 2149).2 = [2150] := by decide +kernel
theorem inst_own : ((List.range len).all fun q => !(ownBy q 129184 || ownBy q 129186) || Nat.beq q 2094) = true := by decide +kernel

/-- A word whose bits but the rows' are the instruction's. -/
def Blank (x : Nat) : Prop := (x &&& 65409) % 2 ^ 16 = 4224

theorem rows_word (h : Nat) {x : Nat} (hx : Blank x) : AluOp.apply (.or 16) [AluOp.apply (.and 16) [AluOp.apply (.shr 16 false) [h, 2], 124], AluOp.apply (.and 16) [x, 65409]] = (h % 2 ^ 16 / 4 &&& 124) ||| 4224 := by
  rw [op_shr _ _ _ (by decide) (by decide), op_and, op_and, op_or, hx]
  have h1 : h % 2 ^ 16 / 2 ^ 2 &&& 124 ≤ 124 := Nat.and_le_right
  change ((h % 2 ^ 16 / 2 ^ 2 &&& 124) % 2 ^ 16 ||| 4224) % 2 ^ 16 = (h % 2 ^ 16 / 2 ^ 2 &&& 124 ||| 4224)
  generalize h % 2 ^ 16 / 2 ^ 2 &&& 124 = a at h1 ⊢
  exact (by decide : ∀ a < 125, (a % 2 ^ 16 ||| 4224) % 2 ^ 16 = (a ||| 4224)) a (by omega)
theorem rows_blank (h : Nat) : Blank ((h % 2 ^ 16 / 4 &&& 124) ||| 4224) := by
  rw [show h % 2 ^ 16 / 4 &&& 124 = h % 2 ^ 16 / 4 % 128 &&& 124 by rw [show ∀ y, y % 128 = y &&& 127 from fun y => (Nat.and_two_pow_sub_one_eq_mod y 7).symm, Nat.and_assoc]; rfl]
  exact (by decide +kernel : ∀ a < 128, ((a &&& 124 ||| 4224) &&& 65409) % 2 ^ 16 = 4224) _ (Nat.mod_lt _ (by decide))

theorem with_rows {ρ : Valuation} (h4 : Blank (ρ 129184)) (h6 : Blank (ρ 129186)) : withRowsT.eval ρ = (((ρ 16972 + 15) % 2 ^ 32 % 2 ^ 16 % 2 ^ 16 / 4 &&& 124) ||| 4224) := by
  simp only [withRowsT, Term.eval, op_add]
  have h : Blank (AluOp.apply .selp [ρ 129186, ρ 129184, mineT.eval ρ]) := by rw [op_sel]; split <;> assumption
  rw [rows_word _ h, op_cvt, show ∀ x, x % 2 ^ 32 % 2 ^ 32 = x % 2 ^ 32 from fun x => by omega]

theorem pre2094 {p : Nat} (h : p ∈ predT 2094) : p = 1973 ∨ p ∈ [1978, 2093, 2143] := by rw [inst_first.2.2.1] at h; simpa using h

/-- Since the last start of a task, the two words are as they were there. -/
theorem since2094 {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (hp : within [(1974, 2094), (2095, 2377)] (W.pc t i) = true) (hl : W.pc t i < tlen) : ∃ j < i, W.pc t j = 2094 ∧ W.ρ t i 129184 = W.ρ t j 129184 ∧ W.ρ t i 129186 = W.ρ t j 129186 := by
  have T := W.way t
  obtain ⟨j, h1, h2, h3⟩ := T.since_dom inst_dom.2 hi hp hl
  have own : ∀ v, v = 129184 ∨ v = 129186 → ∀ q < len, ownBy q v = true → q = 2094 := fun v hv q hq h => by
    have := List.all_eq_true.1 inst_own q (List.mem_range.2 hq)
    rcases hv with rfl | rfl <;> simpa [h] using this
  have hne : ∀ m, j < m → m ≤ i → (W.st t m).pc ≠ 2094 := fun m a b h => by have := h3 m a b; rw [h] at this; revert this; decide
  exact ⟨j, h1, h2, T.hold (own _ (.inl rfl)) (by decide) h1.le hi hne, T.hold (own _ (.inr rfl)) (by decide) h1.le hi hne⟩

/-- Both words have the instruction's bits whenever a task starts. -/
theorem blanks {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.pc t i = 2094) : Blank (W.ρ t i 129184) ∧ Blank (W.ρ t i 129186) := by
  refine head_inv W (R := fun i => Blank (W.ρ t i 129184) ∧ Blank (W.ρ t i 129186)) (by decide) (by decide) (by decide +kernel) (fun j hj hq hpr ih => ?_) hi hp
  rcases pre2094 hpr with h | h
  · rw [edge_far W hj h hq rfl inst_first.1 rfl, edge_far W hj h hq rfl inst_first.2.1 rfl]
    exact (show Blank 4272 ∧ Blank 4272 from ⟨rfl, rfl⟩)
  · have e := List.all_eq_true.1 inst_edges _ h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at e
    obtain ⟨⟨⟨e1, e2⟩, e3⟩, e4⟩ := e
    obtain ⟨m, h1, h2, h3, h4⟩ := since2094 (W := W) (t := t) hj.le ((by decide : ∀ p ∈ [1978, 2093, 2143], within [(1974, 2094), (2095, 2377)] p = true) _ h) ((by decide : ∀ p ∈ [1978, 2093, 2143], p < tlen) _ h)
    obtain ⟨b4, b6⟩ := ih m h1.le h2
    rw [← h3] at b4; rw [← h4] at b6
    rw [edge_far W hj rfl hq rfl e1 e3, edge_far W hj rfl hq rfl e2 e4]
    simp only [othersT, minesT, Term.eval, op_sel, with_rows b4 b6]
    constructor <;> split <;> first | assumption | exact rows_blank _

/-- What the word is, by the task's height. -/
theorem inst_vals : ∀ h < 193, 1 ≤ h → ∀ e ∈ [640, 0], AluOp.apply (.pack 16) [e, ((h + 15) % 2 ^ 32 % 2 ^ 16 % 2 ^ 16 / 4 &&& 124) ||| 4224] ∈ instVals := by decide +kernel

/-- **The instruction word**, wherever the unit is instructed: the task's rows and the matrix's kind. -/
theorem inst_at {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : within [(1974, 2094), (2150, 2377)] (W.pc t i) = true) (hh : 1 ≤ W.ρ t i 16972 ∧ W.ρ t i 16972 ≤ 192) : W.ρ t i 17292 ∈ instVals := by
  have T := W.way t
  have hl : W.pc t i < tlen := by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at hp; have : tlen = 6503 := rfl; omega
  obtain ⟨j, h1, h2, h3⟩ := T.since_dom inst_dom.1 hi.le hp hl
  have hj : j < (W.runs t).length := by omega
  have far : ∀ m, j ≤ m → m < i → (W.st t m).pc ≠ 2109 := fun m a b h => by
    rcases Nat.eq_or_lt_of_le a with rfl | a
    · rw [show (W.st t j).pc = 2149 from h2] at h; cases h
    · have := h3 m a b.le; rw [h] at this; revert this; decide
  have e1 : W.ρ t i 16972 = W.ρ t j 16972 := T.hold_ans (K := 2109) (k := 0) (by decide) (by decide) h1.le hi.le far
  have e2 : W.ρ t i 17292 = W.ρ t (j + 1) 17292 := T.hold_ans (K := 2149) (k := 0) (by decide) (by decide) h1 hi.le fun m a b h => by
    have := h3 m (by omega) b.le; rw [h] at this; revert this; decide
  have N := (W.way t).nx hj
  have hpc : W.pc t (j + 1) = 2150 := by
    rcases T.goes hj with h | ⟨h, -⟩
    · have := T.pc_in (i := j + 1) (by omega); omega
    · rw [show (W.st t j).pc = 2149 from h2, inst_line] at h; exact List.mem_singleton.1 h
  have e3 : W.ρ t (j + 1) 17292 = (Term.ternary .selp (.binary (.pack 16) (.lit 640) minesT) (.binary (.pack 16) (.lit 0) othersT) mineT).eval (W.ρ t (j + 1)) :=
    T.gave_raw (q := 2149) (i := j + 1) (by omega) hpc (by decide) inst_first.2.2.2.2 (by decide) inst_raw (by decide)
  have e4 := T.still' (i := j + 1) (q := 2149) (t := .ternary .selp (.binary (.pack 16) (.lit 640) minesT) (.binary (.pack 16) (.lit 0) othersT) mineT) (by omega) hpc (by decide) inst_first.2.2.2.2 (by decide) (by decide)
  rw [show j + 1 - (2150 - 2149) = j by omega] at e4
  have h2 : W.pc t j = 2149 := h2
  obtain ⟨m, m1, m2, m3, m4⟩ := since2094 (W := W) (t := t) hj.le (by rw [h2]; decide) (h2.symm ▸ (by decide : 2149 < tlen))
  obtain ⟨b4, b6⟩ := blanks (W := W) (t := t) (i := m) (by omega) m2
  rw [← m3] at b4; rw [← m4] at b6
  rw [e1] at hh
  rw [e2, e3]; refine Eq.mp (congrArg (· ∈ instVals) e4.symm) ?_
  simp only [othersT, minesT, Term.eval, op_sel, with_rows b4 b6]
  split
  · exact inst_vals _ (by omega) hh.1 _ (by decide)
  · exact inst_vals _ (by omega) hh.1 _ (by decide)
end Lachesis.MegaMoeEightGpus
