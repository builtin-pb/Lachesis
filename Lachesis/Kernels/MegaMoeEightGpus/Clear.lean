import Kernels.MegaMoeEightGpus.Loops
import Kernels.MegaMoeEightGpus.RanksIs

/-!
# The clearing of an expert's list

Warp `w` of block `c` clears the words that rank `E % 8` wrote for expert `E / 8`, `E = 4 c + w - 4` being below 384: each lane its own words 32 apart, one, two or three at first (1003), then four a round (1017), as far as the count says. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

theorem op_not (w x : Nat) : AluOp.apply (.not w) [x] = 2 ^ w - 1 - x % 2 ^ w := rfl
theorem op_neg (w x : Nat) (h : x < 2 ^ w) : AluOp.apply (.neg w) [x] = (2 ^ w - x) % 2 ^ w := by
  have h1 : AluOp.apply (.neg w) [x] = ofInt w (-(x : Int)) := rfl
  have hp : ((2 : Int) ^ w) = ((2 ^ w : Nat) : Int) := by push_cast; rfl
  rw [h1]; simp only [ofInt]; rw [hp, ← Int.add_emod_right, show -(x : Int) + ((2 ^ w : Nat) : Int) = ((2 ^ w - x : Nat) : Int) by omega]; norm_cast

/-- How many words the count says, at most the list's; how far the lane's last is from its first, and how many words it has. -/
def cntN (ρ : Valuation) : Nat := min (ρ 7948 % 2 ^ 32) 17280
def remN (ρ : Valuation) : Nat := max (cntN ρ) (ρ 2 + 32) - ρ 2 - 1
def leftN (ρ : Valuation) : Nat := remN ρ / 32 + 1
/-- The list that the thread's warp clears, and where that begins among all lists. -/
def listN (ρ : Valuation) : Nat := ρ 284 + 4 * ρ 3 - 4
def fromN (ρ : Valuation) : Nat := 17280 * (listN ρ % 8) + 138240 * (listN ρ / 8)

/-- What holds of a lane that clears: its warp has a list, and that has a word for it. -/
structure HasWord (ρ : Valuation) : Prop where
  l : ρ 2 < 32
  lt : ρ 2 < cntN ρ
  lo : 4 ≤ ρ 284 + 4 * ρ 3
  hi : ρ 284 + 4 * ρ 3 ≤ 387

theorem HasWord.move {ρ ρ' : Valuation} (h : HasWord ρ) (h2 : ρ' 2 = ρ 2) (h3 : ρ' 3 = ρ 3) (h4 : ρ' 284 = ρ 284) (h5 : ρ' 7948 = ρ 7948) : HasWord ρ' ∧ cntN ρ' = cntN ρ ∧ leftN ρ' = leftN ρ ∧ fromN ρ' = fromN ρ := by
  have e1 : cntN ρ' = cntN ρ := by unfold cntN; rw [h5]
  have e2 : leftN ρ' = leftN ρ := by unfold leftN remN; rw [e1, h2]
  have e3 : fromN ρ' = fromN ρ := by unfold fromN listN; rw [h3, h4]
  obtain ⟨a, b, c, e⟩ := h
  exact ⟨⟨by rw [h2]; exact a, by rw [h2, e1]; exact b, by rw [h3, h4]; exact c, by rw [h3, h4]; exact e⟩, e1, e2, e3⟩

theorem HasWord.left {ρ : Valuation} (h : HasWord ρ) : cntN ρ ≤ 17280 ∧ remN ρ ≤ 17279 ∧ cntN ρ ≤ ρ 2 + 32 * leftN ρ ∧ ρ 2 + 32 * leftN ρ < cntN ρ + 32 := by
  obtain ⟨a, b, -, -⟩ := h
  have hc : cntN ρ ≤ 17280 := min_le_right _ _
  unfold leftN remN; generalize cntN ρ = n at *
  refine ⟨hc, by omega, by omega, by omega⟩

/-! ## The text's terms of these -/

def clearCntT : Term := .binary (.min 32 false) (.unary (.cvt 32 64 false) (.var 7948)) (.lit 17280)
def clearRemT : Term := .binary (.add 32) (.binary (.max 32 false) clearCntT (.binary (.add 32) (.unary .mov (.var 2)) (.lit 32))) (.unary (.not 32) (.unary .mov (.var 2)))
def clearListT : Term := .binary (.add 32) (.binary (.add 32) (.var 284) (.binary (.shl 32) (.unary .mov (.var 3)) (.lit 2))) (.lit 4294967292)
def clearFromT (l : Term) : Term := .ternary (.madLo 32) (.binary (.and 32) clearListT (.lit 7)) (.lit 17280) (.ternary (.madLo 32) (.binary (.and 32) (.binary (.shr 32 false) clearListT (.lit 3)) (.lit 63)) (.lit 138240) l)
/-- `left % 4` as the text has it. -/
def clearOddT : Term := .binary (.and 32) (.binary (.add 32) (.binary (.shr 32 false) clearRemT (.lit 5)) (.lit 1)) (.lit 3)

theorem cnt_eval (ρ : Valuation) : clearCntT.eval ρ = cntN ρ := by
  simp only [clearCntT, Term.eval, op_min, op_cvt, cntN]; omega
theorem rem_eval {ρ : Valuation} (h : HasWord ρ) : clearRemT.eval ρ = remN ρ := by
  have h1 := h.left
  have h2 := h.l
  have e : clearRemT.eval ρ = (max (clearCntT.eval ρ % 2 ^ 32) ((ρ 2 + 32) % 2 ^ 32 % 2 ^ 32) + (2 ^ 32 - 1 - ρ 2 % 2 ^ 32)) % 2 ^ 32 := by
    simp only [clearRemT, Term.eval, op_max, op_add, op_mov, op_not]
  rw [e, cnt_eval]; unfold remN; generalize cntN ρ = n at *; omega
theorem list_eval {ρ : Valuation} (h : HasWord ρ) : clearListT.eval ρ = listN ρ ∧ listN ρ < 384 := by
  obtain ⟨-, -, a, b⟩ := h
  simp only [clearListT, Term.eval, op_add, op_mov, op_shl _ _ _ (show 2 ≤ 32 by decide) (show 2 < 2 ^ 32 by decide), listN]; omega
theorem and3 (x : Nat) : x &&& 3 = x % 4 := Nat.and_two_pow_sub_one_eq_mod x 2
theorem and7 (x : Nat) : x &&& 7 = x % 8 := Nat.and_two_pow_sub_one_eq_mod x 3
theorem and63 (x : Nat) : x &&& 63 = x % 64 := Nat.and_two_pow_sub_one_eq_mod x 6
theorem and96 (x : Nat) : (x &&& 96) % 2 ^ 32 = 32 * (x / 32 % 4) := by
  have h : ∀ y < 128, y &&& 96 = 32 * (y / 32) := by decide
  have e : x &&& 96 = x % 128 &&& 96 := by rw [show x % 128 = x &&& 127 from (Nat.and_two_pow_sub_one_eq_mod x 7).symm, Nat.and_assoc]; rfl
  rw [e, h _ (Nat.mod_lt _ (by decide))]; omega
theorem from_eval {ρ : Valuation} (h : HasWord ρ) {l : Term} (hl : l.eval ρ < 17280) : (clearFromT l).eval ρ = fromN ρ + l.eval ρ := by
  obtain ⟨h1, h2⟩ := list_eval h
  simp only [clearFromT, Term.eval, op_mad, op_and, h1, op_shr _ _ _ (show 3 ≤ 32 by decide) (show 3 < 2 ^ 32 by decide), and7, and63]
  unfold fromN
  generalize listN ρ = E at *
  generalize l.eval ρ = x at *
  rw [show E % 2 ^ 32 / 2 ^ 3 % 64 % 2 ^ 32 = E / 8 by omega, show E % 8 % 2 ^ 32 = E % 8 by omega]
  omega
theorem odd_eval {ρ : Valuation} (h : HasWord ρ) : clearOddT.eval ρ = leftN ρ % 4 := by
  have h1 := h.left
  simp only [clearOddT, Term.eval, op_add, op_and, rem_eval h, op_shr _ _ _ (show 5 ≤ 32 by decide) (show 5 < 2 ^ 32 by decide), and3, leftN]; omega

/-! ## The lines -/

/-- Where the lane is told that there is a word for it. -/
theorem clears_from {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (hpc : 985 < W.pc t i ∧ W.pc t i < 1003) : HasWord (W.ρ t i) := by
  have T := W.way t
  have hh : headOf (W.pc t i) = 972 := (by decide +kernel : ∀ p < 1003, 985 < p → headOf p = 972) _ hpc.2 hpc.1
  have hl : W.pc t i < len := by have : (6505 : Nat) = len := rfl; omega
  have far : ∀ {q} {c : Term}, q < W.pc t i → c.avoids (ans q 0) (ans 1003 0) = true → c.avoids (ans q 0) (ans (W.pc t i) 8) = true := fun h1 h3 => avoid_less h3 (by unfold ans; omega)
  have c1 := passed_br (q := 974) (r := 722) (z := 1042) (c := .binary (.setp .gt 32 false) clearListT (.lit 383)) hi rfl hl (by omega) (by omega) (by decide +kernel) (by decide +kernel) (far (by omega) (by decide)) (by decide)
  have c2 := passed_br (q := 985) (r := 734) (z := 1038) (c := .binary (.setp .ge 32 false) (.unary .mov (.var 2)) clearCntT) hi rfl hl (by omega) (by omega) (by decide +kernel) (by decide +kernel) (far (by omega) (by decide)) (by decide)
  have h2 : W.ρ t i 2 < 32 := by
    obtain ⟨-, -, h2⟩ := T.inv hi
    rw [h2 _ (by decide)]; change ((env k t).start.regs _).getD 0 < _; rw [W.set.initial t]; exact ln_lt t
  have h3 : W.ρ t i 3 < 148 := by
    obtain ⟨-, -, h2⟩ := T.inv hi
    rw [h2 _ (by decide)]; change ((env k t).start.regs _).getD 0 < _; rw [W.set.initial t]; exact W.set.cta t
  have h284 : W.ρ t i 284 < 16 := by rw [(fit hi hp (by omega)).1.base 284 rfl]; exact W.wp_lt t
  simp only [clearListT, Term.eval, op_mov, op_add, op_gt, op_ge, cnt_eval, op_shl _ _ _ (show 2 ≤ 32 by decide) (show 2 < 2 ^ 32 by decide)] at c1 c2
  have c1 := ite01 c1
  have c2 := ite01 c2
  have hc : cntN (W.ρ t i) ≤ 17280 := min_le_right _ _
  exact ⟨h2, by omega, by omega, by omega⟩

/-- The numbers of a thread that stay as they are. -/
theorem keep4 (W : World k C) {t : Thread k} {j : Nat} (hj : j < (W.runs t).length) (h : 982 ≤ W.pc t j) : W.ρ t (j + 1) 2 = W.ρ t j 2 ∧ W.ρ t (j + 1) 3 = W.ρ t j 3 ∧ W.ρ t (j + 1) 284 = W.ρ t j 284 ∧ W.ρ t (j + 1) 7948 = W.ρ t j 7948 :=
  ⟨keep_ans W hj (by decide) (.inl (by unfold ans; omega)), keep_ans W hj (by decide) (.inl (by unfold ans; omega)), keep_ans W hj (by decide) (.inl (by unfold ans; omega)), keep_ans W hj (by decide) (.inl (by unfold ans; omega))⟩

/-- **The lane's round** of the first loop, of the second, and between them. -/
def At1003 (ρ : Valuation) : Prop := HasWord ρ ∧ ∃ j < leftN ρ % 4, ρ 112288 = fromN ρ + ρ 2 + 32 * j ∧ ρ 112289 = 2 ^ 32 - leftN ρ % 4 + j
def At1010 (ρ : Valuation) : Prop := HasWord ρ ∧ ρ 112544 = ρ 2 + 32 * (leftN ρ % 4)
def At1017 (ρ : Valuation) : Prop := HasWord ρ ∧ ∃ j < leftN ρ / 4, ρ 112800 = ρ 2 + 32 * (leftN ρ % 4) + 128 * j + 64 ∧ ρ 112801 = fromN ρ + ρ 2 + 32 * (leftN ρ % 4) + 128 * j

/-- The numbers a round speaks of. -/
def roundVs : List Nat := [2, 3, 284, 7948, 112288, 112289, 112544, 112800, 112801]
theorem HasWord.same {ρ ρ' : Valuation} (h : HasWord ρ) (hv : ∀ v ∈ roundVs, ρ' v = ρ v) : HasWord ρ' ∧ cntN ρ' = cntN ρ ∧ leftN ρ' = leftN ρ ∧ fromN ρ' = fromN ρ := h.move (hv _ (by decide)) (hv _ (by decide)) (hv _ (by decide)) (hv _ (by decide))
theorem At1003.same {ρ ρ' : Valuation} (h : At1003 ρ) (hv : ∀ v ∈ roundVs, ρ' v = ρ v) : At1003 ρ' := by
  obtain ⟨a, b⟩ := h; obtain ⟨c, -, e, f⟩ := a.same hv
  refine ⟨c, ?_⟩; rw [e, f, hv 2 (by decide), hv 112288 (by decide), hv 112289 (by decide)]; exact b
theorem At1010.same {ρ ρ' : Valuation} (h : At1010 ρ) (hv : ∀ v ∈ roundVs, ρ' v = ρ v) : At1010 ρ' := by
  obtain ⟨a, b⟩ := h; obtain ⟨c, -, e, f⟩ := a.same hv
  refine ⟨c, ?_⟩; rw [e, hv 2 (by decide), hv 112544 (by decide)]; exact b
theorem At1017.same {ρ ρ' : Valuation} (h : At1017 ρ) (hv : ∀ v ∈ roundVs, ρ' v = ρ v) : At1017 ρ' := by
  obtain ⟨a, b⟩ := h; obtain ⟨c, -, e, f⟩ := a.same hv
  refine ⟨c, ?_⟩; rw [e, f, hv 2 (by decide), hv 112800 (by decide), hv 112801 (by decide)]; exact b
theorem head_same (W : World k C) {t : Thread k} {i q : Nat} (hi : i ≤ (W.runs t).length) (hl : W.pc t i < len) (h1 : headOf (W.pc t i) = q) (h2 : q < W.pc t i) (hq : 1003 ≤ q) : W.pc t (i - (W.pc t i - q)) = q ∧ ∀ v ∈ roundVs, W.ρ t i v = W.ρ t (i - (W.pc t i - q)) v := by
  obtain ⟨a, b⟩ := at_head W hi rfl hl h1 h2
  refine ⟨a, fun v hv => b v ?_⟩
  have : ∀ v ∈ roundVs, 100000 ≤ v ∨ v < 8124 := by decide
  exact (this v hv).imp_right fun h => lt_of_lt_of_le h (by unfold ans; omega)

theorem fromN_lt {ρ : Valuation} (h : HasWord ρ) : fromN ρ + 17280 ≤ 6635520 := by
  have := (list_eval h).2; unfold fromN; omega

theorem head1003 {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 1003) : At1003 (W.ρ t i) := by
  refine head_inv W (R := fun i => W.Past t i → At1003 (W.ρ t i)) (by decide) (by decide) (by decide +kernel) (fun j hj hq hpr ih hp => ?_) hi hpc hp
  have hpj := hp.mono (Nat.le_succ j)
  have hpr : W.pc t j = 1002 ∨ W.pc t j = 1009 := by
    have h : predT 1003 = [1002, 1009] := by decide +kernel
    rw [h] at hpr; simpa using hpr
  obtain ⟨k2, k3, k4, k5⟩ := keep4 W hj (by omega)
  rcases hpr with h | h
  · have hC := clears_from (W := W) (t := t) hj.le hpj (by omega)
    have hF := hC.left
    obtain ⟨g1, g2, g3, g4⟩ := hC.move k2 k3 k4 k5
    have e0 : W.ρ t (j + 1) 112288 = (clearFromT (.unary .mov (.var 2))).eval (W.ρ t j) := edge_far W hj h hq (edge_eq% 1002 1003) (v := 112288) (by find) (by decide)
    have e1 : W.ρ t (j + 1) 112289 = (Term.unary (.neg 32) clearOddT).eval (W.ρ t j) := edge_far W hj h hq (edge_eq% 1002 1003) (v := 112289) (by find) (by decide)
    have c := passed_br (q := 991) (r := 739) (z := 1010) (c := .binary (.setp .eq 32 false) (.binary (.and 32) clearRemT (.lit 96)) (.lit 96)) hj.le h (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    have hl := hC.l
    rw [from_eval hC (l := .unary .mov (.var 2)) (show (W.ρ t j 2 : Nat) < 17280 by omega)] at e0
    have e0 : W.ρ t (j + 1) 112288 = fromN (W.ρ t j) + W.ρ t j 2 := e0
    simp only [Term.eval, odd_eval hC] at e1
    rw [op_neg _ _ (by omega)] at e1
    simp only [Term.eval, op_eq, op_and, rem_eval hC, and96] at c
    have c := ite01 c
    have h0 : leftN (W.ρ t j) % 4 ≠ 0 := by unfold leftN; omega
    refine ⟨g1, 0, ?_, ?_, ?_⟩
    · rw [g3]; omega
    · rw [g4, e0, k2]; omega
    · rw [g3, e1]; omega
  · obtain ⟨m, st⟩ := head_same W (q := 1003) hj.le (by rw [h]; decide) (by rw [h]; decide +kernel) (by omega) le_rfl
    obtain ⟨hC, n, a1, a2, a3⟩ := (ih _ (Nat.sub_le ..) m (hpj.mono (Nat.sub_le ..))).same st
    have hF := hC.left
    have hf := fromN_lt hC
    obtain ⟨g1, g2, g3, g4⟩ := hC.move k2 k3 k4 k5
    have e0 := edge_far W hj h hq (edge_eq% 1009 1003) (v := 112288) (by find) (by decide)
    have e1 := edge_far W hj h hq (edge_eq% 1009 1003) (v := 112289) (by find) (by decide)
    have c := (took_br hj h (r := 752) (q := 1003) (c := .binary (.setp .ne 32 false) (.binary (.add 32) (.var 112289) (.lit 1)) (.lit 0)) (by decide +kernel) (by decide +kernel)).1 (by rw [hq]; decide)
    simp only [Term.eval, op_add, op_ne] at e0 e1 c
    have c := ite10 c
    have hl := hC.l
    refine ⟨g1, n + 1, ?_, ?_, ?_⟩
    · rw [g3]; omega
    · rw [g4, e0, k2, a2]; omega
    · rw [g3, e1, a3]; omega

theorem head1010 {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 1010) : At1010 (W.ρ t i) := by
  refine head_inv W (R := fun i => W.Past t i → At1010 (W.ρ t i)) (by decide) (by decide) (by decide +kernel) (fun j hj hq hpr _ hp => ?_) hi hpc hp
  have hpj := hp.mono (Nat.le_succ j)
  have hpr : W.pc t j = 991 ∨ W.pc t j = 1009 := by
    have h : predT 1010 = [991, 1009] := by decide +kernel
    rw [h] at hpr; simpa using hpr
  obtain ⟨k2, k3, k4, k5⟩ := keep4 W hj (by omega)
  rcases hpr with h | h
  · have hC := clears_from (W := W) (t := t) hj.le hpj (by omega)
    have hF := hC.left
    obtain ⟨g1, g2, g3, g4⟩ := hC.move k2 k3 k4 k5
    have e0 := edge_far W hj h hq (edge_eq% 991 1010) (v := 112544) (by find) (by decide)
    have c := (took_br hj h (r := 739) (q := 1010) (c := .binary (.setp .eq 32 false) (.binary (.and 32) clearRemT (.lit 96)) (.lit 96)) (by decide +kernel) (by decide +kernel)).1 (by rw [hq]; decide)
    simp only [Term.eval, op_eq, op_and, rem_eval hC, and96] at c
    have c := ite10 c
    simp only [Term.eval, op_mov] at e0
    have h0 : leftN (W.ρ t j) % 4 = 0 := by unfold leftN; omega
    exact ⟨g1, by rw [g3, h0, e0, k2, Nat.mul_zero, Nat.add_zero]⟩
  · obtain ⟨m, st⟩ := head_same W (q := 1003) hj.le (by rw [h]; decide) (by rw [h]; decide +kernel) (by omega) le_rfl
    obtain ⟨hC, -⟩ := (head1003 (i := j - (W.pc t j - 1003)) (by omega) (hpj.mono (Nat.sub_le ..)) m).same st
    have hF := hC.left
    obtain ⟨g1, g2, g3, g4⟩ := hC.move k2 k3 k4 k5
    have e0 : W.ρ t (j + 1) 112544 = (Term.binary (.add 32) (.unary .mov (.var 2)) (.binary (.and 32) (.binary (.shl 32) (.binary (.add 32) (.binary (.shr 32 false) clearRemT (.lit 5)) (.lit 1)) (.lit 5)) (.lit 96))).eval (W.ρ t j) := edge_far W hj h hq (edge_eq% 1009 1010) (v := 112544) (by find) (by decide)
    simp only [Term.eval, op_add, op_mov, op_and, rem_eval hC, op_shr _ _ _ (show 5 ≤ 32 by decide) (show 5 < 2 ^ 32 by decide), op_shl _ _ _ (show 5 ≤ 32 by decide) (show 5 < 2 ^ 32 by decide)] at e0
    have hl := hC.l
    have e2 : (remN (W.ρ t j) % 2 ^ 32 / 2 ^ 5 + 1) % 2 ^ 32 * 2 ^ 5 % 2 ^ 32 = 32 * leftN (W.ρ t j) := by unfold leftN; omega
    rw [e2, and96, Nat.mul_div_cancel_left _ (by decide)] at e0
    exact ⟨g1, by rw [g3, e0, k2]; omega⟩

theorem head1017 {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 1017) : At1017 (W.ρ t i) := by
  refine head_inv W (R := fun i => W.Past t i → At1017 (W.ρ t i)) (by decide) (by decide) (by decide +kernel) (fun j hj hq hpr ih hp => ?_) hi hpc hp
  have hpj := hp.mono (Nat.le_succ j)
  have hpr : W.pc t j = 1016 ∨ W.pc t j = 1037 := by
    have h : predT 1017 = [1016, 1037] := by decide +kernel
    rw [h] at hpr; simpa using hpr
  obtain ⟨k2, k3, k4, k5⟩ := keep4 W hj (by omega)
  rcases hpr with h | h
  · obtain ⟨m, st⟩ := head_same W (q := 1010) hj.le (by rw [h]; decide) (by rw [h]; decide +kernel) (by omega) (by decide)
    obtain ⟨hC, a1⟩ := (head1010 (i := j - (W.pc t j - 1010)) (by omega) (hpj.mono (Nat.sub_le ..)) m).same st
    have hF := hC.left
    obtain ⟨g1, g2, g3, g4⟩ := hC.move k2 k3 k4 k5
    have e0 := edge_far W hj h hq (edge_eq% 1016 1017) (v := 112800) (by find) (by decide)
    have e1 : W.ρ t (j + 1) 112801 = (clearFromT (.var 112544)).eval (W.ρ t j) := edge_far W hj h hq (edge_eq% 1016 1017) (v := 112801) (by find) (by decide)
    have c := passed_br (q := 1011) (r := 753) (z := 1038) (c := .binary (.setp .lt 32 false) clearRemT (.lit 96)) hj.le h (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    have hl := hC.l
    rw [from_eval hC (l := .var 112544) (show (W.ρ t j 112544 : Nat) < 17280 by rw [a1]; omega)] at e1
    have e1 : W.ρ t (j + 1) 112801 = fromN (W.ρ t j) + W.ρ t j 112544 := e1
    simp only [Term.eval, op_lt, rem_eval hC] at c
    have c := ite01 c
    simp only [Term.eval, op_add] at e0
    refine ⟨g1, 0, ?_, ?_, ?_⟩
    · rw [g3]; unfold leftN; omega
    · rw [g3, e0, k2, a1]; omega
    · rw [g3, g4, e1, k2, a1]; omega
  · obtain ⟨m, st⟩ := head_same W (q := 1017) hj.le (by rw [h]; decide) (by rw [h]; decide +kernel) (by omega) (by decide)
    obtain ⟨hC, n, a1, a2, a3⟩ := (ih _ (Nat.sub_le ..) m (hpj.mono (Nat.sub_le ..))).same st
    have hF := hC.left
    have hf := fromN_lt hC
    obtain ⟨g1, g2, g3, g4⟩ := hC.move k2 k3 k4 k5
    have e0 := edge_far W hj h hq (edge_eq% 1037 1017) (v := 112800) (by find) (by decide)
    have e1 := edge_far W hj h hq (edge_eq% 1037 1017) (v := 112801) (by find) (by decide)
    have c := (took_br hj h (r := 772) (q := 1017) (c := .binary (.setp .lt 32 false) (.binary (.add 32) (.var 112800) (.lit 64)) clearCntT) (by decide +kernel) (by decide +kernel)).1 (by rw [hq]; decide)
    simp only [Term.eval, op_mov, op_add, op_lt, cnt_eval] at e0 e1 c
    have c := ite10 c
    have hl := hC.l
    refine ⟨g1, n + 1, ?_, ?_, ?_⟩
    · rw [g3]; omega
    · rw [g3, e0, k2, a2]; omega
    · rw [g3, g4, e1, k2, a3]; omega

/-- The lines that clear a word of the list, and how far behind the counter each is. -/
def rowLs : List (Nat × Nat × Nat) := [(1005, 112288, 0), (1019, 112801, 0), (1023, 112801, 32), (1027, 112801, 64), (1031, 112801, 96)]
def listRowT (v o : Nat) : Term := .disp (.binary (.add 64) (.var 1036) (.binary (.mulWide 32 false) (bif Nat.beq o 0 then .var v else .binary (.add 32) (.var v) (.lit o)) (.lit 4))) 64 21140224
theorem rows_ok : (rowLs.all fun (p, v, o) => Nat.beq (headOf p) (bif Nat.beq v 112288 then 1003 else 1017) && (gtaps (line p).2).all fun x => Nat.beq x.2 4 && (rd (bankAt p) x.1).any fun t => sameT (strip t) (listRowT v o)) = true := by decide +kernel

/-- **The words of the lists that are cleared.** -/
theorem World.rows_at {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hc : W.pc t i ∈ rowLs.map (·.1)) {x : Src Nat × Nat} (hx : x ∈ gtaps (line (W.pc t i)).2) :
    x.2 = 4 ∧ ∃ e < 48, ∃ q < 8, ∃ s < 17280, (W.st t i).val (env k t) x.1 = some (C.buffer k.r k.r + At.slot e q s) := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  obtain ⟨⟨p, v, o⟩, hc, hpv⟩ := List.mem_map.1 hc
  have hpv : p = W.pc t i := hpv
  subst hpv
  have h := List.all_eq_true.1 rows_ok _ hc
  rw [Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨hh, h⟩ := h
  have h := List.all_eq_true.1 h x hx
  rw [Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨hn, h⟩ := h
  obtain ⟨tm, h1, h2⟩ := (Option.any_eq_true _ _).1 h
  have key : ∀ q ∈ rowLs, 1003 < q.1 ∧ q.1 < 1038 ∧ (q.2.1 = 112288 ∧ q.2.2 = 0 ∨ q.2.1 = 112801 ∧ 1017 < q.1 ∧ q.2.2 ≤ 96 ∧ q.2.2 % 32 = 0) := by decide
  obtain ⟨p1, p2, hv⟩ := key _ hc
  simp only at p1 p2 hv hh
  -- the word's place among all lists
  obtain ⟨hC, s, hs, e⟩ : HasWord (W.ρ t i) ∧ ∃ s < 17280, W.ρ t i v + o = fromN (W.ρ t i) + s := by
    rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, p3, h3, h4⟩
    · obtain ⟨m, st⟩ := head_same W (q := 1003) hi.le N.lt hh p1 le_rfl
      obtain ⟨hC, j, a1, a2, -⟩ := (head1003 (i := i - (W.pc t i - 1003)) (by omega) (hp.mono (Nat.sub_le ..)) m).same st
      have hF := hC.left
      exact ⟨hC, W.ρ t i 2 + 32 * j, by omega, by omega⟩
    · obtain ⟨m, st⟩ := head_same W (q := 1017) hi.le N.lt hh p3 (by decide)
      obtain ⟨hC, j, a1, -, a3⟩ := (head1017 (i := i - (W.pc t i - 1017)) (by omega) (hp.mono (Nat.sub_le ..)) m).same st
      have hF := hC.left
      exact ⟨hC, W.ρ t i 2 + 32 * (leftN (W.ρ t i) % 4) + 128 * j + o, by omega, by omega⟩
  have hE := (list_eval hC).2
  have hb := buf_at hi.le hp (by omega) (by change W.pc t i < 6503; omega)
  have h64 := (buf_room W W.set.gpu).2.1
  have hsz : At.size = 3699186432 := rfl
  have hf := fromN_lt hC
  refine ⟨hn, listN (W.ρ t i) / 8, by omega, listN (W.ρ t i) % 8, by omega, s, hs, ?_⟩
  rw [rd_ok N.win N.lt32 N.on.2 h1, ← strip_eval, sameT_eq h2, listRowT, show (21140224 : Int) = ((21140224 : Nat) : Int) from rfl, disp_eval]
  have ho : (bif Nat.beq o 0 then Term.var v else .binary (.add 32) (.var v) (.lit o)).eval (W.ρ t i) % 2 ^ 32 = fromN (W.ρ t i) + s := by
    rw [beq_dec, Bool.cond_eq_ite]
    split
    · rename_i h0; simp only [decide_eq_true_eq] at h0; subst h0; simp only [Term.eval]; omega
    · simp only [Term.eval, op_add]; omega
  simp only [Term.eval, op_add, op_wide32, hb, ho]
  unfold fromN at hf ho ⊢
  unfold At.slot
  generalize listN (W.ρ t i) = E at *
  generalize C.buffer k.r k.r = B at *
  exact congrArg some (by omega)
end Lachesis.MegaMoeEightGpus
