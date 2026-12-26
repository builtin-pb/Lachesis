import Kernels.MegaMoe.Clear

/-! # Where the clearing of an expert's table is, at each of its blocks -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

theorem ite01 {p : Prop} {_ : Decidable p} (h : (if p then 1 else 0) = 0) : ¬p := fun hp => by rw [ite_eq_left hp] at h; cases h
theorem and8T {ρ : Valuation} (hC : Clears ρ) : (left (ρ 8260) (ρ 2) &&& 7) % 2 ^ 32 = left (ρ 8260) (ρ 2) % 8 := by
  have hF := left_le hC.l hC.lt
  rw [and7]; exact Nat.mod_eq_of_lt (by omega)
theorem and4T {ρ : Valuation} (hC : Clears ρ) : (left (ρ 8260) (ρ 2) &&& 3) % 2 ^ 32 = left (ρ 8260) (ρ 2) % 4 := by
  have hF := left_le hC.l hC.lt
  rw [and3]; exact Nat.mod_eq_of_lt (by omega)
theorem and2T {ρ : Valuation} (hC : Clears ρ) : (left (ρ 8260) (ρ 2) &&& 1) % 2 ^ 32 = left (ρ 8260) (ρ 2) % 2 := by
  have hF := left_le hC.l hC.lt
  rw [and1]; exact Nat.mod_eq_of_lt (by omega)
theorem not1 (x : Nat) : AluOp.apply (.not 1) [x] = 2 ^ 1 - 1 - x % 2 ^ 1 := rfl
theorem short_eval {ρ : Valuation} (hC : Clears ρ) (h : (max (min (ρ 8260 % 2 ^ 64 % 2 ^ 32 % 2 ^ 32) (17280 % 2 ^ 32) % 2 ^ 32) ((ρ 2 + 32) % 2 ^ 32 % 2 ^ 32) + (2 ^ 32 - 1 - ρ 2 % 2 ^ 32)) % 2 ^ 32 % 2 ^ 32 < 224 % 2 ^ 32) : left (ρ 8260) (ρ 2) < 8 := by
  have := hC.l; have := hC.lt; rw [left_def]; omega

theorem half_lt {F : Nat} (h : F % 8 % 2 ^ 32 < 4 % 2 ^ 32) : F % 8 < 4 := by omega
theorem half_ge {F : Nat} (h : ¬F % 8 % 2 ^ 32 < 4 % 2 ^ 32) : 4 ≤ F % 8 := by omega
theorem rest_ne {F m : Nat} (hm : F % m < 2 ^ 32) (h : ¬F % m % 2 ^ 32 = 0 % 2 ^ 32) : F % m ≠ 0 := by rw [Nat.mod_eq_of_lt hm, Nat.zero_mod] at h; exact h
theorem rest_one {F : Nat} (h : F % 4 % 2 ^ 32 = 1 % 2 ^ 32) : F % 4 = 1 := by omega
theorem rest_two {F : Nat} (h : ¬F % 4 % 2 ^ 32 = 1 % 2 ^ 32) : F % 4 ≠ 1 := by omega

theorem odd_of {F : Nat} {_ : Decidable (F % 2 % 2 ^ 32 ≠ 0 % 2 ^ 32)} (h : 2 ^ 1 - 1 - (if F % 2 % 2 ^ 32 ≠ 0 % 2 ^ 32 then 1 else 0) % 2 ^ 1 = 0) : F % 2 ≠ 0 := by
  intro h0; rw [ite_eq_right (by rw [h0]; simp)] at h; simp at h

theorem head1080 {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 1080) : At1080 (W.ρ t i) := by
  refine head_inv W (R := fun i => W.Past t i → At1080 (W.ρ t i)) (by decide) (by decide) (by decide +kernel) (fun j hj hq hpr _ hp => ?_) hi hpc hp
  have hpj := hp.mono (Nat.le_succ j)
  have hpr : W.pc t j = 1034 ∨ W.pc t j = 1079 := by
    have h : predT 1080 = [1034, 1079] := by decide +kernel
    rw [h] at hpr; simpa using hpr
  obtain ⟨k2, k3, k4, k5⟩ := keep4 W hj (by omega)
  rcases hpr with h | h
  · have hC := clears_from hj.le hpj (by omega)
    have e := edge_far W hj h hq (edge_eq% 1034 1080) (v := 115872) (by find) (by decide)
    have c := (took_br hj h (r := 773) (q := 1080) (c := (.binary (.setp .lt 32 false) (.binary (.add 32) (.binary (.max 32 false) (.binary (.min 32 false) (.unary (.cvt 32 64 false) (.var 8260)) (.lit 17280)) (.binary (.add 32) (.unary .mov (.var 2)) (.lit 32))) (.unary (.not 32) (.unary .mov (.var 2)))) (.lit 224))) (by decide +kernel) (by decide +kernel)).1 (by rw [hq]; decide)
    simp only [Term.eval, op_mov, op_add, op_lt, op_max, op_min, op_cvt, op_not] at c e
    exact At1080.short hC k2 k3 k4 k5 e (short_eval hC (ite10 c))
  · obtain ⟨m, st⟩ := at_head W (q := 1040) hj.le h (by decide) (by decide +kernel) (by decide)
    obtain ⟨n, hA⟩ := loop1040 (i := j - (1079 - 1040)) (by omega) (hpj.mono (Nat.sub_le ..)) m
    have hA := hA.move fun v hv => st v (hv.imp_right fun h => lt_of_lt_of_le h (by decide))
    have e := edge_far W hj h hq (edge_eq% 1079 1080) (v := 115872) (by find) (by decide)
    have c := passed_br (q := 1076) (r := 803) (z := 1040) (c := (.binary (.setp .ne 32 false) (.binary (.add 32) (.var 115618) (.lit 8)) (.lit 0))) hj.le h (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    have c' := (took_br hj h (r := 804) (q := 1121) (c := (.binary (.setp .eq 32 false) (.binary (.and 32) (.binary (.add 32) (.binary (.shr 32 false) (.binary (.add 32) (.binary (.max 32 false) (.binary (.min 32 false) (.unary (.cvt 32 64 false) (.var 8260)) (.lit 17280)) (.binary (.add 32) (.unary .mov (.var 2)) (.lit 32))) (.unary (.not 32) (.unary .mov (.var 2)))) (.lit 5)) (.lit 1)) (.lit 7)) (.lit 0))) (by decide +kernel) (by decide +kernel)).2 (by rw [hq]; decide)
    have c' : (Term.binary (.setp .eq 32 false) (.binary (.and 32) cntT (.lit 7)) (.lit 0)).eval (W.ρ t j) = 0 := c'
    have ec := cnt_eval hA.1.l hA.1.lt
    simp only [Term.eval, op_add, op_ne] at c e
    simp only [Term.eval, op_and, op_eq, ec, and8T hA.1] at c'
    have c := not_not.1 (ite01 c)
    rw [Nat.zero_mod, Nat.mod_mod] at c
    exact At1080.done hA k2 k3 k4 k5 e c (rest_ne (lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide)) (ite01 c'))
theorem head1102 {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 1102) : At1102 (W.ρ t i) := by
  refine head_inv W (R := fun i => W.Past t i → At1102 (W.ρ t i)) (by decide) (by decide) (by decide +kernel) (fun j hj hq hpr _ hp => ?_) hi hpc hp
  have hpj := hp.mono (Nat.le_succ j)
  have hpr : W.pc t j = 1082 ∨ W.pc t j = 1101 := by
    have h : predT 1102 = [1082, 1101] := by decide +kernel
    rw [h] at hpr; simpa using hpr
  obtain ⟨k2, k3, k4, k5⟩ := keep4 W hj (by omega)
  rcases hpr with h | h
  · obtain ⟨m, st⟩ := at_head W (q := 1080) hj.le h (by decide) (by decide +kernel) (by decide)
    have hA := (head1080 (i := j - (1082 - 1080)) (by omega) (hpj.mono (Nat.sub_le ..)) m).same fun v hv => st v (hv.imp_right fun h => lt_of_lt_of_le h (by decide))
    have e := edge_far W hj h hq (edge_eq% 1082 1102) (v := 116128) (by find) (by decide)
    have c := (took_br hj h (r := 806) (q := 1102) (c := (.binary (.setp .lt 32 false) (.binary (.and 32) (.binary (.add 32) (.binary (.shr 32 false) (.binary (.add 32) (.binary (.max 32 false) (.binary (.min 32 false) (.unary (.cvt 32 64 false) (.var 8260)) (.lit 17280)) (.binary (.add 32) (.unary .mov (.var 2)) (.lit 32))) (.unary (.not 32) (.unary .mov (.var 2)))) (.lit 5)) (.lit 1)) (.lit 7)) (.lit 4))) (by decide +kernel) (by decide +kernel)).1 (by rw [hq]; decide)
    have c : (Term.binary (.setp .lt 32 false) (.binary (.and 32) cntT (.lit 7)) (.lit 4)).eval (W.ρ t j) ≠ 0 := c
    have ec := cnt_eval hA.1.l hA.1.lt
    simp only [Term.eval, op_and, op_lt, ec, and8T hA.1] at c
    exact At1102.of hA k2 k3 k4 k5 (.inl ⟨half_lt (ite10 c), e⟩)
  · obtain ⟨m, st⟩ := at_head W (q := 1080) hj.le h (by decide) (by decide +kernel) (by decide)
    have hA := (head1080 (i := j - (1101 - 1080)) (by omega) (hpj.mono (Nat.sub_le ..)) m).same fun v hv => st v (hv.imp_right fun h => lt_of_lt_of_le h (by decide))
    have e := edge_far W hj h hq (edge_eq% 1101 1102) (v := 116128) (by find) (by decide)
    have c := passed_br (q := 1082) (r := 806) (z := 1102) (c := (.binary (.setp .lt 32 false) (.binary (.and 32) (.binary (.add 32) (.binary (.shr 32 false) (.binary (.add 32) (.binary (.max 32 false) (.binary (.min 32 false) (.unary (.cvt 32 64 false) (.var 8260)) (.lit 17280)) (.binary (.add 32) (.unary .mov (.var 2)) (.lit 32))) (.unary (.not 32) (.unary .mov (.var 2)))) (.lit 5)) (.lit 1)) (.lit 7)) (.lit 4))) hj.le h (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    have c : (Term.binary (.setp .lt 32 false) (.binary (.and 32) cntT (.lit 7)) (.lit 4)).eval (W.ρ t j) = 0 := c
    have c' := (took_br hj h (r := 819) (q := 1121) (c := (.binary (.setp .eq 32 false) (.binary (.and 32) (.binary (.add 32) (.binary (.shr 32 false) (.binary (.add 32) (.binary (.max 32 false) (.binary (.min 32 false) (.unary (.cvt 32 64 false) (.var 8260)) (.lit 17280)) (.binary (.add 32) (.unary .mov (.var 2)) (.lit 32))) (.unary (.not 32) (.unary .mov (.var 2)))) (.lit 5)) (.lit 1)) (.lit 3)) (.lit 0))) (by decide +kernel) (by decide +kernel)).2 (by rw [hq]; decide)
    have c' : (Term.binary (.setp .eq 32 false) (.binary (.and 32) cntT (.lit 3)) (.lit 0)).eval (W.ρ t j) = 0 := c'
    have ec := cnt_eval hA.1.l hA.1.lt
    simp only [Term.eval, op_add] at e
    simp only [Term.eval, op_and, op_lt, ec, and8T hA.1] at c
    simp only [Term.eval, op_and, op_eq, ec, and4T hA.1] at c'
    exact At1102.of hA k2 k3 k4 k5 (.inr ⟨half_ge (ite01 c), rest_ne (lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide)) (ite01 c'), e⟩)
theorem head1117 {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 1117) : At1117 (W.ρ t i) := by
  refine head_inv W (R := fun i => W.Past t i → At1117 (W.ρ t i)) (by decide) (by decide) (by decide +kernel) (fun j hj hq hpr _ hp => ?_) hi hpc hp
  have hpj := hp.mono (Nat.le_succ j)
  have hpr : W.pc t j = 1103 ∨ W.pc t j = 1116 := by
    have h : predT 1117 = [1103, 1116] := by decide +kernel
    rw [h] at hpr; simpa using hpr
  obtain ⟨k2, k3, k4, k5⟩ := keep4 W hj (by omega)
  rcases hpr with h | h
  · obtain ⟨m, st⟩ := at_head W (q := 1102) hj.le h (by decide) (by decide +kernel) (by decide)
    have hA := (head1102 (i := j - (1103 - 1102)) (by omega) (hpj.mono (Nat.sub_le ..)) m).same fun v hv => st v (hv.imp_right fun h => lt_of_lt_of_le h (by decide))
    have e := edge_far W hj h hq (edge_eq% 1103 1117) (v := 116384) (by find) (by decide)
    have c := (took_br hj h (r := 820) (q := 1117) (c := (.binary (.setp .eq 32 false) (.binary (.and 32) (.binary (.add 32) (.binary (.shr 32 false) (.binary (.add 32) (.binary (.max 32 false) (.binary (.min 32 false) (.unary (.cvt 32 64 false) (.var 8260)) (.lit 17280)) (.binary (.add 32) (.unary .mov (.var 2)) (.lit 32))) (.unary (.not 32) (.unary .mov (.var 2)))) (.lit 5)) (.lit 1)) (.lit 3)) (.lit 1))) (by decide +kernel) (by decide +kernel)).1 (by rw [hq]; decide)
    have c : (Term.binary (.setp .eq 32 false) (.binary (.and 32) cntT (.lit 3)) (.lit 1)).eval (W.ρ t j) ≠ 0 := c
    have ec := cnt_eval hA.1.l hA.1.lt
    simp only [Term.eval, op_and, op_eq, ec, and4T hA.1] at c
    exact At1117.of hA k2 k3 k4 k5 (.inl ⟨rest_one (ite10 c), e⟩)
  · obtain ⟨m, st⟩ := at_head W (q := 1102) hj.le h (by decide) (by decide +kernel) (by decide)
    have hA := (head1102 (i := j - (1116 - 1102)) (by omega) (hpj.mono (Nat.sub_le ..)) m).same fun v hv => st v (hv.imp_right fun h => lt_of_lt_of_le h (by decide))
    have e := edge_far W hj h hq (edge_eq% 1116 1117) (v := 116384) (by find) (by decide)
    have c := passed_br (q := 1103) (r := 820) (z := 1117) (c := (.binary (.setp .eq 32 false) (.binary (.and 32) (.binary (.add 32) (.binary (.shr 32 false) (.binary (.add 32) (.binary (.max 32 false) (.binary (.min 32 false) (.unary (.cvt 32 64 false) (.var 8260)) (.lit 17280)) (.binary (.add 32) (.unary .mov (.var 2)) (.lit 32))) (.unary (.not 32) (.unary .mov (.var 2)))) (.lit 5)) (.lit 1)) (.lit 3)) (.lit 1))) hj.le h (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    have c : (Term.binary (.setp .eq 32 false) (.binary (.and 32) cntT (.lit 3)) (.lit 1)).eval (W.ρ t j) = 0 := c
    have c' := (took_br hj h (r := 829) (q := 1121) (c := (.unary (.not 1) (.binary (.setp .ne 32 false) (.binary (.and 32) (.binary (.add 32) (.binary (.shr 32 false) (.binary (.add 32) (.binary (.max 32 false) (.binary (.min 32 false) (.unary (.cvt 32 64 false) (.var 8260)) (.lit 17280)) (.binary (.add 32) (.unary .mov (.var 2)) (.lit 32))) (.unary (.not 32) (.unary .mov (.var 2)))) (.lit 5)) (.lit 1)) (.lit 1)) (.lit 0)))) (by decide +kernel) (by decide +kernel)).2 (by rw [hq]; decide)
    have c' : (Term.unary (.not 1) (.binary (.setp .ne 32 false) (.binary (.and 32) cntT (.lit 1)) (.lit 0))).eval (W.ρ t j) = 0 := c'
    have ec := cnt_eval hA.1.l hA.1.lt
    simp only [Term.eval, op_add] at e
    simp only [Term.eval, op_and, op_eq, ec, and4T hA.1] at c
    simp only [Term.eval, not1, op_and, op_ne, ec, and2T hA.1] at c'
    exact At1117.of hA k2 k3 k4 k5 (.inr ⟨rest_two (ite01 c), odd_of c', e⟩)

/-- The thread's expert, of the 16. -/
def expT : Term := .binary (.add 32) (.binary (.add 32) (.binary (.shl 32) (.var 3) (.lit 2)) (.var 284)) (.lit 4294967292)
theorem exp_from {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (hpc : 1015 < W.pc t i ∧ W.pc t i < 1040) : 4 ≤ 4 * W.ρ t i 3 + W.ρ t i 284 ∧ 4 * W.ρ t i 3 + W.ρ t i 284 ≤ 19 := by
  have hf := (fit hi hp (by omega)).1
  have hl : W.pc t i < len := by unfold len; omega
  have hh : headOf (W.pc t i) = 1013 := (by decide +kernel : ∀ p < 1040, 1015 < p → headOf p = 1013) _ hpc.2 hpc.1
  have c1 := passed_br (q := 1015) (r := 755) (z := 1125) (c := (.binary (.setp .gt 32 false) (.binary (.add 32) (.binary (.add 32) (.binary (.shl 32) (.unary .mov (.var 3)) (.lit 2)) (.var 284)) (.lit 4294967292)) (.lit 15))) hi rfl hl (by omega) (by omega) (by decide +kernel) (by decide +kernel) (avoid_less (hi' := ans 1040 0) (by decide) (by unfold ans; omega)) (by decide)
  have h3 : W.ρ t i 3 < 148 := by
    rw [((W.tape t).inv hi).2.2 3 (by decide)]
    change ((env k d t).start.regs 3).getD 0 < 148
    rw [W.set.initial t]; exact W.set.cta t
  have h284 : W.ρ t i 284 < 16 := by rw [hf.base 284 rfl]; exact W.wp_lt t
  simp only [Term.eval, op_mov, op_add, op_gt, op_shl _ _ _ (show 2 ≤ 32 by decide) (show 2 < 2 ^ 32 by decide)] at c1
  have c1 := ite01 c1
  constructor <;> omega

theorem head1121 {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 1121) : 4 ≤ 4 * W.ρ t i 3 + W.ρ t i 284 ∧ 4 * W.ρ t i 3 + W.ρ t i 284 ≤ 19 := by
  refine head_inv W (R := fun i => W.Past t i → 4 ≤ 4 * W.ρ t i 3 + W.ρ t i 284 ∧ 4 * W.ρ t i 3 + W.ρ t i 284 ≤ 19) (by decide) (by decide) (by decide +kernel) (fun j hj hq hpr _ hp => ?_) hi hpc hp
  have hpj := hp.mono (Nat.le_succ j)
  have hpr : W.pc t j = 1024 ∨ W.pc t j = 1079 ∨ W.pc t j = 1101 ∨ W.pc t j = 1116 ∨ W.pc t j = 1120 := by
    have h : predT 1121 = [1024, 1079, 1101, 1116, 1120] := by decide +kernel
    rw [h] at hpr; simpa using hpr
  obtain ⟨k2, k3, k4, k5⟩ := keep4 W hj (by omega)
  rw [k3, k4]
  have low : ∀ {q} {v}, (1040 ≤ q ∧ v < 8420) → 100000 ≤ v ∨ v < ans q 0 := fun h => .inr (by unfold ans; omega)
  rcases hpr with h | h | h | h | h
  · exact exp_from hj.le hpj (by omega)
  · obtain ⟨m, st⟩ := at_head W (q := 1040) hj.le h (by decide) (by decide +kernel) (by decide)
    obtain ⟨n, hA, -⟩ := loop1040 (i := j - (1079 - 1040)) (by omega) (hpj.mono (Nat.sub_le ..)) m
    rw [st 3 (low ⟨by decide, by decide⟩), st 284 (low ⟨by decide, by decide⟩)]; exact ⟨hA.lo, hA.hi⟩
  · obtain ⟨m, st⟩ := at_head W (q := 1080) hj.le h (by decide) (by decide +kernel) (by decide)
    have hA := (head1080 (i := j - (1101 - 1080)) (by omega) (hpj.mono (Nat.sub_le ..)) m).1
    rw [st 3 (low ⟨by decide, by decide⟩), st 284 (low ⟨by decide, by decide⟩)]; exact ⟨hA.lo, hA.hi⟩
  · obtain ⟨m, st⟩ := at_head W (q := 1102) hj.le h (by decide) (by decide +kernel) (by decide)
    have hA := (head1102 (i := j - (1116 - 1102)) (by omega) (hpj.mono (Nat.sub_le ..)) m).1
    rw [st 3 (low ⟨by decide, by decide⟩), st 284 (low ⟨by decide, by decide⟩)]; exact ⟨hA.lo, hA.hi⟩
  · obtain ⟨m, st⟩ := at_head W (q := 1117) hj.le h (by decide) (by decide +kernel) (by decide)
    have hA := (head1117 (i := j - (1120 - 1117)) (by omega) (hpj.mono (Nat.sub_le ..)) m).1
    rw [st 3 (low ⟨by decide, by decide⟩), st 284 (low ⟨by decide, by decide⟩)]; exact ⟨hA.lo, hA.hi⟩

/-- The table's words that are cleared, by a number of the block and an offset; and the word of the expert's count. -/
def rowA (t : Term) : Term := .disp (.binary (.add 64) (.var 1036) (.binary (.mulWide 32 false) t (.lit 4))) 64 21140224
def cntA : Term := .disp (.binary (.add 64) (.var 1036) (.binary (.shl 64) (.unary (.cvt 64 32 false) expT) (.lit 3))) 64 17152
def rowT (p : Nat) : Term := match p with
  | 1124 => cntA
  | 1086 => rowA (.binary (.add 32) (.var 115872) (.binary (.mulLo 32) expT (.lit 17280)))
  | 1107 => rowA (.binary (.add 32) (.var 116128) (.binary (.mulLo 32) expT (.lit 17280)))
  | 1120 => rowA (.binary (.add 32) (.var 116384) (.binary (.mulLo 32) expT (.lit 17280)))
  | 1090 | 1094 | 1098 => rowA (.binary (.add 32) (.binary (.add 32) (.var 115872) (.binary (.mulLo 32) expT (.lit 17280))) (.lit (32 * ((p - 1086) / 4))))
  | 1111 => rowA (.binary (.add 32) (.binary (.add 32) (.var 116128) (.binary (.mulLo 32) expT (.lit 17280))) (.lit 32))
  | _ => rowA (.binary (.add 32) (.var 115617) (.lit (4294898176 + 32 * ((p - 1043) / 4))))
def rowLs : List Nat := [1043, 1047, 1051, 1055, 1059, 1063, 1067, 1071, 1086, 1090, 1094, 1098, 1107, 1111, 1120, 1124]
theorem rows_ok : (rowLs.all fun p => (gtaps (line p).2).all fun x => Nat.beq x.2 (bif Nat.beq p 1124 then 8 else 4) && (rd (bankAt p) x.1).any fun t => sameT (strip t) (rowT p)) = true := by decide +kernel

theorem exp_eval {ρ : Valuation} (h : 4 ≤ 4 * ρ 3 + ρ 284 ∧ 4 * ρ 3 + ρ 284 ≤ 19) : expT.eval ρ = 4 * ρ 3 + ρ 284 - 4 := by
  simp only [expT, Term.eval, op_add, op_shl _ _ _ (show 2 ≤ 32 by decide) (show 2 < 2 ^ 32 by decide)]; omega
theorem rowA_eval {ρ : Valuation} {t : Term} {b x : Nat} (hb : ρ 1036 = b) (hr : b + 371311872 ≤ 2 ^ 64) (h : t.eval ρ = x) (hx : x ≤ 276479) : (rowA t).eval ρ = b + 21140224 + 4 * x := by
  rw [rowA, show (21140224 : Int) = ((21140224 : Nat) : Int) from rfl, disp_eval]
  simp only [Term.eval, op_add, op_wide32, hb, h]; omega

theorem row8 {w c l n g F : Nat} (h1 : 4 ≤ 4 * c + w) (h2 : 4 * c + w ≤ 19) (h3 : 8 * n < F / 8 * 8) (h4 : l + 32 * (F - 1) ≤ 17279) (h5 : g < 8) : (17280 * w + 69120 * c + l + 256 * n + (4294898176 + 32 * g)) % 2 ^ 32 ≤ 276479 := by
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le h1
  have e1 : 17280 * w + 69120 * c = 17280 * e + 69120 := by omega
  have e2 : 17280 * w + 69120 * c + l + 256 * n + (4294898176 + 32 * g) = 2 ^ 32 + (17280 * e + l + 256 * n + 32 * g) := by omega
  have e3 : 256 * n + 32 * g ≤ 32 * (F - 1) := by omega
  rw [e2, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
/-- A row of the table past the loop: `m` more rows 32 apart. -/
theorem row1 {ρ : Valuation} {v m x : Nat} (hC : 4 ≤ 4 * ρ 3 + ρ 284 ∧ 4 * ρ 3 + ρ 284 ≤ 19) (hv : ρ v = x) (h : x + m ≤ 17279) : (Term.binary (.add 32) (.binary (.add 32) (.var v) (.binary (.mulLo 32) expT (.lit 17280))) (.lit m)).eval ρ ≤ 276479 ∧ (m = 0 → (Term.binary (.add 32) (.var v) (.binary (.mulLo 32) expT (.lit 17280))).eval ρ ≤ 276479) := by
  have e := exp_eval hC
  simp only [Term.eval, op_add, op_mul, hv]
  rw [show expT.eval ρ = _ from e]
  have hE : 4 * ρ 3 + ρ 284 - 4 ≤ 15 := by omega
  generalize 4 * ρ 3 + ρ 284 - 4 = E at *
  have e1 : E * 17280 % 2 ^ 32 = E * 17280 := Nat.mod_eq_of_lt (by omega)
  have e2 : (x + E * 17280) % 2 ^ 32 = x + E * 17280 := Nat.mod_eq_of_lt (by omega)
  have e3 : (x + E * 17280 + m) % 2 ^ 32 = x + E * 17280 + m := Nat.mod_eq_of_lt (by omega)
  rw [e1, e2, e3]
  constructor
  · omega
  · intro; omega

theorem cntA_eval {ρ : Valuation} {b x : Nat} (hb : ρ 1036 = b) (hr : b + 371311872 ≤ 2 ^ 64) (h : expT.eval ρ = x) (hx : x ≤ 15) : cntA.eval ρ = b + 17152 + 8 * x := by
  rw [cntA, show (17152 : Int) = ((17152 : Nat) : Int) from rfl, disp_eval]
  simp only [Term.eval, op_add, op_cvt, op_shl _ _ _ (show 3 ≤ 64 by decide) (show 3 < 2 ^ 32 by decide), hb, h]
  omega

/-- **The words of an expert's table that a lane clears lie in the table.** -/
theorem row_at {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hc : W.pc t i ∈ rowLs) : ∃ a, (rowT (W.pc t i)).eval (W.ρ t i) = a ∧ InLow k a (bif Nat.beq (W.pc t i) 1124 then 8 else 4) := by
  have hb := buf hi.le hp (by have : ∀ p ∈ rowLs, 118 ≤ p := by decide
                              exact this _ hc) ((W.way t).pc_lt hi)
  obtain ⟨-, h64, h16⟩ := buf_room W
  have fin4 : ∀ {t' : Term} {x : Nat}, t'.eval (W.ρ t i) = x → x ≤ 276479 → InLow k ((rowA t').eval (W.ρ t i)) 4 := fun h hx => by
    rw [rowA_eval hb h64 h hx]; refine ⟨?_, ?_, ?_, by decide⟩ <;> omega
  refine ⟨_, rfl, ?_⟩
  have in1040 : ∀ {p}, W.pc t i = p → headOf p = 1040 → 1040 < p → p < len → ∃ n, At1040 (W.ρ t i) n := fun {p} h h1 h2 h3 => by
    obtain ⟨m, st⟩ := at_head W hi.le h h3 h1 h2
    obtain ⟨n, hA⟩ := loop1040 (i := i - (p - 1040)) (by omega) (hp.mono (Nat.sub_le ..)) m
    exact ⟨n, hA.move fun v hv => st v (hv.imp_right fun h => lt_of_lt_of_le h (by decide))⟩
  have in1080 : ∀ {p}, W.pc t i = p → headOf p = 1080 → 1080 < p → p < len → At1080 (W.ρ t i) := fun {p} h h1 h2 h3 => by
    obtain ⟨m, st⟩ := at_head W hi.le h h3 h1 h2
    exact (head1080 (i := i - (p - 1080)) (by omega) (hp.mono (Nat.sub_le ..)) m).same fun v hv => st v (hv.imp_right fun h => lt_of_lt_of_le h (by decide))
  have in1102 : ∀ {p}, W.pc t i = p → headOf p = 1102 → 1102 < p → p < len → At1102 (W.ρ t i) := fun {p} h h1 h2 h3 => by
    obtain ⟨m, st⟩ := at_head W hi.le h h3 h1 h2
    exact (head1102 (i := i - (p - 1102)) (by omega) (hp.mono (Nat.sub_le ..)) m).same fun v hv => st v (hv.imp_right fun h => lt_of_lt_of_le h (by decide))
  have eight : ∀ {p m}, W.pc t i = p → headOf p = 1040 → 1040 < p → p < len → m < 8 → InLow k ((rowA (.binary (.add 32) (.var 115617) (.lit (4294898176 + 32 * m)))).eval (W.ρ t i)) 4 := fun h h1 h2 h3 hm => by
    obtain ⟨n, hC, g1, -, g3, -⟩ := in1040 h h1 h2 h3
    have hF := left_le hC.l hC.lt
    obtain ⟨g5, g6, g7, g8⟩ := hC
    refine fin4 rfl ?_
    simp only [Term.eval, op_add, g3]
    exact row8 g7 g8 g1 hF.2.1 hm
  have l1080 : ∀ {p m}, W.pc t i = p → headOf p = 1080 → 1080 < p → p < len → 4 ≤ left (W.ρ t i 8260) (W.ρ t i 2) % 8 → m ≤ 96 → W.ρ t i 115872 + m ≤ 17279 := fun h h1 h2 h3 h4 hm => by
    obtain ⟨hC, g1, g2⟩ := in1080 h h1 h2 h3
    have hF := left_le hC.l hC.lt
    generalize left (W.ρ t i 8260) (W.ρ t i 2) = F at *; omega
  have l1102 : ∀ {p m}, W.pc t i = p → headOf p = 1102 → 1102 < p → p < len → left (W.ρ t i 8260) (W.ρ t i 2) % 4 ≠ 1 → m ≤ 32 → W.ρ t i 116128 + m ≤ 17279 := fun h h1 h2 h3 h4 hm => by
    obtain ⟨hC, g1, g2⟩ := in1102 h h1 h2 h3
    have hF := left_le hC.l hC.lt
    generalize left (W.ρ t i 8260) (W.ρ t i 2) = F at *; omega
  simp only [rowLs, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h]; exact eight (m := 0) h (by decide +kernel) (by decide) (by decide) (by decide)
  · rw [h]; exact eight (m := 1) h (by decide +kernel) (by decide) (by decide) (by decide)
  · rw [h]; exact eight (m := 2) h (by decide +kernel) (by decide) (by decide) (by decide)
  · rw [h]; exact eight (m := 3) h (by decide +kernel) (by decide) (by decide) (by decide)
  · rw [h]; exact eight (m := 4) h (by decide +kernel) (by decide) (by decide) (by decide)
  · rw [h]; exact eight (m := 5) h (by decide +kernel) (by decide) (by decide) (by decide)
  · rw [h]; exact eight (m := 6) h (by decide +kernel) (by decide) (by decide) (by decide)
  · rw [h]; exact eight (m := 7) h (by decide +kernel) (by decide) (by decide) (by decide)
  · have c := passed_br (q := 1082) (r := 806) (z := 1102) (c := (.binary (.setp .lt 32 false) (.binary (.and 32) (.binary (.add 32) (.binary (.shr 32 false) (.binary (.add 32) (.binary (.max 32 false) (.binary (.min 32 false) (.unary (.cvt 32 64 false) (.var 8260)) (.lit 17280)) (.binary (.add 32) (.unary .mov (.var 2)) (.lit 32))) (.unary (.not 32) (.unary .mov (.var 2)))) (.lit 5)) (.lit 1)) (.lit 7)) (.lit 4))) hi.le h (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    have c : (Term.binary (.setp .lt 32 false) (.binary (.and 32) cntT (.lit 7)) (.lit 4)).eval (W.ρ t i) = 0 := c
    have hA := in1080 h (by decide +kernel) (by decide) (by decide)
    simp only [Term.eval, op_and, op_lt, cnt_eval hA.1.l hA.1.lt, and8T hA.1] at c
    have r := row1 (m := 0) ⟨hA.1.lo, hA.1.hi⟩ rfl (l1080 h (by decide +kernel) (by decide) (by decide) (half_ge (ite01 c)) (by decide))
    rw [h]; exact fin4 rfl (r.2 rfl)
  · have c := passed_br (q := 1082) (r := 806) (z := 1102) (c := (.binary (.setp .lt 32 false) (.binary (.and 32) (.binary (.add 32) (.binary (.shr 32 false) (.binary (.add 32) (.binary (.max 32 false) (.binary (.min 32 false) (.unary (.cvt 32 64 false) (.var 8260)) (.lit 17280)) (.binary (.add 32) (.unary .mov (.var 2)) (.lit 32))) (.unary (.not 32) (.unary .mov (.var 2)))) (.lit 5)) (.lit 1)) (.lit 7)) (.lit 4))) hi.le h (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    have c : (Term.binary (.setp .lt 32 false) (.binary (.and 32) cntT (.lit 7)) (.lit 4)).eval (W.ρ t i) = 0 := c
    have hA := in1080 h (by decide +kernel) (by decide) (by decide)
    simp only [Term.eval, op_and, op_lt, cnt_eval hA.1.l hA.1.lt, and8T hA.1] at c
    have r := row1 (m := 32) ⟨hA.1.lo, hA.1.hi⟩ rfl (l1080 h (by decide +kernel) (by decide) (by decide) (half_ge (ite01 c)) (by decide))
    rw [h]; exact fin4 rfl r.1
  · have c := passed_br (q := 1082) (r := 806) (z := 1102) (c := (.binary (.setp .lt 32 false) (.binary (.and 32) (.binary (.add 32) (.binary (.shr 32 false) (.binary (.add 32) (.binary (.max 32 false) (.binary (.min 32 false) (.unary (.cvt 32 64 false) (.var 8260)) (.lit 17280)) (.binary (.add 32) (.unary .mov (.var 2)) (.lit 32))) (.unary (.not 32) (.unary .mov (.var 2)))) (.lit 5)) (.lit 1)) (.lit 7)) (.lit 4))) hi.le h (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    have c : (Term.binary (.setp .lt 32 false) (.binary (.and 32) cntT (.lit 7)) (.lit 4)).eval (W.ρ t i) = 0 := c
    have hA := in1080 h (by decide +kernel) (by decide) (by decide)
    simp only [Term.eval, op_and, op_lt, cnt_eval hA.1.l hA.1.lt, and8T hA.1] at c
    have r := row1 (m := 64) ⟨hA.1.lo, hA.1.hi⟩ rfl (l1080 h (by decide +kernel) (by decide) (by decide) (half_ge (ite01 c)) (by decide))
    rw [h]; exact fin4 rfl r.1
  · have c := passed_br (q := 1082) (r := 806) (z := 1102) (c := (.binary (.setp .lt 32 false) (.binary (.and 32) (.binary (.add 32) (.binary (.shr 32 false) (.binary (.add 32) (.binary (.max 32 false) (.binary (.min 32 false) (.unary (.cvt 32 64 false) (.var 8260)) (.lit 17280)) (.binary (.add 32) (.unary .mov (.var 2)) (.lit 32))) (.unary (.not 32) (.unary .mov (.var 2)))) (.lit 5)) (.lit 1)) (.lit 7)) (.lit 4))) hi.le h (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    have c : (Term.binary (.setp .lt 32 false) (.binary (.and 32) cntT (.lit 7)) (.lit 4)).eval (W.ρ t i) = 0 := c
    have hA := in1080 h (by decide +kernel) (by decide) (by decide)
    simp only [Term.eval, op_and, op_lt, cnt_eval hA.1.l hA.1.lt, and8T hA.1] at c
    have r := row1 (m := 96) ⟨hA.1.lo, hA.1.hi⟩ rfl (l1080 h (by decide +kernel) (by decide) (by decide) (half_ge (ite01 c)) (by decide))
    rw [h]; exact fin4 rfl r.1
  · have c := passed_br (q := 1103) (r := 820) (z := 1117) (c := (.binary (.setp .eq 32 false) (.binary (.and 32) (.binary (.add 32) (.binary (.shr 32 false) (.binary (.add 32) (.binary (.max 32 false) (.binary (.min 32 false) (.unary (.cvt 32 64 false) (.var 8260)) (.lit 17280)) (.binary (.add 32) (.unary .mov (.var 2)) (.lit 32))) (.unary (.not 32) (.unary .mov (.var 2)))) (.lit 5)) (.lit 1)) (.lit 3)) (.lit 1))) hi.le h (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    have c : (Term.binary (.setp .eq 32 false) (.binary (.and 32) cntT (.lit 3)) (.lit 1)).eval (W.ρ t i) = 0 := c
    have hA := in1102 h (by decide +kernel) (by decide) (by decide)
    simp only [Term.eval, op_and, op_eq, cnt_eval hA.1.l hA.1.lt, and4T hA.1] at c
    have r := row1 (m := 0) ⟨hA.1.lo, hA.1.hi⟩ rfl (l1102 h (by decide +kernel) (by decide) (by decide) (rest_two (ite01 c)) (by decide))
    rw [h]; exact fin4 rfl (r.2 rfl)
  · have c := passed_br (q := 1103) (r := 820) (z := 1117) (c := (.binary (.setp .eq 32 false) (.binary (.and 32) (.binary (.add 32) (.binary (.shr 32 false) (.binary (.add 32) (.binary (.max 32 false) (.binary (.min 32 false) (.unary (.cvt 32 64 false) (.var 8260)) (.lit 17280)) (.binary (.add 32) (.unary .mov (.var 2)) (.lit 32))) (.unary (.not 32) (.unary .mov (.var 2)))) (.lit 5)) (.lit 1)) (.lit 3)) (.lit 1))) hi.le h (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    have c : (Term.binary (.setp .eq 32 false) (.binary (.and 32) cntT (.lit 3)) (.lit 1)).eval (W.ρ t i) = 0 := c
    have hA := in1102 h (by decide +kernel) (by decide) (by decide)
    simp only [Term.eval, op_and, op_eq, cnt_eval hA.1.l hA.1.lt, and4T hA.1] at c
    have r := row1 (m := 32) ⟨hA.1.lo, hA.1.hi⟩ rfl (l1102 h (by decide +kernel) (by decide) (by decide) (rest_two (ite01 c)) (by decide))
    rw [h]; exact fin4 rfl r.1
  · obtain ⟨m, st⟩ := at_head W (q := 1117) hi.le h (by decide) (by decide +kernel) (by decide)
    have hA := (head1117 (i := i - (1120 - 1117)) (by omega) (hp.mono (Nat.sub_le ..)) m).same fun v hv => st v (hv.imp_right fun h => lt_of_lt_of_le h (by decide))
    have hF := left_le hA.1.l hA.1.lt
    have r := row1 (m := 0) ⟨hA.1.lo, hA.1.hi⟩ hA.2 (by omega)
    rw [h]; exact fin4 rfl (r.2 rfl)
  · obtain ⟨m, st⟩ := at_head W (q := 1121) hi.le h (by decide) (by decide +kernel) (by decide)
    have hA := head1121 (i := i - (1124 - 1121)) (by omega) (hp.mono (Nat.sub_le ..)) m
    rw [← st 3 (.inr (by decide)), ← st 284 (.inr (by decide))] at hA
    have e := exp_eval hA
    rw [h]
    have e2 := cntA_eval hb h64 e (by omega)
    have g : InLow k (cntA.eval (W.ρ t i)) 8 := by
      rw [e2]; refine ⟨?_, ?_, ?_, by decide⟩ <;> omega
    exact g

theorem rows_in {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hc : W.pc t i ∈ rowLs) {x : Src Nat × Nat} (hx : x ∈ gtaps (line (W.pc t i)).2) : ∃ a, (W.st t i).val (env k d t) x.1 = some a ∧ InLow k a x.2 := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  have h := List.all_eq_true.1 (List.all_eq_true.1 rows_ok _ hc) x hx
  rw [Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨hn, h⟩ := h
  obtain ⟨tm, h1, h2⟩ := (Option.any_eq_true _ _).1 h
  obtain ⟨a, h3, h4⟩ := row_at hi hp hc
  exact ⟨a, by rw [← h3, ← sameT_eq h2, strip_eval]; exact rd_ok N.win N.lt32 N.on.2 h1, by rw [hn]; exact h4⟩
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.rows_in
