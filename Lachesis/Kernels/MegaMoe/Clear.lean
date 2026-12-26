import Kernels.MegaMoe.Loops

/-! # The clearing of an expert's table -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

theorem op_not (w x : Nat) : AluOp.apply (.not w) [x] = 2 ^ w - 1 - x % 2 ^ w := rfl
theorem op_neg (w x : Nat) (h : x < 2 ^ w) : AluOp.apply (.neg w) [x] = (2 ^ w - x) % 2 ^ w := by
  have h1 : AluOp.apply (.neg w) [x] = ofInt w (-(x : Int)) := rfl
  have hp : ((2 : Int) ^ w) = ((2 ^ w : Nat) : Int) := by push_cast; rfl
  rw [h1]; simp only [ofInt]; rw [hp, ← Int.add_emod_right, show -(x : Int) + ((2 ^ w : Nat) : Int) = ((2 ^ w - x : Nat) : Int) by omega]; norm_cast
theorem and7 (x : Nat) : x &&& 7 = x % 8 := Nat.and_two_pow_sub_one_eq_mod x 3
theorem and3 (x : Nat) : x &&& 3 = x % 4 := Nat.and_two_pow_sub_one_eq_mod x 2
theorem and1 (x : Nat) : x &&& 1 = x % 2 := Nat.and_two_pow_sub_one_eq_mod x 1

theorem avoid_less {t : Term} {lo hi hi' : Nat} (ht : t.avoids lo hi' = true) (hl : hi ≤ hi') : t.avoids lo hi = true := by
  induction t with
  | lit => rfl
  | var v => simp only [Term.avoids, Bool.or_eq_true, blt_dec, ble_dec, decide_eq_true_eq] at ht ⊢; omega
  | unary o x ih => exact ih ht
  | part x a b ih => exact ih ht
  | disp x a b ih => exact ih ht
  | binary o x y i1 i2 => simp only [Term.avoids, Bool.and_eq_true] at ht ⊢; exact ⟨i1 ht.1, i2 ht.2⟩
  | ternary o x y z i1 i2 i3 => simp only [Term.avoids, Bool.and_eq_true] at ht ⊢; exact ⟨⟨i1 ht.1.1, i2 ht.1.2⟩, i3 ht.2⟩

/-- A branch passed since the last head did not have its condition. -/
theorem passed_br {t : Thread k} {i p q r z : Nat} {c : Term} (hi : i ≤ (W.runs t).length) (hp : W.pc t i = p) (hl : p < len) (h1 : headOf p ≤ q) (h2 : q < p) (hq : line q = (some (r, true), .bra z)) (hc : look (bankAt q) r = some c) (ha : c.avoids (ans q 0) (ans p 8) = true) (hz : z ≠ q + 1) : c.eval (W.ρ t i) = 0 := by
  have T := W.way t
  obtain ⟨a1, a2, a3, a4⟩ := T.at_ hi hp hl h1 h2
  rw [T.still' hi hp hl h1 h2.le ha]
  exact (took_br a3 a2 hq hc).2 (by change (W.st t (i - (p - q) + 1)).pc ≠ z; rw [a4]; exact hz.symm)

/-- How many rows 32 apart from lane `l`'s first one there are to clear. -/
def left (n l : Nat) : Nat := (max (min (n % 2 ^ 32) 17280) (l + 32) - l - 1) / 32 + 1

/-- What holds of a lane that clears: its expert is of the 16, and it has rows. -/
structure Clears (ρ : Valuation) : Prop where
  l : ρ 2 < 32
  lt : ρ 2 < min (ρ 8260 % 2 ^ 32) 17280
  lo : 4 ≤ 4 * ρ 3 + ρ 284
  hi : 4 * ρ 3 + ρ 284 ≤ 19

theorem left_le {n l : Nat} (h : l < 32) (h' : l < min (n % 2 ^ 32) 17280) : 1 ≤ left n l ∧ l + 32 * (left n l - 1) ≤ 17279 ∧ left n l ≤ 540 := by unfold left; omega

/-- What the branch at 1034 and those after it ask. -/
def cntT : Term := (.binary (.add 32) (.binary (.shr 32 false) (.binary (.add 32) (.binary (.max 32 false) (.binary (.min 32 false) (.unary (.cvt 32 64 false) (.var 8260)) (.lit 17280)) (.binary (.add 32) (.unary .mov (.var 2)) (.lit 32))) (.unary (.not 32) (.unary .mov (.var 2)))) (.lit 5)) (.lit 1))
theorem cnt_eval {ρ : Valuation} (h : ρ 2 < 32) (h' : ρ 2 < min (ρ 8260 % 2 ^ 32) 17280) : cntT.eval ρ = left (ρ 8260) (ρ 2) := by
  simp only [cntT, Term.eval, op_mov, op_add, op_shr _ _ _ (show 5 ≤ 32 by decide) (show 5 < 2 ^ 32 by decide), op_max, op_min, op_cvt, op_not, left]
  omega

/-- Where the lane is told how many rows there are. -/
theorem clears_from {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (hpc : 1024 < W.pc t i ∧ W.pc t i < 1040) : Clears (W.ρ t i) := by
  have T := W.way t
  have hf := (fit hi hp (by omega)).1
  have hl : W.pc t i < len := by unfold len; omega
  have hh : headOf (W.pc t i) = 1013 := (by decide +kernel : ∀ p < 1040, 1024 < p → headOf p = 1013) _ hpc.2 hpc.1
  have far : ∀ {q} {c : Term}, q < W.pc t i → 118 ≤ q → c.avoids (ans q 0) (ans 1040 0) = true → c.avoids (ans q 0) (ans (W.pc t i) 8) = true := fun h1 h2 h3 => avoid_less h3 (by unfold ans; omega)
  have c1 := passed_br (q := 1015) (r := 755) (z := 1125) (c := (.binary (.setp .gt 32 false) (.binary (.add 32) (.binary (.add 32) (.binary (.shl 32) (.unary .mov (.var 3)) (.lit 2)) (.var 284)) (.lit 4294967292)) (.lit 15))) hi rfl hl (by omega) (by omega) (by decide +kernel) (by decide +kernel) (far (by omega) (by omega) (by decide)) (by decide)
  have c2 := passed_br (q := 1024) (r := 764) (z := 1121) (c := (.binary (.setp .ge 32 false) (.unary .mov (.var 2)) (.binary (.min 32 false) (.unary (.cvt 32 64 false) (.var 8260)) (.lit 17280)))) hi rfl hl (by omega) (by omega) (by decide +kernel) (by decide +kernel) (far (by omega) (by omega) (by decide)) (by decide)
  have h2 : W.ρ t i 2 < 32 := by rw [hf.base 2 rfl]; exact ln_lt t
  have h3 : W.ρ t i 3 < 148 := by
    rw [((W.tape t).inv hi).2.2 3 (by decide)]
    change ((env k d t).start.regs 3).getD 0 < 148
    rw [W.set.initial t]; exact W.set.cta t
  have h284 : W.ρ t i 284 < 16 := by rw [hf.base 284 rfl]; exact W.wp_lt t
  simp only [Term.eval, op_mov, op_add, op_gt, op_ge, op_min, op_cvt, op_shl _ _ _ (show 2 ≤ 32 by decide) (show 2 < 2 ^ 32 by decide), ite_eq_right_iff, Nat.one_ne_zero, imp_false, not_lt, not_le] at c1 c2
  constructor <;> omega

theorem left_def (n l : Nat) : left n l = (max (min (n % 2 ^ 32) 17280) (l + 32) - l - 1) / 32 + 1 := rfl
attribute [irreducible] left

theorem Clears.move {ρ ρ' : Valuation} (h : Clears ρ) (h2 : ρ' 2 = ρ 2) (h3 : ρ' 3 = ρ 3) (h4 : ρ' 284 = ρ 284) (h5 : ρ' 8260 = ρ 8260) : Clears ρ' := by
  obtain ⟨a, b, c, e⟩ := h
  constructor <;> simp only [h2, h3, h4, h5] <;> assumption

/-- The numbers of a thread that stay as they are. -/
theorem keep4 (W : World k d C) {t : Thread k} {j : Nat} (hj : j < (W.runs t).length) (h : 1021 ≤ W.pc t j) : W.ρ t (j + 1) 2 = W.ρ t j 2 ∧ W.ρ t (j + 1) 3 = W.ρ t j 3 ∧ W.ρ t (j + 1) 284 = W.ρ t j 284 ∧ W.ρ t (j + 1) 8260 = W.ρ t j 8260 :=
  ⟨keep_ans W hj (by decide) (.inl (by unfold ans; omega)), keep_ans W hj (by decide) (.inl (by unfold ans; omega)), keep_ans W hj (by decide) (.inl (by unfold ans; omega)), keep_ans W hj (by decide) (.inl (by unfold ans; omega))⟩

theorem ite10 {p : Prop} {_ : Decidable p} (h : (if p then 1 else 0) ≠ 0) : p := by by_contra hp; exact h (ite_eq_right hp)

theorem maskT {x : Nat} (h : x ≤ 540) : (x &&& 268435448) % 2 ^ 32 = x / 8 * 8 := by
  have : ∀ x < 541, (x &&& 268435448) % 2 ^ 32 = x / 8 * 8 := by decide +kernel
  exact this x (by omega)

/-- What a number becomes on the way to a head, when the last line gave nothing that it rests on. -/
theorem edge_far (W : World k d C) {t : Thread k} {j p q v : Nat} {l : List (Nat × Option Term)} {u : Term} (hj : j < (W.runs t).length) (hp : W.pc t j = p) (hq : W.pc t (j + 1) = q) (hl : edge p q = l) (h : (v, some u) ∈ l) (ha : u.avoids (ans p 0) (ans p 8) = true) : W.ρ t (j + 1) v = u.eval (W.ρ t j) := by
  rw [(W.way t).enters' hj hp hq hl h]
  exact eval_avoids (fun v hv => bump_far hv) u ha

/-- **The lane's round of the loop that clears eight rows.** -/
def At1040 (ρ : Valuation) (n : Nat) : Prop := Clears ρ ∧ 8 * n < left (ρ 8260) (ρ 2) / 8 * 8 ∧ ρ 115616 = (ρ 2 + 4294898176 + 256 * n) % 2 ^ 32 ∧ ρ 115617 = 17280 * ρ 284 + 69120 * ρ 3 + ρ 2 + 256 * n ∧ ρ 115618 = 2 ^ 32 - left (ρ 8260) (ρ 2) / 8 * 8 + 8 * n
theorem At1040.move {ρ ρ' : Valuation} {n : Nat} (h : At1040 ρ n) (hv : ∀ v, 100000 ≤ v ∨ v < 8420 → ρ' v = ρ v) : At1040 ρ' n := by
  obtain ⟨a, b, c, e, f⟩ := h
  refine ⟨a.move (hv _ (by decide)) (hv _ (by decide)) (hv _ (by decide)) (hv _ (by decide)), ?_⟩
  rw [hv 2 (by decide), hv 3 (by decide), hv 284 (by decide), hv 8260 (by decide), hv 115616 (by decide), hv 115617 (by decide), hv 115618 (by decide)]
  exact ⟨b, c, e, f⟩
/-- One more round. -/
theorem At1040.next {ρ ρ' : Valuation} {n : Nat} (h : At1040 ρ n) (h2 : ρ' 2 = ρ 2) (h3 : ρ' 3 = ρ 3) (h4 : ρ' 284 = ρ 284) (h5 : ρ' 8260 = ρ 8260)
    (e0 : ρ' 115616 = (ρ 115616 + 256) % 2 ^ 32) (e1 : ρ' 115617 = (ρ 115617 + 256) % 2 ^ 32) (e2 : ρ' 115618 = (ρ 115618 + 8) % 2 ^ 32) (c1 : (ρ 115618 + 8) % 2 ^ 32 ≠ 0) : At1040 ρ' (n + 1) := by
  obtain ⟨hC, g1, g2, g3, g4⟩ := h
  have hF := left_le hC.l hC.lt
  refine ⟨hC.move h2 h3 h4 h5, ?_⟩
  obtain ⟨g5, g6, g7, g8⟩ := hC
  rw [h2, h3, h4, h5]
  generalize left (ρ 8260) (ρ 2) = F at *
  generalize ρ 115616 = x0 at *
  generalize ρ 115617 = x1 at *
  generalize ρ 115618 = x2 at *
  refine ⟨by omega, by omega, by omega, by omega⟩

/-- The first round. -/
theorem At1040.first {ρ ρ' : Valuation} (hC : Clears ρ) (h2 : ρ' 2 = ρ 2) (h3 : ρ' 3 = ρ 3) (h4 : ρ' 284 = ρ 284) (h5 : ρ' 8260 = ρ 8260)
    (e0 : ρ' 115616 = (ρ 2 + 4294898176) % 2 ^ 32) (e1 : ρ' 115617 = (ρ 284 * 17280 + (ρ 3 * 69120 + ρ 2) % 2 ^ 32) % 2 ^ 32) (e2 : ρ' 115618 = (2 ^ 32 - left (ρ 8260) (ρ 2) / 8 * 8) % 2 ^ 32) (c1 : 8 ≤ left (ρ 8260) (ρ 2)) : At1040 ρ' 0 := by
  have hF := left_le hC.l hC.lt
  refine ⟨hC.move h2 h3 h4 h5, ?_⟩
  obtain ⟨g5, g6, g7, g8⟩ := hC
  rw [h2, h3, h4, h5]
  generalize left (ρ 8260) (ρ 2) = F at *
  refine ⟨by omega, by omega, by omega, by omega⟩
theorem left_eight {ρ : Valuation} (hC : Clears ρ) (h : 224 % 2 ^ 32 ≤ (max (min (ρ 8260 % 2 ^ 64 % 2 ^ 32 % 2 ^ 32) (17280 % 2 ^ 32) % 2 ^ 32) ((ρ 2 + 32) % 2 ^ 32 % 2 ^ 32) + (2 ^ 32 - 1 - ρ 2 % 2 ^ 32)) % 2 ^ 32 % 2 ^ 32) : 8 ≤ left (ρ 8260) (ρ 2) := by
  have := hC.l; have := hC.lt; rw [left_def]; omega

theorem in1040 (W : World k d C) {t : Thread k} {j : Nat} (hj : j < (W.runs t).length) (hpj : W.Past t j) (hq : W.pc t (j + 1) = 1040) (h : W.pc t j = 1039) : ∃ n, At1040 (W.ρ t (j + 1)) n := by
  have T := W.way t
  obtain ⟨k2, k3, k4, k5⟩ := keep4 W hj (by omega)
  have hC := clears_from hj.le hpj (by omega)
  have e0 := edge_far W hj h hq (edge_eq% 1039 1040) (v := 115616) (by find) (by decide)
  have e1 := edge_far W hj h hq (edge_eq% 1039 1040) (v := 115617) (by find) (by decide)
  have e2 : W.ρ t (j + 1) 115618 = (Term.unary (.neg 32) (.binary (.and 32) cntT (.lit 268435448))).eval (W.ρ t j) := edge_far W hj h hq (edge_eq% 1039 1040) (v := 115618) (by find) (by decide)
  have c1 := passed_br (q := 1034) (r := 773) (z := 1080) (c := (.binary (.setp .lt 32 false) (.binary (.add 32) (.binary (.max 32 false) (.binary (.min 32 false) (.unary (.cvt 32 64 false) (.var 8260)) (.lit 17280)) (.binary (.add 32) (.unary .mov (.var 2)) (.lit 32))) (.unary (.not 32) (.unary .mov (.var 2)))) (.lit 224))) hj.le h (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  have hF := left_le hC.l hC.lt
  have ec := cnt_eval hC.l hC.lt
  simp only [Term.eval, op_and, ec] at e2
  rw [maskT hF.2.2, op_neg _ _ (by omega)] at e2
  simp only [Term.eval, op_mov, op_add, op_mad] at e0 e1
  simp only [Term.eval, op_mov, op_add, op_lt, op_max, op_min, op_cvt, op_not, ite_eq_right_iff, Nat.one_ne_zero, imp_false, not_lt] at c1
  refine ⟨0, At1040.first hC k2 k3 k4 k5 e0 e1 e2 (left_eight hC c1)⟩

theorem back1040 (W : World k d C) {t : Thread k} {j : Nat} (hj : j < (W.runs t).length) (hpj : W.Past t j) (hq : W.pc t (j + 1) = 1040) (h : W.pc t j = 1076) (ih : ∀ m ≤ j, W.pc t m = 1040 → W.Past t m → ∃ n, At1040 (W.ρ t m) n) : ∃ n, At1040 (W.ρ t (j + 1)) n := by
  have T := W.way t
  obtain ⟨k2, k3, k4, k5⟩ := keep4 W hj (by omega)
  obtain ⟨m1, m2, -, -⟩ := T.at_ (q := 1040) hj.le h (by decide) (by decide +kernel) (by decide)
  obtain ⟨n, hA⟩ := ih (j - (1076 - 1040)) (Nat.sub_le ..) m2 (hpj.mono (Nat.sub_le ..))
  have hA := hA.move (ρ' := W.ρ t j) fun v hv => T.still' (q := 1040) hj.le h (by decide) (by decide +kernel) (by decide) (t := .var v) (by simp only [Term.avoids, Bool.or_eq_true, blt_dec, ble_dec, decide_eq_true_eq]; unfold ans; omega)
  have e0 := edge_far W hj h hq (edge_eq% 1076 1040) (v := 115616) (by find) (by decide)
  have e1 := edge_far W hj h hq (edge_eq% 1076 1040) (v := 115617) (by find) (by decide)
  have e2 := edge_far W hj h hq (edge_eq% 1076 1040) (v := 115618) (by find) (by decide)
  have c1 := (took_br hj h (r := 803) (q := 1040) (c := (.binary (.setp .ne 32 false) (.binary (.add 32) (.var 115618) (.lit 8)) (.lit 0))) (by decide +kernel) (by decide +kernel)).1 (by rw [hq]; decide)
  simp only [Term.eval, op_add, op_ne] at e0 e1 e2 c1
  have c1 := ite10 c1
  rw [Nat.zero_mod] at c1
  exact ⟨n + 1, hA.next k2 k3 k4 k5 e0 e1 e2 (by rwa [Nat.mod_mod] at c1)⟩
theorem loop1040 {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 1040) : ∃ n, At1040 (W.ρ t i) n := by
  have T := W.way t
  refine head_inv W (R := fun i => W.Past t i → ∃ n, At1040 (W.ρ t i) n) (by decide) (by decide) (by decide +kernel) (fun j hj hq hpr ih hp => ?_) hi hpc hp
  have hpj := hp.mono (Nat.le_succ j)
  have hpr : W.pc t j = 1039 ∨ W.pc t j = 1076 := by
    have h : predT 1040 = [1039, 1076] := by decide +kernel
    rw [h] at hpr; simpa using hpr
  rcases hpr with h | h
  · exact in1040 W hj hpj hq h
  · exact back1040 W hj hpj hq h ih

/-- At a line, the thread has been at its block's head, and the numbers from before are as they were there. -/
theorem at_head (W : World k d C) {t : Thread k} {i p q : Nat} (hi : i ≤ (W.runs t).length) (hp : W.pc t i = p) (hl : p < len) (h1 : headOf p = q) (h2 : q < p) : W.pc t (i - (p - q)) = q ∧ ∀ v, 100000 ≤ v ∨ v < ans q 0 → W.ρ t i v = W.ρ t (i - (p - q)) v := by
  have T := W.way t
  obtain ⟨-, m2, -, -⟩ := T.at_ (q := q) hi hp hl h1.le h2
  refine ⟨m2, fun v hv => T.still' (q := q) hi hp hl h1.le h2.le (t := .var v) ?_⟩
  simp only [Term.avoids, Bool.or_eq_true, blt_dec, ble_dec, decide_eq_true_eq]; unfold ans at *; unfold len at hl; omega

def At1080 (ρ : Valuation) : Prop := Clears ρ ∧ ρ 115872 = ρ 2 + 32 * (left (ρ 8260) (ρ 2) / 8 * 8) ∧ left (ρ 8260) (ρ 2) % 8 ≠ 0
def At1102 (ρ : Valuation) : Prop := Clears ρ ∧ ρ 116128 = ρ 2 + 32 * (left (ρ 8260) (ρ 2) / 4 * 4) ∧ left (ρ 8260) (ρ 2) % 4 ≠ 0
def At1117 (ρ : Valuation) : Prop := Clears ρ ∧ ρ 116384 = ρ 2 + 32 * (left (ρ 8260) (ρ 2) - 1)

theorem Clears.same {ρ ρ' : Valuation} (h : Clears ρ) (hv : ∀ v, 100000 ≤ v ∨ v < 8420 → ρ' v = ρ v) : Clears ρ' := h.move (hv _ (by decide)) (hv _ (by decide)) (hv _ (by decide)) (hv _ (by decide))
theorem At1080.same {ρ ρ' : Valuation} (h : At1080 ρ) (hv : ∀ v, 100000 ≤ v ∨ v < 8420 → ρ' v = ρ v) : At1080 ρ' := by
  refine ⟨h.1.same hv, ?_⟩; rw [hv 2 (by decide), hv 8260 (by decide), hv 115872 (by decide)]; exact h.2
theorem At1102.same {ρ ρ' : Valuation} (h : At1102 ρ) (hv : ∀ v, 100000 ≤ v ∨ v < 8420 → ρ' v = ρ v) : At1102 ρ' := by
  refine ⟨h.1.same hv, ?_⟩; rw [hv 2 (by decide), hv 8260 (by decide), hv 116128 (by decide)]; exact h.2
theorem At1117.same {ρ ρ' : Valuation} (h : At1117 ρ) (hv : ∀ v, 100000 ≤ v ∨ v < 8420 → ρ' v = ρ v) : At1117 ρ' := by
  refine ⟨h.1.same hv, ?_⟩; rw [hv 2 (by decide), hv 8260 (by decide), hv 116384 (by decide)]; exact h.2

/-- The two ways to 1080, in numbers. -/
theorem At1080.short {ρ ρ' : Valuation} (hC : Clears ρ) (h2 : ρ' 2 = ρ 2) (h3 : ρ' 3 = ρ 3) (h4 : ρ' 284 = ρ 284) (h5 : ρ' 8260 = ρ 8260) (e : ρ' 115872 = ρ 2) (c : left (ρ 8260) (ρ 2) < 8) : At1080 ρ' := by
  have hF := left_le hC.l hC.lt
  refine ⟨hC.move h2 h3 h4 h5, ?_⟩
  rw [h2, h5]; generalize left (ρ 8260) (ρ 2) = F at *
  exact ⟨by omega, by omega⟩
theorem At1080.done {ρ ρ' : Valuation} {n : Nat} (h : At1040 ρ n) (h2 : ρ' 2 = ρ 2) (h3 : ρ' 3 = ρ 3) (h4 : ρ' 284 = ρ 284) (h5 : ρ' 8260 = ρ 8260) (e : ρ' 115872 = ((ρ 115616 + 256) % 2 ^ 32 + 69120) % 2 ^ 32) (c : (ρ 115618 + 8) % 2 ^ 32 = 0) (c' : left (ρ 8260) (ρ 2) % 8 ≠ 0) : At1080 ρ' := by
  obtain ⟨hC, g1, g2, g3, g4⟩ := h
  have hF := left_le hC.l hC.lt
  have hl := hC.l
  refine ⟨hC.move h2 h3 h4 h5, ?_⟩
  rw [h2, h5]; generalize left (ρ 8260) (ρ 2) = F at *
  exact ⟨by omega, by omega⟩
theorem At1102.of {ρ ρ' : Valuation} (h : At1080 ρ) (h2 : ρ' 2 = ρ 2) (h3 : ρ' 3 = ρ 3) (h4 : ρ' 284 = ρ 284) (h5 : ρ' 8260 = ρ 8260) (e : left (ρ 8260) (ρ 2) % 8 < 4 ∧ ρ' 116128 = ρ 115872 ∨ 4 ≤ left (ρ 8260) (ρ 2) % 8 ∧ left (ρ 8260) (ρ 2) % 4 ≠ 0 ∧ ρ' 116128 = (ρ 115872 + 128) % 2 ^ 32) : At1102 ρ' := by
  obtain ⟨hC, g1, g2⟩ := h
  have hF := left_le hC.l hC.lt
  have hl := hC.l
  refine ⟨hC.move h2 h3 h4 h5, ?_⟩
  rw [h2, h5]; generalize left (ρ 8260) (ρ 2) = F at *
  exact ⟨by omega, by omega⟩
theorem At1117.of {ρ ρ' : Valuation} (h : At1102 ρ) (h2 : ρ' 2 = ρ 2) (h3 : ρ' 3 = ρ 3) (h4 : ρ' 284 = ρ 284) (h5 : ρ' 8260 = ρ 8260) (e : left (ρ 8260) (ρ 2) % 4 = 1 ∧ ρ' 116384 = ρ 116128 ∨ left (ρ 8260) (ρ 2) % 4 ≠ 1 ∧ left (ρ 8260) (ρ 2) % 2 ≠ 0 ∧ ρ' 116384 = (ρ 116128 + 64) % 2 ^ 32) : At1117 ρ' := by
  obtain ⟨hC, g1, g2⟩ := h
  have hF := left_le hC.l hC.lt
  have hl := hC.l
  refine ⟨hC.move h2 h3 h4 h5, ?_⟩
  rw [h2, h5]; generalize left (ρ 8260) (ρ 2) = F at *
  omega
end Lachesis.MegaMoe
