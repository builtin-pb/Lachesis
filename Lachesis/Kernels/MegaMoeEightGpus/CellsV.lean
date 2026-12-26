import Kernels.MegaMoeEightGpus.CellsU
import Kernels.MegaMoeEightGpus.CellsH
import Kernels.MegaMoeEightGpus.StageK
import Kernels.MegaMoeEightGpus.StageA

/-! # What a load, a product and a copy of scales do to the cells: rounds and columns -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

/-- Rows up to a multiple of 16. -/
def r16 (r : Nat) : Nat := (r + 15) / 16 * 16
theorem and16 : ∀ r < 193, (r + 15) &&& 4294967280 = r16 r := by decide +kernel
theorem and21 : ∀ w < 16, (w * 2 ^ 21) &&& 6291456 = 2097152 * (w % 4) := by decide +kernel
theorem or20 : ∀ w < 4, ∀ c < 512, (2097152 * w + c) ||| 1048576 = 2097152 * w + (1048576 + c) := by decide +kernel
theorem or96 : ∀ q < 2, ∀ K < 32, (96 * q) ||| K = 96 * q + K := by decide +kernel
/-- The first row that a load at `K` asks for, or 0 where the tile has it not. -/
def rowK (w K r : Nat) : Nat := if 96 * ((w - 8) / 4) + K < r16 r then 96 * ((w - 8) / 4) + K else 0
theorem rowT4_eval {ρ : Valuation} {w K : Nat} (hw : ρ 284 = w) (h1 : 8 ≤ w) (h2 : w < 16) (hK : K ≤ 88) : (rowT4 K).eval ρ = 96 * ((w - 8) / 4) + K := by
  have e : (Term.binary (.mulLo 32) (.binary (.shr 32 false) (.binary (.add 32) (.var 284) (.lit 4294967288)) (.lit 2)) (.lit 96)).eval ρ = 96 * ((w - 8) / 4) := by
    simp only [Term.eval, op_add, op_mul, op_shr 32 _ 2 (by decide) (by decide), hw]; omega
  unfold rowT4
  cases h : Nat.beq K 0 with
  | true => rw [Nat.beq_eq] at h; subst h; exact e
  | false =>
    simp only [Bool.cond_false]
    cases h3 : Nat.blt K 32 with
    | true =>
      rw [Nat.blt_eq] at h3
      simp only [Bool.cond_true]
      rw [show ∀ a b : Term, (Term.binary (.or 32) a b).eval ρ = AluOp.apply (.or 32) [a.eval ρ, b.eval ρ] from fun _ _ => rfl, e, op_or]
      exact (congrArg (· % 2 ^ 32) (or96 ((w - 8) / 4) (by omega) K h3)).trans (Nat.mod_eq_of_lt (by omega))
    | false =>
      simp only [Bool.cond_false]
      rw [show ∀ a b : Term, (Term.binary (.add 32) a b).eval ρ = AluOp.apply (.add 32) [a.eval ρ, b.eval ρ] from fun _ _ => rfl, e, op_add]
      simp only [Term.eval]; omega
theorem ldT_eval {ρ : Valuation} {w r K : Nat} {b m : Bool} (hw : ρ 284 = w) (h1 : 8 ≤ w) (h2 : w < 16) (hr : ρ 27820 = r) (hr1 : r ≤ 192) (hK : K ≤ 88) :
    (ldT K b m).eval ρ = 2097152 * (w % 4) + ((if b then 1048576 else 0) + (192 * (ρ 144545 % 2) + rowK w K r)) := by
  have hrow := rowT4_eval (ρ := ρ) (K := K) hw h1 h2 hK
  have hr16 : r16 r ≤ 192 := by unfold r16; omega
  have hq : rowK w K r < r16 r ∨ rowK w K r = 0 := by unfold rowK; split <;> [exact .inl ‹_›; exact .inr rfl]
  have e1 : (Term.ternary .selp (rowT4 K) (.lit 0) (.binary (.setp .lt 32 false) (rowT4 K) (.binary (.and 32) (.binary (.add 32) (.var 27820) (.lit 15)) (.lit 4294967280)))).eval ρ = rowK w K r := by
    rw [show ∀ a b c : Term, (Term.ternary .selp a b (.binary (.setp .lt 32 false) a c)).eval ρ = AluOp.apply .selp [a.eval ρ, b.eval ρ, AluOp.apply (.setp .lt 32 false) [a.eval ρ, c.eval ρ]] from fun _ _ _ => rfl, hrow]
    simp only [Term.eval, op_sel, op_lt, op_and, op_add, hr]
    rw [Nat.mod_eq_of_lt (show r + 15 < 2 ^ 32 by omega), and16 r (by omega)]
    unfold rowK
    by_cases h : 96 * ((w - 8) / 4) + K < r16 r
    · rw [ite_eq_left h, ite_eq_left (show _ % _ < _ % _ % _ by omega)]; rfl
    · rw [ite_eq_right h, ite_eq_right (show ¬ _ % _ < _ % _ % _ by omega)]; rfl
  have e2 : (Term.ternary (.madLo 32) (.binary (.and 32) (.var 144545) (.lit 1)) (.lit 192) (.binary (.and 32) (.binary (.shl 32) (.var 284) (.lit 21)) (.lit 6291456))).eval ρ = 2097152 * (w % 4) + 192 * (ρ 144545 % 2) := by
    simp only [Term.eval, op_mad, op_and, Nat.and_one_is_mod, op_shl 32 _ 21 (by decide) (by decide), hw]
    rw [Nat.mod_eq_of_lt (show w * 2 ^ 21 < 2 ^ 32 by omega), and21 w h2]; omega
  have e3 : (bif m then Term.binary (.add 32) (Term.ternary (.madLo 32) (.binary (.and 32) (.var 144545) (.lit 1)) (.lit 192) (.binary (.and 32) (.binary (.shl 32) (.var 284) (.lit 21)) (.lit 6291456)))
      (Term.ternary .selp (rowT4 K) (.lit 0) (.binary (.setp .lt 32 false) (rowT4 K) (.binary (.and 32) (.binary (.add 32) (.var 27820) (.lit 15)) (.lit 4294967280)))) else .binary (.add 32)
      (Term.ternary .selp (rowT4 K) (.lit 0) (.binary (.setp .lt 32 false) (rowT4 K) (.binary (.and 32) (.binary (.add 32) (.var 27820) (.lit 15)) (.lit 4294967280)))) (Term.ternary (.madLo 32) (.binary (.and 32) (.var 144545) (.lit 1)) (.lit 192) (.binary (.and 32) (.binary (.shl 32) (.var 284) (.lit 21)) (.lit 6291456)))).eval ρ = 2097152 * (w % 4) + (192 * (ρ 144545 % 2) + rowK w K r) := by
    cases m <;> simp only [Bool.cond_true, Bool.cond_false] <;>
      rw [show ∀ a b : Term, (Term.binary (.add 32) a b).eval ρ = AluOp.apply (.add 32) [a.eval ρ, b.eval ρ] from fun _ _ => rfl, e1, e2, op_add] <;> omega
  unfold ldT
  cases b with
  | false => simp only [Bool.cond_false]; exact e3.trans (by simp)
  | true =>
    simp only [Bool.cond_true]
    rw [show ∀ a : Term, (Term.binary (.or 32) a (.lit 1048576)).eval ρ = AluOp.apply (.or 32) [a.eval ρ, 1048576] from fun _ => rfl]
    refine (congrArg (fun x => AluOp.apply (.or 32) [x, 1048576]) e3).trans ?_
    rw [op_or, or20 (w % 4) (Nat.mod_lt _ (by decide)) _ (by omega)]
    simp only [ite_true]; omega

/-- The lines behind which the epilogue and the matrix unit know their tasks. -/
theorem task_doms : domOk 3465 [(3466, 5763), (6492, 6502)] = true ∧ domOk 3438 [(3439, 5763), (6492, 6502)] = true ∧ domOk 2109 [(1974, 2094), (2110, 2377)] = true ∧ domOk 2101 [(1974, 2094), (2102, 2377)] = true := by decide +kernel
theorem at3465 : line 3465 = (none, .shfl .idx 2763 2764 (.reg 2747) (.imm 0) (.imm 31) (.imm 4294967295)) ∧ rd (bankAt 3465) (.reg 2747) = some (.var 27668) ∧ rd (bankAt 3465) (.imm 0) = some (.lit 0) ∧ sharedVar 27668 = true ∧ headOf 3465 ≤ 3436 ∧
    line 3441 = (some (2744, true), .bra 5767) ∧ look (bankAt 3441) 2744 = some (.binary (.setp .eq 32 false) (.var 27604) (.lit 0)) ∧ ans 3438 0 = 27604 ∧ ans 3446 0 = 27668 ∧ ans 3465 0 = 27820 := by decide +kernel
theorem at2109 : headOf 2109 ≤ 2103 ∧ line 2103 = (some (1613, true), .bra 2377) ∧ look (bankAt 2103) 1613 = some (.binary (.setp .eq 32 false) (.var 16908) (.lit 0)) ∧ ans 2101 0 = 16908 ∧ ans 2109 0 = 16972 := by decide +kernel

variable {k : Job} {C : Calls} {W : World k C} {t : Thread k} {i : Nat}
namespace World
theorem ep_K (hw : 8 ≤ wp t) : (lp t).K = 3436 := by unfold lp lpOf; rw [show Nat.beq (wp t) 4 = false from Bool.eq_false_iff.2 (fun h => by rw [Nat.beq_eq] at h; omega), show Nat.beq (wp t) 5 = false from Bool.eq_false_iff.2 (fun h => by rw [Nat.beq_eq] at h; omega), show Nat.beq (wp t) 6 = false from Bool.eq_false_iff.2 (fun h => by rw [Nat.beq_eq] at h; omega)]; rfl
theorem mm_K (hw : wp t = 6) (hr : rk t = 0) : (lp t).K = 2099 := by unfold lp lpOf; rw [hw, hr]; rfl

theorem win2 {a b c d q : Nat} : within [(a, b), (c, d)] q = true ↔ a ≤ q ∧ q < b ∨ c ≤ q ∧ q < d := by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]
theorem win1 {a b q : Nat} : within [(a, b)] q = true ↔ a ≤ q ∧ q < b := by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]

theorem posted_lt {c n x y : Nat} (h : W.Posted c n x y) : y < 2 ^ 32 := by
  obtain ⟨u, iu, -, -, -, -, -, -, T, tm, -, -, h⟩ := h
  rw [h]; exact Nat.mod_lt _ (by decide)

theorem half_tab : ((List.range 267).all fun m => within mmL.D (2110 + m) && decide (tab mmL.lK (2110 + m) = some 0)) = true ∧ ((List.range 2326).all fun m => within epL.D (3437 + m) && decide (tab epL.lK (3437 + m) = some 0)) = true ∧
    ((List.range 10).all fun m => within epL.D (6492 + m) && decide (tab epL.lK (6492 + m) = some 0)) = true := by decide +kernel
/-- The half of Tensor Memory of a round: the loops' counts, up to a multiple of 4. -/
theorem mat_half (hw : wp t = 6) (hr : rk t = 0) (hi : i ≤ (W.runs t).length) (h : 2110 ≤ W.pc t i ∧ W.pc t i < 2377) {n : Nat} (hn : rnd W t i = n + 1) : W.ρ t i 129187 % 4 = n % 4 := by
  have h1 := List.all_eq_true.1 half_tab.1 (W.pc t i - 2110) (List.mem_range.2 (by omega))
  rw [show 2110 + (W.pc t i - 2110) = W.pc t i by omega, Bool.and_eq_true, decide_eq_true_eq] at h1
  obtain ⟨m, h2, h3⟩ := grown mm_ok grow_mm h1.1 h1.2 (by unfold tlen; omega) hi rfl
  unfold rnd at hn; rw [mm_K hw hr] at hn
  have h2 : (cnt (W.st t) 2099 i : Int) = m + 1 + 0 := h2
  obtain rfl : m = n := by omega
  exact h3
theorem load_half (hw : 8 ≤ wp t) (hi : i ≤ (W.runs t).length) (h : 3437 ≤ W.pc t i ∧ W.pc t i < 5763 ∨ 6492 ≤ W.pc t i ∧ W.pc t i < 6502) {n : Nat} (hn : rnd W t i = n + 1) : W.ρ t i 144545 % 4 = n % 4 := by
  have h1 : (within epL.D (W.pc t i) && decide (tab epL.lK (W.pc t i) = some 0)) = true := by
    rcases h with h | h
    · have h1 := List.all_eq_true.1 half_tab.2.1 (W.pc t i - 3437) (List.mem_range.2 (by omega))
      rwa [show 3437 + (W.pc t i - 3437) = W.pc t i by omega] at h1
    · have h1 := List.all_eq_true.1 half_tab.2.2 (W.pc t i - 6492) (List.mem_range.2 (by omega))
      rwa [show 6492 + (W.pc t i - 6492) = W.pc t i by omega] at h1
  rw [Bool.and_eq_true, decide_eq_true_eq] at h1
  obtain ⟨m, h2, h3⟩ := grown ep_ok grow_ep h1.1 h1.2 (by unfold tlen; omega) hi rfl
  unfold rnd at hn; rw [ep_K hw] at hn
  have h2 : (cnt (W.st t) 3436 i : Int) = m + 1 + 0 := h2
  obtain rfl : m = n := by omega
  exact h3

/-- **What the matrix unit's task has for kind and rows.** -/
theorem mat_rows (TN : Sums W) (hw : wp t = 6) (hr : rk t = 0) (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (h : 2110 ≤ W.pc t i ∧ W.pc t i < 2377) :
    ∃ n, rnd W t i = n + 1 ∧ W.Posted t.1 n 5 (W.ρ t i 16972) ∧ 1 ≤ W.ρ t i 16972 ∧ W.ρ t i 16972 ≤ 192 ∧ W.Posted t.1 n 0 (W.ρ t i 16908) ∧ W.ρ t i 16908 ≠ 0 ∧ W.ρ t i 16908 < 2 ^ 32 := by
  have T := W.way t
  obtain ⟨-, -, d1, d2⟩ := task_doms
  obtain ⟨e0, e1, e2, e3, e4⟩ := at2109
  have hK := mm_K hw hr
  obtain ⟨n, h1, h2⟩ := word_seen (p := 2109) (x := 5) (m := 1) (a := 129185) (j := 0) (D := [(1974, 2094), (2110, 2377)]) (by decide) d1 (fun q h => by rw [win2] at h; unfold tlen; omega) (by decide) (by decide) (by decide) (by decide +kernel) (by rw [hK]; decide) hi hp (win2.2 (.inr h)) (by decide)
  obtain ⟨n', h3, h4⟩ := word_seen (p := 2101) (x := 0) (m := 1) (a := 129185) (j := 0) (D := [(1974, 2094), (2102, 2377)]) (by decide) d2 (fun q h => by rw [win2] at h; unfold tlen; omega) (by decide) (by decide) (by decide) (by decide +kernel) (by rw [hK]; decide) hi hp (win2.2 (by omega)) (by decide)
  obtain rfl : n = n' := by omega
  rw [e4] at h2; rw [e3] at h4
  obtain ⟨J, hJ, hJp, hin⟩ := T.since_dom d1 hi (win2.2 (.inr h)) (by unfold tlen; have : W.pc t i < 2377 := h.2; change W.pc t i < _; omega)
  have hJp : W.pc t J = 2109 := hJp
  have hne : W.ρ t i 16908 ≠ 0 := by
    have hc := T.passed1 (i := J) (p := 2109) (q := 2103) (r := 1613) (u := 2377) (by omega) hJp (by decide) e0 (by decide) e1 e2 (by decide +kernel)
    simp only [Term.eval, op_eq] at hc
    have e5 : W.ρ t i 16908 = W.ρ t J 16908 := by
      rw [← e3]
      refine T.hold_ans (by decide) (by decide) hJ.le hi fun m h5 h6 h7 => ?_
      rcases Nat.lt_or_ge J m with h8 | h8
      · have := win2.1 (hin m h8 h6.le); omega
      · rw [show m = J by omega, show (W.st t J).pc = 2109 from hJp] at h7; cases h7
    rw [e5]; intro h0; exact ite01 hc (by rw [h0])
  exact ⟨n, h1, h2, (rows_in TN h4 hne h2).1, (rows_in TN h4 hne h2).2, h4, hne, posted_lt h4⟩

/-- **What the epilogue's task has for rows.** -/
theorem load_rows (TN : Sums W) (hw : 8 ≤ wp t) (hi : i < (W.runs t).length) (hp : W.Past t i) (h : 3466 ≤ W.pc t i ∧ W.pc t i < 5763 ∨ 6492 ≤ W.pc t i ∧ W.pc t i < 6502) :
    ∃ n, rnd W t i = n + 1 ∧ W.Posted t.1 n 5 (W.ρ t i 27820) ∧ 1 ≤ W.ρ t i 27820 ∧ W.ρ t i 27820 ≤ 192 ∧ ∃ kd, W.Posted t.1 n 0 kd ∧ kd ≠ 0 := by
  have T := W.way t
  obtain ⟨d1, d2, -, -⟩ := task_doms
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10⟩ := at3465
  have hK := ep_K hw
  have hl : W.pc t i < tlen := by unfold tlen; omega
  -- the kind
  obtain ⟨n, h1, h2⟩ := word_seen (p := 3438) (x := 0) (m := 1) (a := 144544) (j := 0) (D := [(3439, 5763), (6492, 6502)]) (by decide) d2 (fun q h => by rw [win2] at h; unfold tlen; omega) (by decide) (by decide) (by decide) (by decide +kernel) (by rw [hK]; decide) hi.le hp (win2.2 (by omega)) (by decide)
  rw [l8] at h2
  obtain ⟨j, hj, hjp, hin⟩ := T.since_dom d1 hi.le (win2.2 h) hl
  have hjp : W.pc t j = 3465 := hjp
  have hjl : j < (W.runs t).length := by omega
  have stays : ∀ {K : Nat}, (K = 3438 ∨ K = 3436) → ∀ m, j ≤ m → m < i → (W.st t m).pc ≠ K := fun hK m h5 h6 h7 => by
    rcases Nat.lt_or_ge j m with h8 | h8
    · have := win2.1 (hin m h8 h6.le); omega
    · rw [show m = j by omega, show (W.st t j).pc = 3465 from hjp] at h7; omega
  have hrnd : rnd W t i = rnd W t j := cnt_idle hj.le fun m h5 h6 => by rw [hK]; exact stays (.inr rfl) m h5 h6
  have hne : W.ρ t i 27604 ≠ 0 := by
    have hc := T.passed1 (i := j) (p := 3465) (q := 3441) (r := 2744) (u := 5767) hjl.le hjp (by decide) (l5.trans (by decide)) (by decide) l6 l7 (by decide +kernel)
    simp only [Term.eval, op_eq] at hc
    have e5 : W.ρ t i 27604 = W.ρ t j 27604 := by
      rw [← l8]; exact T.hold_ans (by decide) (by decide) hj.le hi.le (stays (.inl rfl))
    rw [e5]; intro h0; exact ite01 hc (by rw [h0])
  -- the rows, read by each lane; the shuffle gives the first lane's
  obtain ⟨c1, c2, c3, c4⟩ := ans_seen W hjl hjp (q := 3446) (l5.trans (by decide)) (by decide)
  obtain ⟨n1, y, u, iu, e1, e2, e3⟩ := read_task (p := 3446) (x := 5) (m := 1) (a := 144544) (by decide) c1 (hp _ (by omega)) (hp.mono (by omega)) c3 (j := 0) (by decide) (dj := 2747) (by decide +kernel) (by decide)
  have hn1 : n1 = n := by
    have : rnd W t j = rnd W t (j - (3465 - 3446)) := cnt_idle (by omega) fun m g1 g2 => by
      obtain ⟨-, k2⟩ := T.stretch hjl.le hjp (by decide)
      have k3 := k2 (j - m) (by have : headOf 3465 ≤ 3436 := l5; omega)
      rw [show j - (j - m) = m by omega] at k3
      rw [k3, hK]; omega
    omega
  subst hn1
  have hy : W.ρ t j 27668 = y := by
    have := c4 0 (by decide)
    rw [l9] at this
    rw [this, show ((Instr.dsts (line 3446).2)[0]?) = some 2747 by decide +kernel, Option.bind_some, e2]; rfl
  obtain ⟨n2, ⟨w, i', w1, w2, w3, w4, w5, w6, w7, w8⟩, g5⟩ := shfl_idx hjl (hp.mono hj.le) (hp j hj) (by rw [hjp]; exact l1) (by decide) (by rw [hjp]; exact l2) (by rw [hjp]; exact l3) (by simp [Term.eval])
  have hs := same_at w1 w2 hjl w4 (hp.mono hj.le) w5 w7 (by rw [hjp, l1]; rfl) w6 l4
  have h5 : W.Posted t.1 n1 5 y := ⟨u, iu, e3⟩
  have hr := rows_in TN h2 hne h5
  have h9 : W.ρ t i 27820 = y := by
    rw [← l10, T.hold_ans (K := 3465) (k := 0) (i := j + 1) (by decide) (by decide) hj hi.le fun m h5 h6 h7 => by
      have := win2.1 (hin m h5 h6.le); omega]
    rw [ans_is W hjl (by decide) (by rw [hjp]; decide), hjp, l1]
    change ((W.st t (j + 1)).regs 2763).getD 0 = _
    rw [g5, w8]
    change (W.ρ w i' 27668) % 2 ^ 32 = _
    rw [← hs, hy]; omega
  rw [h9]
  exact ⟨n1, h1, h5, hr.1, hr.2, _, h2, hne⟩
end World
end Lachesis.MegaMoeEightGpus
