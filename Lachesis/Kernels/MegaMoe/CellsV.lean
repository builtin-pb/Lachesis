import Kernels.MegaMoe.CellsU
import Kernels.MegaMoe.CellsH
import Kernels.MegaMoe.StageK
import Kernels.MegaMoe.LoadK

/-! # What a load, a product and a copy of scales do to the cells: rounds and columns -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

/-- Rows up to a multiple of 16. -/
def r16 (r : Nat) : Nat := (r + 15) / 16 * 16
theorem and16 : ∀ r < 241, (r + 15) &&& 4294967280 = r16 r := by decide +kernel
theorem and21 : ∀ w < 16, (w * 2 ^ 21) &&& 6291456 = 2097152 * (w % 4) := by decide +kernel
theorem or20 : ∀ w < 4, ∀ c < 512, (2097152 * w + c) ||| 1048576 = 2097152 * w + (1048576 + c) := by decide +kernel
/-- The first row that a load at `K` asks for, or 0 where the tile has it not. -/
def rowK (w K r : Nat) : Nat := if 120 * ((w - 8) / 4) + K < r16 r then 120 * ((w - 8) / 4) + K else 0
theorem rowT4_eval {ρ : Valuation} {w K : Nat} (hw : ρ 284 = w) (h1 : 8 ≤ w) (h2 : w < 16) (hK : K ≤ 112) : (rowT4 K).eval ρ = 120 * ((w - 8) / 4) + K := by
  have e : (Term.binary (.mulLo 32) (.binary (.shr 32 false) (.binary (.add 32) (.var 284) (.lit 4294967288)) (.lit 2)) (.lit 120)).eval ρ = 120 * ((w - 8) / 4) := by
    simp only [Term.eval, op_add, op_mul, op_shr 32 _ 2 (by decide) (by decide), hw]; omega
  unfold rowT4
  cases h : Nat.beq K 0 with
  | true => rw [Nat.beq_eq] at h; subst h; exact e
  | false =>
    simp only [Bool.cond_false]
    rw [show ∀ a b : Term, (Term.binary (.add 32) a b).eval ρ = AluOp.apply (.add 32) [a.eval ρ, b.eval ρ] from fun _ _ => rfl, e, op_add]
    simp only [Term.eval]; omega
theorem ldT_eval {ρ : Valuation} {w r K : Nat} {b m : Bool} (hw : ρ 284 = w) (h1 : 8 ≤ w) (h2 : w < 16) (hr : ρ 23676 = r) (hr1 : r ≤ 240) (hK : K ≤ 112) :
    (ldT K b m).eval ρ = 2097152 * (w % 4) + ((if b then 1048576 else 0) + (240 * (ρ 140449 % 2) + rowK w K r)) := by
  have hrow := rowT4_eval (ρ := ρ) (K := K) hw h1 h2 hK
  have hr16 : r16 r ≤ 240 := by unfold r16; omega
  have hq : rowK w K r < r16 r ∨ rowK w K r = 0 := by unfold rowK; split <;> [exact .inl ‹_›; exact .inr rfl]
  have e1 : (Term.ternary .selp (rowT4 K) (.lit 0) (.binary (.setp .lt 32 false) (rowT4 K) (.binary (.and 32) (.binary (.add 32) (.var 23676) (.lit 15)) (.lit 4294967280)))).eval ρ = rowK w K r := by
    rw [show ∀ a b c : Term, (Term.ternary .selp a b (.binary (.setp .lt 32 false) a c)).eval ρ = AluOp.apply .selp [a.eval ρ, b.eval ρ, AluOp.apply (.setp .lt 32 false) [a.eval ρ, c.eval ρ]] from fun _ _ _ => rfl, hrow]
    simp only [Term.eval, op_sel, op_lt, op_and, op_add, hr]
    rw [Nat.mod_eq_of_lt (show r + 15 < 2 ^ 32 by omega), and16 r (by omega)]
    unfold rowK
    by_cases h : 120 * ((w - 8) / 4) + K < r16 r
    · rw [ite_eq_left h, ite_eq_left (show _ % _ < _ % _ % _ by omega)]; rfl
    · rw [ite_eq_right h, ite_eq_right (show ¬ _ % _ < _ % _ % _ by omega)]; rfl
  have e2 : (Term.ternary (.madLo 32) (.binary (.and 32) (.var 140449) (.lit 1)) (.lit 240) (.binary (.and 32) (.binary (.shl 32) (.var 284) (.lit 21)) (.lit 6291456))).eval ρ = 2097152 * (w % 4) + 240 * (ρ 140449 % 2) := by
    simp only [Term.eval, op_mad, op_and, Nat.and_one_is_mod, op_shl 32 _ 21 (by decide) (by decide), hw]
    rw [Nat.mod_eq_of_lt (show w * 2 ^ 21 < 2 ^ 32 by omega), and21 w h2]; omega
  have e3 : (bif m then Term.binary (.add 32) (Term.ternary (.madLo 32) (.binary (.and 32) (.var 140449) (.lit 1)) (.lit 240) (.binary (.and 32) (.binary (.shl 32) (.var 284) (.lit 21)) (.lit 6291456)))
      (Term.ternary .selp (rowT4 K) (.lit 0) (.binary (.setp .lt 32 false) (rowT4 K) (.binary (.and 32) (.binary (.add 32) (.var 23676) (.lit 15)) (.lit 4294967280)))) else .binary (.add 32)
      (Term.ternary .selp (rowT4 K) (.lit 0) (.binary (.setp .lt 32 false) (rowT4 K) (.binary (.and 32) (.binary (.add 32) (.var 23676) (.lit 15)) (.lit 4294967280)))) (Term.ternary (.madLo 32) (.binary (.and 32) (.var 140449) (.lit 1)) (.lit 240) (.binary (.and 32) (.binary (.shl 32) (.var 284) (.lit 21)) (.lit 6291456)))).eval ρ = 2097152 * (w % 4) + (240 * (ρ 140449 % 2) + rowK w K r) := by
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

theorem dom2947 : domOk 2947 [(2948, 4899), (4899, 5391)] = true := by decide +kernel
theorem at2947 : line 2947 = (none, .shfl .idx 2307 2308 (.reg 2291) (.imm 0) (.imm 31) (.imm 4294967295)) ∧ rd (bankAt 2947) (.reg 2291) = some (.var 23524) ∧ rd (bankAt 2947) (.imm 0) = some (.lit 0) ∧ sharedVar 23524 = true ∧ headOf 2947 ≤ 2918 ∧
    line 2923 = (some (2288, true), .bra 5395) ∧ look (bankAt 2923) 2288 = some (.binary (.setp .eq 32 false) (.var 23460) (.lit 0)) := by decide +kernel

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}
namespace World
/-- **What the epilogue's task has for rows.** -/
theorem load_rows {N : Nat → Nat} (TN : Totals W N) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : 2948 ≤ W.pc t i ∧ W.pc t i < 5391) (hw : 8 ≤ wp t) :
    ∃ n, rnd W t i = n + 1 ∧ Posted W t.1 n 5 (W.ρ t i 23676) ∧ 1 ≤ W.ρ t i 23676 ∧ W.ρ t i 23676 ≤ 240 ∧ ∃ kd, Posted W t.1 n 0 kd ∧ kd ≠ 0 := by
  have T := W.way t
  have hin : within [(2948, 4899), (4899, 5391)] (W.st t i).pc = true := by
    have h : 2948 ≤ (W.st t i).pc ∧ (W.st t i).pc < 5391 := h
    simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; omega
  obtain ⟨j, hj, hK, hs⟩ := T.since_dom dom2947 hi.le hin (T.pc_lt hi)
  have hK : W.pc t j = 2947 := hK
  have hjl : j < (W.runs t).length := by omega
  have hpj : W.Past t (j + 1) := hp.mono hj
  have hpj' := hpj.mono (Nat.le_succ j)
  obtain ⟨l1, l2, l3, l4, l5, l6, l7⟩ := at2947
  have hl : (lp t).K = 2918 := by unfold lp lpOf; rw [show Nat.beq (wp t) 4 = false from Bool.eq_false_iff.2 (fun h => by rw [Nat.beq_eq] at h; omega), show Nat.beq (wp t) 5 = false from Bool.eq_false_iff.2 (fun h => by rw [Nat.beq_eq] at h; omega), show Nat.beq (wp t) 6 = false from Bool.eq_false_iff.2 (fun h => by rw [Nat.beq_eq] at h; omega)]; rfl
  -- the two words, read by the lane itself
  obtain ⟨c1, c2, c3, c4⟩ := ans_seen W hjl hK (q := 2928) (l5.trans (by decide)) (by decide)
  obtain ⟨b1, b2, b3, b4⟩ := ans_seen W hjl hK (q := 2920) (l5.trans (by decide)) (by decide)
  obtain ⟨n, y, u, iu, e1, e2, e3⟩ := read_task (p := 2928) (x := 5) (m := 1) (a := 140448) (by decide) c1 (hpj' _ c2) (hpj'.mono c2.le) c3 (j := 0) (by decide) (dj := 2291) rfl (by decide)
  obtain ⟨n0, y0, u0, iu0, f1, f2, f3⟩ := read_task (p := 2920) (x := 0) (m := 1) (a := 140448) (by decide) b1 (hpj' _ b2) (hpj'.mono b2.le) b3 (j := 0) (by decide) (dj := 2286) rfl (by decide)
  have stay : ∀ {q}, 2918 < q → q < 2947 → rnd W t j = rnd W t (j - (2947 - q)) := fun {q} h1 h2 => by
    refine cnt_same (by omega) fun m g1 g2 => ?_
    obtain ⟨-, k2⟩ := T.stretch hjl.le hK (by decide)
    have k3 := k2 (j - m) (by omega)
    rw [show j - (j - m) = m by omega] at k3
    rw [k3, hl]; omega
  have hy : W.ρ t j 23524 = y := by
    have := c4 0 (by decide)
    rw [show ans 2928 0 = 23524 from rfl] at this
    rw [this]; change ((W.st t (j - (2947 - 2928) + 1)).regs 2291).getD 0 = _
    rw [e2]; rfl
  have hy0 : W.ρ t j 23460 = y0 := by
    have := b4 0 (by decide)
    rw [show ans 2920 0 = 23460 from rfl] at this
    rw [this]; change ((W.st t (j - (2947 - 2920) + 1)).regs 2286).getD 0 = _
    rw [f2]; rfl
  have r1 := stay (q := 2928) (by decide) (by decide)
  have r0 := stay (q := 2920) (by decide) (by decide)
  obtain rfl : n = n0 := by omega
  obtain ⟨rfl, rfl⟩ := told_one e3 f3
  have hc := T.passed1 (i := j) (p := 2947) (q := 2923) (r := 2288) (u := 5395) hjl.le hK (by decide) (l5.trans (by decide)) (by decide) l6 l7 (by decide)
  simp only [Term.eval, op_eq] at hc
  have hne : y0 ≠ 0 := by rw [← hy0]; exact eq0_no hc
  have hrows := word_rows TN.toLanes f3 e3 hne
  -- the shuffle gives the first lane's, which is the lane's own
  obtain ⟨n1, ⟨w, i', w1, w2, w3, w4, w5, w6, w7, w8⟩, g5⟩ := shfl_idx hjl hpj' (hpj j (Nat.lt_succ_self j)) (by rw [hK]; exact l1) (by decide) (by rw [hK]; exact l2) (by rw [hK]; exact l3) (by simp [Term.eval])
  obtain ⟨⟨hT, -⟩, -⟩ := (prem W).meet ⟨w1.symm, w2.symm⟩ hjl w4 hpj' w5 (W.clean hpj') (W.clean w5) (by rw [hK, l1]; rfl) (by rw [w7, hK, l1]; rfl) trivial w6.symm
  have h9 : W.ρ t (j + 1) 23676 = y := by
    rw [ans_is W hjl (by decide) (by rw [hK]; decide), hK]
    change ((W.st t (j + 1)).regs 2307).getD 0 = _
    rw [g5, w8]
    change (W.ρ w i' 23524) % 2 ^ 32 = _
    rw [← hT.same _ l4, hy]; omega
  have hk : W.ρ t i 23676 = W.ρ t (j + 1) 23676 := kept W (H := 0) (p := 2947) hj hi.le hs (by decide) (by decide)
  rw [hk, h9]
  refine ⟨n, ?_, ⟨_, _, e3⟩, hrows.1, hrows.2, y0, ⟨_, _, f3⟩, hne⟩
  rw [← e1, ← r1]
  refine cnt_same hj.le fun m h1 h2 => ?_
  rw [hl]
  rcases Nat.eq_or_lt_of_le h1 with rfl | h3
  · rw [show (W.st t j).pc = 2947 from hK]; decide
  · intro h4
    have := hs m h3 h2.le
    rw [show (W.st t m).pc = 2918 from h4] at this; cases this
end World
end Lachesis.MegaMoe
