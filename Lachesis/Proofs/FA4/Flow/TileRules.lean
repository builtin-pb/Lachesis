import Proofs.FA4.Flow.Variables

namespace Lachesis.FA4.Cut

open Lachesis.Front Lachesis.Flow

private theorem div_rules {ℓ : KLaunch} {d : KDecoded} (hc : Contract ℓ d)
    {v : Nat → Nat} {o w : Nat} (hw : w < 2 ^ 31)
    (hwork : valuation ℓ v (o+1) = w)
    (hquery : valuation ℓ v (o+6) = query ℓ w)
    (hhead : valuation ℓ v (o+7) = head ℓ w)
    (hbatch : valuation ℓ v (o+8) = batch ℓ w)
    (hquot : valuation ℓ v (o+9) = w / blocks ℓ) :
    Rules.Correct (valuation ℓ v) (divRules o) := by
  have first (flip : Bool) := divide_index hc.dividers.1
    (ρ := valuation ℓ v) (n := .var (o+1)) (m := paramTerm 3407876 0 4)
    (a := paramTerm 3407880 0 1) (b := paramTerm 3407880 1 1) (d := paramTerm 3407872 0 4)
    (by simpa only [Term.eval, hwork] using hw)
    (eval_param ..) (eval_param ..) (eval_param ..) (eval_param ..) flip
  have hq : (Term.var (o+9)).eval (valuation ℓ v) < 2 ^ 31 := by
    rw [Term.eval, hquot]
    exact (Nat.div_le_self w (blocks ℓ)).trans_lt hw
  have second := divide_index hc.dividers.2
    (ρ := valuation ℓ v) (n := .var (o+9)) (m := paramTerm 3932164 0 4)
    (a := paramTerm 3932168 0 1) (b := paramTerm 3932168 1 1) (d := paramTerm 3932160 0 4)
    hq (eval_param ..) (eval_param ..) (eval_param ..) (eval_param ..) false
  have quotient : (Term.var (o+9)).eval (valuation ℓ v) =
      (Term.var (o+1)).eval (valuation ℓ v) / blocks ℓ := by
    simp only [Term.eval, hquot, hwork]
  have batchQuotient : (Term.var (o+8)).eval (valuation ℓ v) =
      (Term.var (o+9)).eval (valuation ℓ v) / heads ℓ := by
    simp only [Term.eval, hbatch, hquot, batch]
  intro z hz
  simp only [divRules, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · exact (first true).1.trans quotient.symm
  · exact (first false).1.trans quotient.symm
  · simpa only [Term.eval, hwork, hquery, query, blocks] using (first false).2 _ quotient
  · exact second.1.trans batchQuotient.symm
  · simpa only [Term.eval, hquot, hhead, head, heads] using second.2 _ batchQuotient

theorem tile_rules {ℓ : KLaunch} {d : KDecoded} (hc : Contract ℓ d) {c i : Nat}
    (hcta : c < ℓ.grid.1) (hi : i ≤ passes ℓ c) (base j : Nat) :
    Rules.Correct (env ℓ base c i j) (startRules (decide (i < passes ℓ c))) ∧
    (i < passes ℓ c → Rules.Correct (env ℓ base c i j) (stepRules (decide (i+1 < passes ℓ c)))) := by
  have hw := hc.work_signed hi hcta
  have ht : tiles ℓ < 2 ^ 31 := (Nat.lt_add_of_pos_right hc.admits.x_pos.1).trans_le hc.schedule
  have signed {n : Nat} (hn : n < 2 ^ 31) : toInt 32 n = (n : Int) := by
    have hn' : n < 2 ^ 32 := hn.trans (by decide)
    simp only [toInt, Nat.mod_eq_of_lt hn', show 32 - 1 = 31 by decide, ite_eq_left hn]
  constructor
  · intro z hz
    simp only [startRules, List.mem_cons] at hz
    rcases hz with rfl | hz
    · simp only [Term.eval, env, eval_param]
      change (AluOp.setp .ge 32 true).apply [work ℓ c i, tiles ℓ] = _
      simp only [AluOp.apply, Cmp.on, Cmp.test, ite_true, signed hw, signed ht, Int.ofNat_le, ← hc.work_lt]
      by_cases h : work ℓ c i < tiles ℓ
      · simp [h, Nat.not_le_of_lt h]
      · simp [h, Nat.le_of_not_gt h]
    · exact div_rules hc hw rfl rfl rfl rfl rfl z hz
  · intro hactive z hz
    have hnext := hc.work_signed hactive hcta
    simp only [stepRules, List.mem_cons] at hz
    rcases hz with rfl | rfl | hz
    · change (work ℓ c i + ℓ.grid.1) % 2 ^ 32 = work ℓ c (i+1)
      rw [← work_succ, Nat.mod_eq_of_lt (hnext.trans (by decide))]
    · simp only [Term.eval, env, eval_param]
      change (AluOp.setp .lt 32 true).apply [work ℓ c (i+1), tiles ℓ] = _
      simp only [AluOp.apply, Cmp.on, Cmp.test, ite_true, signed hnext, signed ht, Int.ofNat_lt, hc.work_lt]
      by_cases h : i+1 < passes ℓ c <;> simp [h]
    · exact div_rules hc hnext rfl rfl rfl rfl rfl z hz

end Lachesis.FA4.Cut
