import Kernels.MegaMoe.TaskV

/-! # The last part copies its rows from the buffer

Only lane 0 of a warp reads an expert's word, so the ballot is 0 or 1, and the row is copied from the first of two places. -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

theorem late_edges : predT 5460 = [5456, 5459] ∧ (160672, some (Term.lit 4294967295)) ∈ edge 5456 5460 ∧ line 5456 = (some (4969, true), .bra 5460) ∧ look (bankAt 5456) 4969 = some (.binary (.setp .ne 32 false) (.unary .mov (.var 2)) (.lit 0)) ∧ headOf 5459 ≤ 5456 ∧ headOf 5463 = 5460 := by decide +kernel
theorem late_vote : line 5463 = (none, .vote .ballot 4976 (.reg 4974) false (.reg 4975)) ∧ rd (bankAt 5463) (.reg 4974) = some (.binary (.setp .gt 32 true) (.var 160672) (.lit 4294967295)) := by decide +kernel
theorem late_heads : predT 5483 = [5481, 5482] ∧ predT 5514 = [5479, 5513] ∧ predT 5582 = [5581, 5805] ∧ predT 5590 = [5588, 5589] ∧ predT 5620 = [5586, 5619] ∧ headOf 5481 ≤ 5479 ∧ headOf 5482 ≤ 5479 ∧ headOf 5588 ≤ 5586 ∧ headOf 5589 ≤ 5586 := by decide +kernel
theorem late_puts : (161184, some (Term.lit 0)) ∈ edge 5482 5483 ∧ (161696, some (Term.var 43804)) ∈ edge 5479 5514 ∧ (161696, some (Term.binary (.xor 32) (.binary (.shl 32) (.lit 1) (.var 161184)) (.var 43804))) ∈ edge 5513 5514 ∧ (162018, some (Term.var 161696)) ∈ edge 5581 5582 ∧ (162018, some (Term.var 162721)) ∈ edge 5805 5582 ∧ (162721, some (Term.var 162018)) ∈ edge 5586 5620 := by decide +kernel
theorem late_tests : (line 5479 = (some (4989, true), .bra 5514) ∧ look (bankAt 5479) 4989 = some (.binary (.setp .eq 32 false) (.var 43804) (.lit 0))) ∧ (line 5481 = (some (4990, true), .bra 5483) ∧ look (bankAt 5481) 4990 = some (.binary (.setp .ne 32 false) (.var 43804) (.lit 1))) ∧
    (line 5586 = (some (5083, true), .bra 5620) ∧ look (bankAt 5586) 5083 = some (.binary (.setp .eq 32 false) (.var 162018) (.lit 0))) := by decide +kernel
theorem late_doms : domOk 5483 [(5484, 5514)] = true ∧ domOk 5590 [(5591, 5620)] = true := by decide +kernel
theorem minus_one : AluOp.apply (.setp .gt 32 true) [4294967295, 4294967295] = 0 := by decide +kernel
theorem shl_zero : AluOp.apply (.shl 32) [1, 0] = 1 := by decide +kernel

theorem ballot_first {ins : Offers} (h : ∀ q : Fin 32, q ≠ 0 → (ins q).any (·.arg != 0) = false) : voteOf .ballot ins ≤ 1 := by
  cases h0 : (ins 0).any (·.arg != 0) with
  | true =>
    rw [ballot_is 0 fun q => ?_]
    · decide
    · by_cases hq : q = 0
      · rw [hq, h0]; rfl
      · rw [h q hq]; simp [hq]
  | false =>
    unfold voteOf
    rw [show (fun k => (ins k).any (·.arg != 0)) = fun _ => false from funext fun q => by by_cases hq : q = 0 <;> [rw [hq, h0]; exact h q hq]]
    simp

namespace World
theorem late_ballot {t : Thread k} : ∀ i ≤ (W.runs t).length, W.Past t i → W.ρ t i 43804 ≤ 1 := by
  intro i
  induction i with
  | zero => intro _ _; rw [zero_at W t (by decide)]; decide
  | succ j ih =>
    intro hj hp
    have hj : j < (W.runs t).length := hj
    have hpj := hp.mono (Nat.le_succ j)
    by_cases hc : W.ρ t (j + 1) 43804 = W.ρ t j 43804
    · rw [hc]; exact ih hj.le hpj
    · obtain ⟨c1, c2, c3⟩ := ans_change W hj (by decide) hc
      have hpc : W.pc t j = 5463 := by unfold ans at c1 c2; omega
      obtain ⟨ins, g1, g2⟩ := vote_all hj hpj (hp j (Nat.lt_succ_self j)) (by rw [hpc]; exact late_vote.1) (by rw [hpc]; exact late_vote.2)
      rw [hpc] at c3
      rw [c3, late_vote.1]
      change ((W.st t (j + 1)).regs 4976).getD 0 ≤ 1
      rw [g1, Option.getD_some]
      refine ballot_first fun q hq => ?_
      obtain ⟨n, ⟨u, i', -, -, d3, d4, d5, -, d7, d8⟩, d9⟩ := g2 q
      rw [d9, d8, bne_eq_false_iff_eq]
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := late_edges
      obtain ⟨g1, g⟩ := at_head W d4.le (d7.trans hpc) (by decide) a6 (by decide)
      obtain ⟨m, hm⟩ : ∃ m, i' - (5463 - 5460) = m + 1 := by
        cases h : i' - (5463 - 5460) with
        | zero => rw [h] at g1; exact absurd ((W.way u).pc0.symm.trans g1) (by decide)
        | succ m => exact ⟨m, rfl⟩
      rw [hm] at g1 g
      have hml : m < (W.runs u).length := by omega
      have hpr := came_from W hml g1 (by decide) (by decide +kernel)
      rw [a1] at hpr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
      have hln : W.ρ u m 2 = ln u := ln_num hml.le
      have h32 := ln_lt u
      have hq0 : ln u ≠ 0 := fun h => hq (Fin.ext (d3.symm.trans h))
      rcases hpr with h | h
      · have e1 : W.ρ u (m + 1) 160672 = 4294967295 := edge_far W hml h g1 rfl a2 rfl
        simp only [Term.eval, g 160672 (.inl (by decide)), e1, minus_one]
      · exfalso
        have hb := (W.way u).passed1 (i := m) (p := 5459) (q := 5456) (r := 4969) (u := 5460) hml.le h (by decide) a5 (by decide) a3 a4 (by decide)
        simp only [Term.eval, op_mov, hln, op_ne] at hb
        rw [ite_eq_left (by omega)] at hb; cases hb

/-- Up to the first copy the ballot is 1. -/
theorem late_one {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hr : 5484 ≤ W.pc t i ∧ W.pc t i < 5514) : W.ρ t i 43804 = 1 := by
  have T := W.way t
  obtain ⟨j, hj, hK, hs⟩ := T.since_dom late_doms.1 hi.le (by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; exact hr) (T.pc_lt hi)
  have hK : W.pc t j = 5483 := hK
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := by
    cases j with
    | zero => exact absurd (T.pc0.symm.trans hK) (by decide)
    | succ m => exact ⟨m, rfl⟩
  have hm : m < (W.runs t).length := by omega
  have hpr := came_from W hm hK (by decide) (by decide +kernel)
  obtain ⟨a1, -, -, -, -, a6, a7, -, -⟩ := late_heads
  rw [a1] at hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
  obtain ⟨⟨b1, b2⟩, -, -⟩ := late_tests
  have hne : W.ρ t m 43804 ≠ 0 := by
    rcases hpr with h | h
    · have := T.passed1 (i := m) (p := 5481) (q := 5479) (r := 4989) (u := 5514) hm.le h (by decide) a6 (by decide) b1 b2 (by decide)
      simp only [Term.eval, op_eq] at this; exact eq0_no this
    · have := T.passed1 (i := m) (p := 5482) (q := 5479) (r := 4989) (u := 5514) hm.le h (by decide) a7 (by decide) b1 b2 (by decide)
      simp only [Term.eval, op_eq] at this; exact eq0_no this
  have hle := late_ballot m hm.le (hp.mono (by omega))
  have e1 : W.ρ t i 43804 = W.ρ t m 43804 := T.hold_ans (K := 5463) (k := 0) (by decide) (by decide) (by omega) hi.le fun q h1 h2 h3 => by
    rcases Nat.lt_or_ge (m + 1) q with h4 | h4
    · have := hs q h4 h2.le; rw [h3] at this; revert this; decide
    · have : q = m ∨ q = m + 1 := by omega
      rcases this with rfl | rfl
      · rcases hpr with h | h <;> rw [show (W.st t q).pc = _ from h] at h3 <;> cases h3
      · rw [show (W.st t (m + 1)).pc = _ from hK] at h3; cases h3
  rw [e1]; omega

/-- The first of two places is copied from. -/
theorem late_place {t : Thread k} : ∀ i ≤ (W.runs t).length, W.Past t i → W.ρ t i 161184 = 0 := by
  intro i
  induction i with
  | zero => intro _ _; exact zero_at W t (by decide)
  | succ j ih =>
    intro hj hp
    have hj : j < (W.runs t).length := hj
    have hpj := hp.mono (Nat.le_succ j)
    by_cases hq : W.pc t (j + 1) = 5483
    · have hpr := came_from W hj hq (by decide) (by decide +kernel)
      obtain ⟨a1, -, -, -, -, a6, a7, -, -⟩ := late_heads
      rw [a1] at hpr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
      obtain ⟨⟨b1, b2⟩, ⟨b3, b4⟩, -⟩ := late_tests
      rcases hpr with h | h
      · exfalso
        have h1 := (W.way t).passed1 (i := j) (p := 5481) (q := 5479) (r := 4989) (u := 5514) hj.le h (by decide) a6 (by decide) b1 b2 (by decide)
        have h2 := (took_br hj h b3 b4).1 (by rw [hq]; decide)
        have h3 := late_ballot j hj.le hpj
        simp only [Term.eval, op_eq] at h1
        have h1 := eq0_no h1
        simp only [Term.eval, op_ne] at h2
        rw [ite_eq_right (by rw [show W.ρ t j 43804 = 1 by omega]; simp)] at h2; exact h2 rfl
      · exact edge_far W hj h hq rfl late_puts.1 rfl
    · rw [by_contra fun h => hq (head_change W hj (by decide) (by decide +kernel) h)]; exact ih hj.le hpj

theorem late_none {t : Thread k} : ∀ i ≤ (W.runs t).length, W.Past t i → W.ρ t i 161696 = 0 := by
  intro i
  induction i with
  | zero => intro _ _; exact zero_at W t (by decide)
  | succ j ih =>
    intro hj hp
    have hj : j < (W.runs t).length := hj
    have hpj := hp.mono (Nat.le_succ j)
    by_cases hq : W.pc t (j + 1) = 5514
    · have hpr := came_from W hj hq (by decide) (by decide +kernel)
      obtain ⟨-, a2, -⟩ := late_heads
      rw [a2] at hpr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
      obtain ⟨⟨b1, b2⟩, -, -⟩ := late_tests
      rcases hpr with h | h
      · have e1 : W.ρ t (j + 1) 161696 = W.ρ t j 43804 := edge_far W hj h hq rfl late_puts.2.1 (by decide)
        have h2 := (took_br hj h b1 b2).1 (by rw [hq]; decide)
        have h3 := late_ballot j hj.le hpj
        simp only [Term.eval, op_eq] at h2
        rw [e1]
        by_contra hc
        rw [ite_eq_right (by omega)] at h2; exact h2 rfl
      · have e1 := edge_far W hj h hq rfl late_puts.2.2.1 (by decide)
        rw [e1]
        simp only [Term.eval, late_place j hj.le hpj, late_one hj hpj (by rw [h]; decide), shl_zero, op_xor]; decide
    · rw [by_contra fun h => hq (head_change W hj (by decide) (by decide +kernel) h)]; exact ih hj.le hpj

/-- No second row is there to copy. -/
theorem late_done {t : Thread k} : ∀ i ≤ (W.runs t).length, W.Past t i → W.ρ t i 162018 = 0 ∧ W.ρ t i 162721 = 0 ∧ ¬(5591 ≤ W.pc t i ∧ W.pc t i < 5620) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro hi hp
  have T := W.way t
  have dead : ∀ {i'}, i' ≤ i → i' ≤ (W.runs t).length → 5591 ≤ W.pc t i' ∧ W.pc t i' < 5620 → False := fun {i'} hii hil hr => by
    obtain ⟨j, hj, hK, -⟩ := T.since_dom late_doms.2 hil (by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; exact hr) (by change W.pc t i' < len; unfold len; omega)
    have hK : W.pc t j = 5590 := hK
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := by
      cases j with
      | zero => exact absurd (T.pc0.symm.trans hK) (by decide)
      | succ m => exact ⟨m, rfl⟩
    have hm : m < (W.runs t).length := by omega
    have hpr := came_from W hm hK (by decide) (by decide +kernel)
    obtain ⟨-, -, -, a4, -, -, -, a8, a9⟩ := late_heads
    rw [a4] at hpr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
    obtain ⟨-, -, b1, b2⟩ := late_tests
    have h0 := (ih m (by omega) hm.le (hp.mono (by omega))).1
    rcases hpr with h | h
    · have := T.passed1 (i := m) (p := 5588) (q := 5586) (r := 5083) (u := 5620) hm.le h (by decide) a8 (by decide) b1 b2 (by decide)
      simp only [Term.eval, op_eq] at this; exact eq0_no this h0
    · have := T.passed1 (i := m) (p := 5589) (q := 5586) (r := 5083) (u := 5620) hm.le h (by decide) a9 (by decide) b1 b2 (by decide)
      simp only [Term.eval, op_eq] at this; exact eq0_no this h0
  refine ⟨?_, ?_, fun h => dead le_rfl hi h⟩
  · cases i with
    | zero => exact zero_at W t (by decide)
    | succ j =>
      have hj : j < (W.runs t).length := hi
      have hpj := hp.mono (Nat.le_succ j)
      by_cases hq : W.pc t (j + 1) = 5582
      · have hpr := came_from W hj hq (by decide) (by decide +kernel)
        rw [late_heads.2.2.1] at hpr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
        rcases hpr with h | h
        · have e1 : W.ρ t (j + 1) 162018 = W.ρ t j 161696 := edge_far W hj h hq rfl late_puts.2.2.2.1 (by decide)
          rw [e1]; exact late_none j hj.le hpj
        · have e1 : W.ρ t (j + 1) 162018 = W.ρ t j 162721 := edge_far W hj h hq rfl late_puts.2.2.2.2.1 (by decide)
          rw [e1]; exact (ih j (Nat.lt_succ_self j) hj.le hpj).2.1
      · rw [by_contra fun h => hq (head_change W hj (by decide) (by decide +kernel) h)]; exact (ih j (Nat.lt_succ_self j) hj.le hpj).1
  · cases i with
    | zero => exact zero_at W t (by decide)
    | succ j =>
      have hj : j < (W.runs t).length := hi
      have hpj := hp.mono (Nat.le_succ j)
      by_cases hq : W.pc t (j + 1) = 5620
      · have hpr := came_from W hj hq (by decide) (by decide +kernel)
        rw [late_heads.2.2.2.2.1] at hpr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
        rcases hpr with h | h
        · have e1 : W.ρ t (j + 1) 162721 = W.ρ t j 162018 := edge_far W hj h hq rfl late_puts.2.2.2.2.2 (by decide)
          rw [e1]; exact (ih j (Nat.lt_succ_self j) hj.le hpj).1
        · exact (dead (Nat.le_succ j) hj.le (by rw [h]; decide)).elim
      · rw [by_contra fun h => hq (head_change W hj (by decide) (by decide +kernel) h)]; exact (ih j (Nat.lt_succ_self j) hj.le hpj).2.1
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.late_done
