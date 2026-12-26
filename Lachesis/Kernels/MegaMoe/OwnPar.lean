import Kernels.MegaMoe.OwnTurn

/-! # The phase that a warp's lanes keep of their barrier -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

theorem par_heads : predT 395 = [394, 851] ∧ predT 849 = [681, 848] ∧ headOf 851 = 849 ∧ headOf 848 = 846 ∧ headOf 847 = 846 ∧
    (105124, some (Term.lit 0)) ∈ edge 394 395 ∧ (105124, some (Term.var 113056)) ∈ edge 851 395 ∧ (113056, some (Term.var 105124)) ∈ edge 681 849 ∧ (113056, some (Term.binary (.xor 32) (.var 105124) (.lit 1))) ∈ edge 848 849 := by decide +kernel
theorem par_dom : domOk 395 [(396, 847), (5924, 5929)] = true := by decide +kernel
theorem s846 : ∀ q < len, potOk (tab [(0, 395, 0)]) [(846, 1)] q = true := tab_ok (by decide +kernel)
theorem xor_one (n : Nat) : AluOp.apply (.xor 32) [n % 2, 1] = (n + 1) % 2 := (flip_next n).1

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}
namespace World
/-- **A lane's phase is the parity of its turns.** -/
theorem parity {t : Thread k} : ∀ {i}, i ≤ (W.runs t).length → (395 ≤ W.pc t i ∧ W.pc t i < 847) → W.ρ t i 105124 = trn W t i % 2 := by
  have T := W.way t
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := par_heads
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro hi hr
  have hl : W.pc t i < len := by unfold len; omega
  by_cases h0 : W.pc t i = 395
  · obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := by
      cases i with
      | zero => exact absurd (T.pc0.symm.trans h0) (by decide)
      | succ m => exact ⟨m, rfl⟩
    have hp := came_from W hi h0 (by decide) (by decide +kernel)
    rw [a1] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with hp | hp
    · rw [edge_far W hi hp h0 rfl a6 rfl]
      have h1 := T.pot s846 (i := m) (by omega) (a := 0) (T.pc_lt (by omega)) (by rw [show (W.st t m).pc = 394 from hp]; decide)
      simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h1
      unfold trn; simp only [cnt, show (W.st t m).pc = 394 from hp]
      rw [show cnt (W.st t) 846 m = 0 by omega]; rfl
    · rw [edge_far W hi hp h0 rfl a7 (by decide)]
      change W.ρ t m 113056 = _
      obtain ⟨b1, b2⟩ := at_head W (q := 849) (show m ≤ _ by omega) hp (by decide) a3 (by decide)
      rw [b2 113056 (.inl (by decide))]
      have hm3 : 2 ≤ m := by
        by_contra h
        rw [show m - (851 - 849) = 0 by omega] at b1; exact absurd (T.pc0.symm.trans b1) (by decide)
      have e1 : trn W t (m + 1) = trn W t (m - (851 - 849)) := (T.cnt_same (by omega) fun q q1 q2 hq => by
        have : q = m - 2 ∨ q = m - 1 ∨ q = m := by omega
        rcases this with rfl | rfl | rfl
        · rw [show m - (851 - 849) = m - 2 by omega] at b1; rw [show (W.st t (m - 2)).pc = 849 from b1] at hq; cases hq
        · obtain ⟨-, c1, -⟩ := T.at_ (q := 850) (show m ≤ _ by omega) hp (by decide) (by rw [a3]; decide) (by decide)
          rw [show m - (851 - 850) = m - 1 by omega, hq] at c1; cases c1
        · rw [show (W.st t q).pc = 851 from hp] at hq; cases hq).symm
      rw [e1]
      obtain ⟨m2, hm2⟩ : ∃ m2, m - (851 - 849) = m2 + 1 := by
        cases h : m - (851 - 849) with
        | zero => rw [h] at b1; exact absurd (T.pc0.symm.trans b1) (by decide)
        | succ m2 => exact ⟨m2, rfl⟩
      rw [hm2] at b1 ⊢
      have hp2 := came_from W (j := m2) (by omega) b1 (by decide) (by decide +kernel)
      rw [a2] at hp2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp2
      rcases hp2 with hp2 | hp2
      · rw [edge_far W (by omega) hp2 b1 rfl a8 (by decide)]
        change W.ρ t m2 105124 = _
        rw [ih m2 (by omega) (by omega) (by rw [hp2]; decide)]
        unfold trn; simp only [cnt, show (W.st t m2).pc = 681 from hp2]; rfl
      · rw [edge_far W (by omega) hp2 b1 rfl a9 (by decide)]
        obtain ⟨c1, c2⟩ := at_head W (q := 846) (show m2 ≤ _ by omega) hp2 (by decide) a4 (by decide)
        have c0 : 2 ≤ m2 := by
          by_contra h
          rw [show m2 - (848 - 846) = 0 by omega] at c1; exact absurd (T.pc0.symm.trans c1) (by decide)
        have c3 := ih (m2 - (848 - 846)) (by omega) (by omega) (by rw [c1]; decide)
        simp only [Term.eval]
        rw [c2 105124 (.inl (by decide)), c3, xor_one]
        obtain ⟨-, d1, -⟩ := T.at_ (q := 847) (show m2 ≤ _ by omega) hp2 (by decide) (by rw [a4]; decide) (by decide)
        have e2 : trn W t (m2 + 1) = trn W t (m2 - (848 - 846)) + 1 := by
          unfold trn
          rw [show m2 = m2 - 2 + 1 + 1 by omega]
          have e3 : (W.st t (m2 - 2)).pc = 846 := by rw [show m2 - (848 - 846) = m2 - 2 by omega] at c1; exact c1
          have e4 : (W.st t (m2 - 2 + 1)).pc = 847 := by rw [show m2 - 2 + 1 = m2 - (848 - 847) by omega]; exact d1
          have e5 : (W.st t (m2 - 2 + 1 + 1)).pc = 848 := by rw [show m2 - 2 + 1 + 1 = m2 by omega]; exact hp2
          simp only [cnt, e3, e4, e5]
          rw [show m2 - 2 + 1 + 1 - (848 - 846) = m2 - 2 by omega]; simp
        rw [e2]
  · obtain ⟨j, j1, j2, j3⟩ := T.since_dom par_dom hi (by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, Bool.or_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; exact .inl ⟨by change 396 ≤ W.pc t i; omega, hr.2⟩) hl
    have e1 : trn W t j = trn W t i := T.cnt_same j1.le fun m m1 m2 hm => by
      rcases Nat.lt_or_eq_of_le m1 with m1 | rfl
      · have g2 := j3 (m + 1) (by omega) m2
        simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at g2
        rcases T.goes (i := m) (by omega) with g3 | ⟨g3, -⟩
        · rw [g3] at g2; unfold len at g2; omega
        · rw [hm, show Warp.succs 846 (line 846).1 (line 846).2 = [847] by decide +kernel, List.mem_singleton] at g3
          rw [g3] at g2; omega
      · rw [j2] at hm; cases hm
    rw [← e1, ← ih j j1 (by omega) (by rw [show W.pc t j = 395 from j2]; decide)]
    exact T.same (H := 395) (by decide +kernel) (by decide) j1.le hi fun m m1 m2 hm => by
      have g2 := j3 m m1 m2
      rw [hm] at g2; revert g2; decide
end World
end Lachesis.MegaMoe
