import Kernels.MegaMoeEightGpus.OwnTurn

/-! # The phase that a warp's lanes keep of their barrier -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

theorem par_heads : predT 544 = [543, 781] ∧ headOf 781 = 777 ∧ (105888, some (Term.lit 0)) ∈ edge 543 544 ∧ (105888, some (Term.binary (.xor 32) (.var 105888) (.lit 1))) ∈ edge 781 544 := by decide +kernel
theorem par_dom : domOk 544 [(545, 778), (6487, 6492)] = true := by decide +kernel
theorem s777 : ∀ q < tlen, potOk (tab [(0, 544, 0)]) [(777, 1)] q = true := tab_ok (by decide +kernel)
theorem turn_ends : Warp.succs 777 (line 777).1 (line 777).2 = [778] := by decide +kernel
theorem xor_one (n : Nat) : AluOp.apply (.xor 32) [n % 2, 1] = (n + 1) % 2 := (flip_next n).1

variable {k : Job} {C : Calls} {W : World k C}
namespace World
/-- **A lane's phase is the parity of its turns**, in the whole of a turn's body. -/
theorem parity {t : Thread k} : ∀ {i}, i ≤ (W.runs t).length → (544 ≤ W.pc t i ∧ W.pc t i < 778) → W.ρ t i 105888 = trn W t i % 2 := by
  have T := W.way t
  obtain ⟨a1, a2, a3, a4⟩ := par_heads
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro hi hr
  by_cases h0 : W.pc t i = 544
  · obtain ⟨m, rfl⟩ := stepped h0 (by decide) (by decide)
    have hp := came_from W hi h0 (by decide) (by decide) (by decide +kernel)
    rw [a1] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with hp | hp
    · rw [edge_far W hi hp h0 rfl a3 rfl]
      have h1 := T.pot s777 (i := m) (by omega) (a := 0) (by rw [show (W.st t m).pc = 543 from hp]; decide) (by rw [show (W.st t m).pc = 543 from hp]; decide)
      simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h1
      unfold trn; simp only [cnt, show (W.st t m).pc = 543 from hp]
      rw [show cnt (W.st t) 777 m = 0 by omega]; rfl
    · rw [edge_far W hi hp h0 rfl a4 (by decide)]
      obtain ⟨b1, b2⟩ := at_head W (q := 777) (show m ≤ _ by omega) hp (by decide) a2 (by decide)
      obtain ⟨b0, -⟩ := T.at_ (q := 777) (show m ≤ _ by omega) hp (by decide) (by rw [a2]) (by decide)
      have c3 := ih (m - (781 - 777)) (by omega) (by omega) (by rw [b1]; decide)
      simp only [Term.eval]
      rw [b2 105888 (.inl (by decide)), c3, xor_one]
      have e : trn W t (m - (781 - 777) + 1) = trn W t (m + 1) := T.cnt_same (by omega) fun q q1 q2 hq => by
        rcases Nat.lt_or_eq_of_le (show q ≤ m by omega) with q3 | rfl
        · obtain ⟨-, c1, -⟩ := T.at_ (q := 781 - (m - q)) (show m ≤ _ by omega) hp (by decide) (by rw [a2]; omega) (by omega)
          rw [show m - (781 - (781 - (m - q))) = q by omega, hq] at c1; omega
        · rw [show (W.st t q).pc = 781 from hp] at hq; cases hq
      rw [← e]
      unfold trn; simp only [cnt, show (W.st t (m - (781 - 777))).pc = 777 from b1, ite_true]
  · obtain ⟨j, j1, j2, j3⟩ := T.since_dom par_dom hi (by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, Bool.or_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; exact .inl ⟨by change 545 ≤ W.pc t i; omega, hr.2⟩) (by change W.pc t i < tlen; unfold tlen; omega)
    have e1 : trn W t j = trn W t i := T.cnt_same j1.le fun m m1 m2 hm => by
      rcases Nat.lt_or_eq_of_le m1 with m1 | rfl
      · have g2 := j3 (m + 1) (by omega) m2
        rcases T.goes (i := m) (by omega) with g3 | ⟨g3, -⟩
        · rw [g3] at g2; rcases T.code.cases with ⟨h5, -⟩ | ⟨h5, -⟩ <;> rw [h5] at g2 <;> revert g2 <;> decide
        · rw [hm, turn_ends, List.mem_singleton] at g3; rw [g3] at g2; revert g2; decide
      · rw [j2] at hm; cases hm
    rw [← e1, ← ih j j1 (by omega) (by rw [show W.pc t j = 544 from j2]; decide)]
    exact T.same (H := 544) (by decide +kernel) (by decide) j1.le hi fun m m1 m2 hm => by
      have g2 := j3 m m1 m2
      rw [hm] at g2; revert g2; decide
end World
end Lachesis.MegaMoeEightGpus
