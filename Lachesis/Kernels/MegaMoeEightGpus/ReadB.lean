import Kernels.MegaMoeEightGpus.TaskLow
import Kernels.MegaMoeEightGpus.Pub
import Kernels.MegaMoeEightGpus.Gives

/-! # What a warp of the last unit holds of its task, whatever the sums say -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

theorem loads3438 : (Instr.dsts (line 3438).2)[0]? = some 2742 ∧ (Instr.dsts (line 3439).2)[0]? = some 2743 ∧ (Instr.dsts (line 3447).2)[0]? = some 2748 ∧ headOf 3439 ≤ 3438 := by decide +kernel
theorem not_K : ∀ q ∈ [3438, 3439], q ∉ [laL, lbL, mmL, reL, epL].map (·.K) := by decide

namespace World
/-- A task of a kind above 2 is the shared expert's, whose tiles are at most 11. -/
theorem shared_any {c n y0 y : Nat} {u : Thread k} {iu : Nat} (h0 : W.Told8 c n 0 y0 u iu) (h : W.Told8 c n 4 y u iu) (hy : 3 ≤ y0) : y ≤ 10 := by
  obtain ⟨h1, h2, -, -, -, -, T, tm, a1, a2, rfl⟩ := h
  obtain ⟨-, -, -, -, -, -, T', tm', b1, b2, rfl⟩ := h0
  have key : ∀ y ∈ taskT8, ∀ y' ∈ taskT8, y.1 = y'.1 → y.2 = y'.2 := by simp [taskT8]
  obtain rfl : T = T' := key _ a1 _ b1 rfl
  obtain ⟨kd, b, s, h5, h6, h7, -⟩ := words_at h1 h2 a1
  rw [h6 _ b2] at hy
  rw [h7 _ a2]
  unfold Kinds at h5; omega
/-- What a load of one word of the task gives, as the thread has it behind the line. -/
theorem word_got {t : Thread k} {j p x m a d : Nat} (hx : (p, x, m, a) ∈ infos) (hj : j < (W.runs t).length) (hp : W.Past t (j + 1)) (hpc : W.pc t j = p) (hm : 0 < m) (h8 : x < 8) (hd : (Instr.dsts (line p).2)[0]? = some d) :
    ∃ n u iu, rnd W t j = n + 1 ∧ W.Told8 t.1 n x (W.ρ t (j + 1) (ans p 0)) u iu := by
  obtain ⟨n, y, u, iu, g1, g2, g3⟩ := read_task hx hj (hp j (Nat.lt_succ_self j)) (hp.mono (Nat.le_succ j)) hpc hm hd h8
  refine ⟨n, u, iu, g1, ?_⟩
  have hp5 : p < 6505 := by have := (W.way t).pc_lt hj; change W.pc t j < len at this; unfold len at this; omega
  rw [ans_is W hj (by unfold ans; omega) (by rw [hpc]; unfold ans; omega), hpc, Nat.sub_self, hd, Option.bind_some, g2]
  exact g3

/-- **The slice is below 28, and a tile of the shared expert's below 11.** -/
theorem last_unit {t : Thread k} : ∀ i ≤ (W.runs t).length, W.Past t i → W.ρ t i 27676 ≤ 27 ∧ (W.pc t i ≠ 3439 → 3 ≤ W.ρ t i 27604 → W.ρ t i 27612 ≤ 10) := by
  obtain ⟨d1, d2, d3, h0⟩ := loads3438
  intro i
  induction i with
  | zero => intro _ _; rw [zero_at W t (by decide), zero_at W t (by decide)]; exact ⟨by decide, fun _ h => absurd h (by decide)⟩
  | succ j ih =>
    intro hj hp
    have hj : j < (W.runs t).length := hj
    have hpj := hp.mono (Nat.le_succ j)
    obtain ⟨ih1, ih2⟩ := ih hj.le hpj
    constructor
    · by_cases hc : W.ρ t (j + 1) 27676 = W.ρ t j 27676
      · rw [hc]; exact ih1
      · obtain ⟨c1, c2, -⟩ := ans_change W hj (by decide) hc
        have hpc : W.pc t j = 3447 := by unfold ans at c1 c2; omega
        obtain ⟨n, u, iu, -, g⟩ := word_got (p := 3447) (x := 3) (m := 1) (a := 144544) (by decide) hj hp hpc (by decide) (by decide) d3
        exact (told_low g).2 rfl
    · intro hne h3
      by_cases h38 : W.pc t j = 3438
      · exact absurd (by
          have N := (W.way t).nx hj
          have h1 := N.straight (g := (line 3438).1) (i := (line 3438).2) (by rw [show (W.st t j).pc = 3438 from h38]) (by decide +kernel) (.inl (by decide +kernel))
          change W.pc t (j + 1) = W.pc t j + 1 at h1
          rw [h1, h38]) hne
      by_cases h39 : W.pc t j = 3439
      · obtain ⟨m1, m2, m3, m4⟩ := (W.way t).at_ (q := 3438) hj.le h39 (by decide) h0 (by decide)
        obtain ⟨m, hm⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
        rw [show j - (3439 - 3438) = m by omega] at m2 m3
        have m2 : W.pc t m = 3438 := m2
        obtain ⟨n, u, iu, g1, g2⟩ := word_got (p := 3438) (x := 0) (m := 1) (a := 144544) (by decide) m3 (hp.mono (by omega)) m2 (by decide) (by decide) d1
        obtain ⟨n', u', iu', g3, g4⟩ := word_got (p := 3439) (x := 4) (m := 1) (a := 144544) (by decide) hj hp h39 (by decide) (by decide) d2
        have e1 : rnd W t j = rnd W t m := by
          rw [hm]
          refine cnt_same (Nat.le_succ m) fun q h1 h2 h3 => ?_
          obtain rfl : q = m := by omega
          exact not_K 3438 (by simp) (by
            rw [← m2, show W.pc t q = (W.st t q).pc from rfl, h3]
            exact lp_ok t (fun L => L.K ∈ [laL, lbL, mmL, reL, epL].map (·.K)) (by simp))
        obtain rfl : n = n' := by omega
        have e2 : W.ρ t (j + 1) 27604 = W.ρ t (m + 1) (ans 3438 0) := by rw [keep_ans W hj (by decide) (.inl (by rw [h39]; decide)), hm]; rfl
        rw [e2] at h3
        obtain ⟨rfl, rfl⟩ := told_one g2 g4
        exact shared_any g2 g4 h3
      · have k1 : W.ρ t (j + 1) 27604 = W.ρ t j 27604 := by_contra fun h => h38 (by obtain ⟨c1, c2, -⟩ := ans_change W hj (by decide) h; unfold ans at c1 c2; omega)
        have k2 : W.ρ t (j + 1) 27612 = W.ρ t j 27612 := by_contra fun h => h39 (by obtain ⟨c1, c2, -⟩ := ans_change W hj (by decide) h; unfold ans at c1 c2; omega)
        rw [k1] at h3; rw [k2]; exact ih2 h39 h3
end World
end Lachesis.MegaMoeEightGpus
