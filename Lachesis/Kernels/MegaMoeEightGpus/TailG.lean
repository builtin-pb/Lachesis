import Kernels.MegaMoeEightGpus.TailL
import Kernels.MegaMoeEightGpus.TailS
import Kernels.MegaMoeEightGpus.BetweenFetch

/-!
# A round's copy is of its half row, and of the ballot's next place

A lane and the mate who brought its round's copy were at one election for it. So the copy is of the lane's half row, and it is the row's copy whose turn it is; and what it reads is what the kernel of that expert's rank has stored. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

theorem lastCnt_le (st : Nat → State) (K K' : Nat) : ∀ i, lastCnt st K K' i ≤ cnt st K' i ∧ lastCnt st K K' i ≤ lastCnt st K K' (i + 1)
  | 0 => ⟨le_rfl, Nat.zero_le _⟩
  | i + 1 => by
    have h := lastCnt_le st K K' i
    have h1 : lastCnt st K K' (i + 1) ≤ cnt st K' (i + 1) := by
      simp only [lastCnt, cnt]; split <;> omega
    refine ⟨h1, ?_⟩
    rw [show lastCnt st K K' (i + 1 + 1) = if (st (i + 1)).pc = K then cnt st K' (i + 1) else lastCnt st K K' (i + 1) from rfl]
    split
    · exact h1
    · exact le_rfl
theorem lastCnt_mono (st : Nat → State) (K K' : Nat) {i j : Nat} (h : i ≤ j) : lastCnt st K K' i ≤ lastCnt st K K' j := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (lastCnt_le st K K' _).2
theorem tail_flat : headOf 5892 ≤ 5870 ∧ headOf 6047 ≤ 6027 ∧ sharedVar 165394 = true ∧ together 5835 = true := by decide +kernel

namespace World
/-- A count of elections takes each number at one of them. -/
theorem call_at {t : Thread k} {y : Nat} : ∀ {i}, y < callL W t i → ∃ e < i, (W.pc t e = 5870 ∨ W.pc t e = 6027) ∧ callL W t e = y
  | 0, h => by simp [callL, cnt] at h
  | i + 1, h => by
    have h1 := (late_counts (W := W) (t := t) (i := i)).2.1
    by_cases h2 : y < callL W t i
    · obtain ⟨e, h3, h4⟩ := call_at h2; exact ⟨e, by omega, h4⟩
    · rcases h1 with ⟨h3, h4⟩ | ⟨-, h4⟩
      · exact ⟨i, by omega, h3, by omega⟩
      · omega

/-- **A lane's election for the round that it ends**, at record `i`: since then it has been at one half row. -/
theorem round_call {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 6365) :
    ∃ e < i, (W.pc t e = 5870 ∨ W.pc t e = 6027) ∧ callL W t e = trnL W t i - 1 ∧ 0 < trnL W t i ∧ W.ρ t i 164000 = W.ρ t e 164000 ∧ W.ρ t i 46868 = W.ρ t e 46868 ∧ baseL W t i = baseL W t e := by
  have T := W.way t
  obtain ⟨h0, h1, h2⟩ : 0 < trnL W t i ∧ trnL W t i ≤ callL W t i ∧ baseL W t i ≤ trnL W t i - 1 := by
    rcases late_is hi.le hp with h | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h, h0, h1, -, T, -⟩ | ⟨h⟩ | ⟨h⟩
    all_goals first | exact ⟨h0, by omega, T.2.2.1⟩ | (exfalso; omega)
  obtain ⟨e, e1, e2, e3⟩ := call_at (W := W) (t := t) (y := trnL W t i - 1) (i := i) (by omega)
  -- from there on no line up to the election
  obtain ⟨j0, j1, j2, -, -, j3⟩ := half_since hi.le (by omega)
  have call_mono : ∀ {a b}, a ≤ b → callL W t a ≤ callL W t b := fun h => Nat.add_le_add (T.cnt_mono h) (T.cnt_mono h)
  have hc := (late_counts (W := W) (t := t) (i := e)).2.1
  have late : ∀ m, e < m → m ≤ i → ¬(5835 ≤ W.pc t m ∧ W.pc t m < 5871) := fun m a b h => by
    have a1 := ask_look (W := W) (t := t) (i := m) (by omega) (hp.mono b) h
    have a2 := call_mono (show e + 1 ≤ m by omega)
    have a3 : baseL W t (m + 1) = trnL W t m := by
      have a4 := (late_counts (W := W) (t := t) (i := m)).2.2
      by_cases h5 : W.pc t m = 5835
      · omega
      · have : baseL W t m = trnL W t m := by
          rcases late_is (W := W) (t := t) (i := m) (by omega) (hp.mono b) with h | ⟨h⟩ | ⟨h⟩ | ⟨h, -, -, h3⟩ | ⟨h, -, -, h3, -⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ <;> omega
        omega
    have a5 : m + 1 ≤ i := by
      rcases Nat.lt_or_eq_of_le b with h | rfl
      · exact h
      · omega
    have a6 := lastCnt_mono (W.st t) 5835 6361 a5
    change baseL W t (m + 1) ≤ baseL W t i at a6
    omega
  have hj0 : j0 < e := by
    by_contra h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt h) with h | rfl
    · exact late j0 h j1.le (by omega)
    · omega
  obtain ⟨f1, f2, f3⟩ := row_kept (W := W) e1.le hi.le fun m a b => by
    have := j3 m (by omega) b
    rcases Nat.lt_or_eq_of_le a with h | rfl
    · have := late m h b; omega
    · omega
  exact ⟨e, e1, e2, e3, h0, f1, f2, f3⟩

/-- **The copy that the round's bringer brought**: of the lane's half row, and the ballot's next. -/
theorem round_copy {t u : Thread k} {i j : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 6365) (hm : Mate u t) (hu : W.pc u j = 5892 ∨ W.pc u j = 6047) (hj : j < (W.runs u).length) (hpu : W.Past u j) (hn : bringL W u j = trnL W t i - 1) :
    W.ρ u j 164000 = W.ρ t i 164000 ∧ copyAt W u j = copyIn W t i := by
  obtain ⟨g1, g2, g3, g4⟩ := tail_flat
  obtain ⟨e, e1, e2, e3, h0, e4, e5, e6⟩ := round_call hi hp hpc
  obtain ⟨K, hK, hK'⟩ : ∃ K, (W.pc u j, K) ∈ bringLs ∧ (W.pc u j = 5892 ∧ K = 5870 ∨ W.pc u j = 6047 ∧ K = 6027) := by
    rcases hu with h | h
    · exact ⟨5870, by rw [h]; decide, .inl ⟨h, rfl⟩⟩
    · exact ⟨6027, by rw [h]; decide, .inr ⟨h, rfl⟩⟩
  obtain ⟨x, x1, x2, x3, -, x5⟩ := bring_elect hj hpu hK
  have hxl : x < (W.runs u).length := by omega
  have hpx := hpu.mono x1.le
  have hpe := hp.mono e1.le
  obtain ⟨p1, M⟩ := ask_one hm.symm (show e < _ by omega) hxl (hp.mono e1) (hpu.mono x1) e2 (by omega) (by rw [x5, hn, e3])
  rw [x3] at p1
  -- one half row
  have hflat : ∀ m, x ≤ m → m ≤ j → W.pc u m = W.pc u j - (j - m) := fun m a b => by
    have hh : headOf (W.pc u j) ≤ K := by rcases hK' with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> rw [h] <;> assumption
    have := ((W.way u).stretch hj.le rfl ((W.way u).pc_lt hj)).2 (j - m) (by change j - m ≤ W.pc u j - headOf (W.pc u j); omega)
    rwa [show j - (j - m) = m by omega] at this
  obtain ⟨f1, -, -⟩ := row_kept (W := W) x1.le hj.le fun m a b => by have := hflat m a b; omega
  obtain ⟨-, r1, -⟩ := half_is (W := W) (t := t) (i := e) (by omega) hpe (by omega)
  obtain ⟨-, r2, -⟩ := half_is (W := W) (t := u) (i := x) (by omega) hpx (by omega)
  have M5 := M.cnt 5835 g4
  have hrow : W.ρ u x 164000 = W.ρ t e 164000 := by rw [hm.1, hm.2] at r2; omega
  refine ⟨by rw [f1, hrow, e4], ?_⟩
  unfold copyIn
  rw [e5, e6, List.getD_eq_getElem?_getD]
  rcases hK' with ⟨h, rfl⟩ | ⟨h, rfl⟩
  · -- the row's first
    have h1 : copyAt W u j = 6 := by rcases copyAt_is hj.le hpu hu with ⟨-, h⟩ | ⟨h', -⟩ <;> first | exact h | omega
    have h2 : trnL W t i - 1 - baseL W t e = 0 := by
      have a1 := ask_look (W := W) (t := t) (i := e) (by omega) hpe (by omega)
      rcases late_is (W := W) (t := t) (i := e) (by omega) hpe with h | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h, -, -, h3, -⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ <;> omega
    rw [h1, h2]; rfl
  · have h1 : copyAt W u j = sel (W.ρ u j 165394) := by unfold copyAt; rw [h, ite_eq_right (by decide)]
    have h2 : W.ρ u j 165394 = W.ρ t e 165394 := by
      rw [M.same 165394 g3]
      refine (W.way u).hold (H := 6016) (fun q hq ho => ?_) (by decide) x1.le hj.le fun m a b => by have := hflat m (by omega) b; change W.pc u m ≠ _; omega
      have h1 := own_head ho hq
      unfold headOfVar at h1
      rw [show (165394 - 100000) / 256 = 255 by decide, round_vars] at h1
      exact (Option.some.inj h1).symm
    have h3 : W.ρ t e 165394 ≠ 0 ∧ callL W t e = trnL W t e + 1 ∧ W.ρ t e 46868 - 64 < 64 ∧ Turn (W.ρ t e 46868 - 64) (baseL W t e) (trnL W t e) (W.ρ t e 165392) (W.ρ t e 165393) (W.ρ t e 165394) := by
      rcases late_is (W := W) (t := t) (i := e) (by omega) hpe with h | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h, h1, v, T, h0⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ <;> first | exact ⟨h0, h1, by omega, T⟩ | (exfalso; omega)
    obtain ⟨h4, h5, h6, -, -, h7, h8, h9⟩ := h3
    rw [h1, h2]
    rw [h9] at h4 ⊢
    have h10 := (not_congr (rest_zero h6 h8)).1 h4
    have h11 := rest_sel h6 (show trnL W t e - baseL W t e < _ by omega)
    rw [show trnL W t i - 1 - baseL W t e = trnL W t e - baseL W t e + 1 by omega]
    unfold order
    rw [List.getElem?_cons_succ, h11]; rfl
end World
end Lachesis.MegaMoeEightGpus
