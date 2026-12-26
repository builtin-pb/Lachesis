import Kernels.MegaMoeEightGpus.LackK
import Kernels.MegaMoeEightGpus.LackI
import Kernels.MegaMoeEightGpus.LackR1
import Kernels.MegaMoeEightGpus.Gate

/-! # Whom a wait for a letter lacks, and whom the scheduler's wait for a free slot -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Exec.Ring

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t u v w : Thread k} {i j n iv iw : Nat}

namespace World
/-- A lane that tells a second product has come from the gates. -/
theorem from_gate (S : Sums W) (hi : iw < (W.runs w).length) (hp : W.Past w iw) (hpc : W.pc w iw = 3107) (hk : W.ρ w iw 140707 = 2) : ∃ j < iw, W.pc w j = 3092 ∧ W.tn w j = W.tn w iw := by
  obtain ⟨j, j1, j2, j3, j4, j5⟩ := at07 (fitE S w).one (fitE S w).two hi.le hp hpc
  have hj : j < (W.runs w).length := by omega
  obtain ⟨e1, e2, e3, e4, -⟩ := edges3093
  have hpr := came_from W hj j2 (by decide) (by decide) heads93.2.1
  rw [heads93.1] at hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
  have h1 : W.ρ w (j + 1) 140707 = 2 := (j3 140707 (by decide)).symm.trans hk
  rcases hpr with h | h | h
  · exfalso
    rw [edge_far W hj h j2 rfl e2 rfl] at h1; cases h1
  · exact absurd h j5
  · refine ⟨j, by omega, h, (turns_same (show j ≤ iw by omega) fun m m1 m2 => ?_).symm⟩
    rcases Nat.lt_or_eq_of_le m1 with h2 | h2
    · have h3 := j4 m h2 m2.le
      rw [j4 iw j1 le_rfl] at hpc
      rw [show (W.st w m).pc = 3093 + (m - (j + 1)) from h3]
      have h4 : m - (j + 1) < 14 := by omega
      exact (by decide : ∀ x < 14, schedTurns.any (Nat.beq (3093 + x)) = false) _ h4
    · rw [← h2, show (W.st w j).pc = 3092 from h]; decide

/-- **Who has told a second product has come from its tile's gate**, in the same turn. -/
theorem told_gate (S : Sums W) {c : Nat} (h : W.Told8 c n 0 2 w iw) : ∃ j < iw, W.pc w j = 3092 ∧ W.tn w j = n ∧ W.ρ w j 139938 < 559 ∧ ∃ l s, W.won w iw = l ++ [(2, W.ρ w j 139938, s)] ∧ l.length = n := by
  obtain ⟨a1, l, b, s, a2, a3, a4⟩ := told_won S h (by decide)
  have h3107 : W.pc w iw = 3107 := by
    obtain ⟨-, T, -, h2, ⟨-, h4⟩ | ⟨kd', b, s, h3⟩⟩ := told_is S h
    · exact absurd (h2.trans (h4 0 (by decide))) (by decide)
    · have h5 : 2 = kd' := h2.trans h3.words.kind
      have := h3.at_; omega
  have hkd : W.ρ w iw 140707 = 2 := by
    obtain ⟨hi, hp, -, -, -, -, T, tm, k1, k2, k3⟩ := h
    have : (3107, T) ∈ taskT8 := h3107 ▸ k1
    simp only [taskT8, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
    rcases this with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · cases h
    · cases h
    · have k2 : some (Term.var 140707) = some tm := k2
      cases k2
      have k3 : 2 = W.ρ w iw 140707 % 2 ^ 32 := k3
      rcases kind_count iw hi.le hp with g | ⟨g, -⟩ | ⟨g, -⟩ <;> rw [g] at k3 ⊢ <;> revert k3 <;> decide
    · cases h
    · cases h
  obtain ⟨j, j1, j2, j3⟩ := from_gate S h.1 h.2.1 h3107 hkd
  have hj : j < (W.runs w).length := j1.trans h.1
  have hpj := h.2.1.mono j1.le
  obtain ⟨l2, s2, c1, c2, c3⟩ := won_gate S hj.le hpj (by omega)
  have e2 := won_same (W := W) ⟨rfl, rfl⟩ hj.le h.1.le hpj h.2.1 (by rw [c1, a2, List.length_append, List.length_append, c2, a3, j3, a1]; rfl)
  exact ⟨j, j1, j2, j3.trans a1, c3, l2, s2, e2.symm.trans c1, c2.trans (j3.trans a1)⟩

/-- **No lane stands at a gate that a mate has passed in the same turn.** -/
theorem gate_shut (S : W.Stuck) (hv : W.Rests v iv) (h7 : wp v = 7) (h0 : rk v = 0) (hg : W.pc v iv = 3089 ∨ W.pc v iv = 3092) (hm : Mate w v) {c kd : Nat} (h : W.Told8 c n 0 kd w iw) (hk : kd ≠ 0) (hn : W.tn v iv = n) : False := by
  have TN := S.tot.toSums
  have hsv : W.Stands v iv := .inl hv
  obtain ⟨a1, l, b, s, a2, a3, a4⟩ := told_won TN h hk
  obtain ⟨l', s', b1, b2, b3⟩ := won_gate TN hsv.lt.le hsv.past (by omega)
  have e := won_same hm h.1.le hsv.lt.le h.2.1 hsv.past (by rw [a2, b1, List.length_append, List.length_append, a3, b2, hn]; rfl)
  rw [a2, b1] at e
  obtain rfl : kd = 2 := by
    obtain ⟨-, e⟩ := List.append_inj' e rfl
    simp at e; exact e.1
  obtain ⟨j, j1, j2, j3, c3, l2, s2, c1, c2⟩ := told_gate TN h
  have e3 : W.ρ w j 139938 = W.ρ v iv 139938 := by
    have e2 := a2.symm.trans c1
    rw [e] at e2
    obtain ⟨-, e2⟩ := List.append_inj' e2 rfl
    simp at e2; exact e2.1.symm
  exact gate_open S hg (by rw [← e3]; exact two_polls S.uses TN S.opened j2 (j1.trans h.1) (h.2.1.mono j1) c3) hv

/-! ## A lane that waits for a letter has heard tasks only -/
def _root_.Lachesis.MegaMoeEightGpus.seenOf (w r : Nat) : Nat × List (Nat × Nat × Int) × List (Nat × Nat × Int) := bif Nat.beq w 4 then (768, laSeen, laOut) else bif Nat.beq w 5 then (3072, lbSeen, lbOut) else bif Nat.beq w 6 then (bif Nat.beq r 0 then (4096, mmSeen, mmOut) else (8192, reSeen, reOut)) else (4294901760, epSeen, epOut)
/-- What is checked of a loop: it is right for the loops of the five warps, and for all the epilogue's as for one. -/
theorem _root_.Lachesis.MegaMoeEightGpus.of_cons {P : Nat → Nat → Prop} (h : (P 4 0 ∧ P 4 1) ∧ (P 5 0 ∧ P 5 1) ∧ (P 6 0 ∧ P 6 1) ∧ ∀ w < 16, ∀ r < 2, 8 ≤ w → P w r) (hc : Con v) (hw : wp v < 16) : P (wp v) (rk v) := by
  have hr := rk_lt v
  obtain ⟨h1, h2⟩ := hc
  by_cases h8 : 8 ≤ wp v
  · exact h.2.2.2 _ hw _ hr h8
  · rcases (by omega : wp v = 4 ∨ wp v = 5 ∨ wp v = 6) with h3 | h3 | h3 <;> rcases (by omega : rk v = 0 ∨ rk v = 1) with h4 | h4 <;> rw [h3, h4]
    exacts [h.1.1, h.1.2, h.2.1.1, h.2.1.2, h.2.2.1.1, h.2.2.1.2]
theorem _root_.Lachesis.MegaMoeEightGpus.seenOf_ok (hc : Con v) (hw : wp v < 16) : (fun w r => tabX (seenOf w r).1 [] (seenOf w r).2.1 (vs [(lpOf w r).K] [(byeOf w r).b]) = true ∧ tabX (seenOf w r).1 [] (seenOf w r).2.2 (vs [(byeOf w r).X] []) = true ∧ (seenOf w r).1.testBit (2 * w + r) = true ∧
    tab (seenOf w r).2.1 (lpOf w r).K = some 0 ∧ tab (seenOf w r).2.1 (byeOf w r).b = some 1 ∧ tab (seenOf w r).2.2 (lpOf w r).K = some 0 ∧ (lpOf w r).K < 6503 ∧ (byeOf w r).b < 6503) (wp v) (rk v) := by
  have ep : ∀ w < 16, ∀ r < 2, 8 ≤ w → seenOf w r = (4294901760, epSeen, epOut) ∧ (lpOf w r).K = 3436 ∧ (byeOf w r).b = 3441 ∧ (byeOf w r).X = 5767 ∧ (4294901760 : Nat).testBit (2 * w + r) = true := by
    intro w hw r hr h8
    have a4 : Nat.beq w 4 = false := by rw [beq_dec]; simp; omega
    have a5 : Nat.beq w 5 = false := by rw [beq_dec]; simp; omega
    have a6 : Nat.beq w 6 = false := by rw [beq_dec]; simp; omega
    unfold seenOf lpOf byeOf
    rw [a4, a5, a6]
    exact ⟨rfl, rfl, rfl, rfl, (by decide : ∀ j < 32, 16 ≤ j → (4294901760 : Nat).testBit j = true) _ (by omega) (by omega)⟩
  refine of_cons (P := fun w r => tabX (seenOf w r).1 [] (seenOf w r).2.1 (vs [(lpOf w r).K] [(byeOf w r).b]) = true ∧ tabX (seenOf w r).1 [] (seenOf w r).2.2 (vs [(byeOf w r).X] []) = true ∧ (seenOf w r).1.testBit (2 * w + r) = true ∧
    tab (seenOf w r).2.1 (lpOf w r).K = some 0 ∧ tab (seenOf w r).2.1 (byeOf w r).b = some 1 ∧ tab (seenOf w r).2.2 (lpOf w r).K = some 0 ∧ (lpOf w r).K < 6503 ∧ (byeOf w r).b < 6503) ?_ hc hw
  refine ⟨⟨⟨laSeen_ok, laOut_ok, by decide⟩, ⟨laSeen_ok, laOut_ok, by decide⟩⟩, ⟨⟨lbSeen_ok, lbOut_ok, by decide⟩, ⟨lbSeen_ok, lbOut_ok, by decide⟩⟩, ⟨⟨mmSeen_ok, mmOut_ok, by decide⟩, ⟨reSeen_ok, reOut_ok, by decide⟩⟩, fun w hw r hr h8 => ?_⟩
  obtain ⟨e1, e2, e3, e4, e5⟩ := ep w hw r hr h8
  rw [e1, e2, e3, e4]
  exact ⟨epSeen_ok, epOut_ok, e5, by decide, by decide, by decide, by decide, by decide⟩
/-- **A lane at a wait for a letter has heard a task in each round before.** -/
theorem heard_tasks (S : W.Stopped) (T : Sums W) (hc : Con t) (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = (lp t).K) (h : n < rnd W t i) : ∃ y, y ≠ 0 ∧ W.Posted t.1 n 0 y := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (show rnd W t i ≠ 0 by omega)
  -- it has looked at the last letter, and not left
  obtain ⟨y, hy, hpost⟩ : ∃ y, y ≠ 0 ∧ W.Posted t.1 m 0 y := by
    obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8⟩ := seenOf_ok hc (W.wp_lt t)
    have h1 := vs_at k1 (by simp) (by simp) k3 shuns_nil hi.le hp (by rw [hpc]; exact k4) (by rw [hpc]; exact k7)
    rw [cntL_one, cntL_one] at h1
    have h1 : cnt (W.st t) (byeOf (wp t) (rk t)).b i = m + 1 := by unfold rnd lp at hm; omega
    obtain ⟨j, j1, j2, j3, -⟩ := (W.way t).last_visit h1
    have hj : j < (W.runs t).length := j1.trans hi
    have j2 : W.pc t j = (byeOf (wp t) (rk t)).b := j2
    obtain ⟨m', y, g1, g2, g3⟩ := kind_at hc hj (hp.mono j1.le) j2
    have h2 := vs_at k1 (by simp) (by simp) k3 shuns_nil hj.le (hp.mono j1.le) (by rw [j2]; exact k5) (by rw [j2]; exact k8)
    rw [cntL_one, cntL_one] at h2
    obtain rfl : m' = m := by unfold rnd lp at g1; omega
    refine ⟨y, fun h0 => ?_, g2⟩
    have h3 : W.pc t (j + 1) = (byeOf (wp t) (rk t)).X := Nat.beq_eq.symm ▸ g3.2 h0
    have h4 := vs_at k2 (by simp) (by simp) k3 shuns_nil hi.le hp (by rw [hpc]; exact k6) (by rw [hpc]; exact k7)
    rw [cntL_one, cntL_nil] at h4
    have hne : j + 1 ≠ i := fun h => by
      rw [h, hpc] at h3
      have ok := con_all (P := byeOk) byes_all W hc
      unfold byeOk fromOk at ok
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at ok
      have hX : within (byeOf (wp t) (rk t)).S (byeOf (wp t) (rk t)).X = true := of_cons (P := fun w r => within (byeOf w r).S (byeOf w r).X = true) (by decide +kernel) hc (W.wp_lt t)
      rw [← h3] at hX
      exact absurd (hX.symm.trans ok.1.1.1.1.1.1.1.1.1.1.2) (by decide)
    have h5 := (W.way t).cnt_mono (K := (byeOf (wp t) (rk t)).X) (show j + 2 ≤ i by omega)
    simp only [cnt] at h5
    rw [ite_eq_left (show (W.st t (j + 1)).pc = (byeOf (wp t) (rk t)).X from h3)] at h5
    omega
  rcases Nat.lt_or_eq_of_le (show n ≤ m by omega) with h2 | rfl
  · obtain ⟨kd, _, _, h3, h4⟩ := posted_down T hpost h2 (c' := t.1) rfl
    exact ⟨kd, h3, h4.1⟩
  · exact ⟨y, hy, hpost⟩
end World
end Lachesis.MegaMoeEightGpus
