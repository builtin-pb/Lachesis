import Kernels.MegaMoeEightGpus.OwnFront

/-! # A load of the last part reads what its own round's copy brought -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}
namespace World
/-- **What a load of the last part reads is from the copy of its own round**: the earlier copies are overwritten, and the later ones come after the load. -/
theorem last_from (TN : ToldAll W) (F : Fetched W) (E : ∀ c, ∀ o < 114688, FirstUse W c o) {t : Thread k} {i δ c o : Nat} {fp : List Loc} {v : Val} {r w : W.E} (hr : W.H.ev r = .own t (t, i) 0 (.acc ⟨fp, .read .weak .ret v⟩)) (hpc : (W.pc t i, δ) ∈ lastLd) (ho : o < 114688) (hrf : W.H.rf w (sm k c o) r) :
    ∃ (u : Thread k) (j : Nat) (e0 : W.E), Mate u t ∧ (W.pc u j = 5892 ∨ W.pc u j = 6047) ∧ bringL W u j = trnL W t i ∧ W.H.ev e0 = .own u (u, j) 0 (.issue .bulkMb) ∧ W.H.issueOf w = some e0 := by
  obtain ⟨hw, hrd, hwl, hrl⟩ := W.ha.wf.rf_wf _ _ _ hrf
  have hin : within [(5804, 6483)] (W.pc t i) = true ∧ W.pc t i < 6503 := (by decide : ∀ x ∈ lastLd, within [(5804, 6483)] x.1 = true ∧ x.1 < 6503) _ hpc
  have hi := ev_lt hr
  obtain ⟨wr, n, V⟩ := late_use TN F (t := t) (i := i) ⟨r, _, _, hr, .inl rfl⟩ (by have := (W.way t).dom c5803 hi.le hin.1 hin.2; omega) (.inl hrd) hrl ho
  obtain rfl := V.writes.2.1 hrd
  obtain rfl : n = trnL W t i := by have := V.how; simp only [Bool.false_eq_true, ite_false] at this; exact this.1
  obtain ⟨x, t', i', X, xl, xr, xc⟩ := V.covered TN F ho
  have hxw := X.writes.1.2 rfl
  have hxi : ¬W.H.IsInit x := by
    obtain ⟨-, -, -, _, _, g4, -, rfl | g5⟩ := X.own
    · exact not_init_own g4
    · obtain ⟨b, hb⟩ := issue_unit g5; rintro ⟨_, _, h⟩; rw [hb] at h; cases h
  have hwi : ¬W.H.IsInit w := fun h => W.ha.no_read_init hrf h hxw xl hxi xr xc
  -- a write before the round's copy is overwritten
  have gone : w ≠ x → ¬W.H.Cause w x := fun hne h => (W.ha.no_read_overwritten hrf hxw xl hne.symm xr xc (W.ha.co_of_cause hw hxw ⟨_, hwl, xl⟩ hne h)).elim
  have done : ∀ {u : Thread k} {j : Nat}, LateUse W c o true w u j (trnL W t i) → ∃ (u : Thread k) (j : Nat) (e0 : W.E), Mate u t ∧ (W.pc u j = 5892 ∨ W.pc u j = 6047) ∧ bringL W u j = trnL W t i ∧ W.H.ev e0 = .own u (u, j) 0 (.issue .bulkMb) ∧ W.H.issueOf w = some e0 := fun {u j} U => by
    obtain ⟨m, -⟩ := U.same V
    have g := U.how
    simp only [ite_true] at g
    obtain ⟨g0, g1, e0, b, g2, M, -⟩ := g
    exact ⟨u, j, e0, m, g1, g0.symm, g2, by simp [Exec.issueOf, M.ev]⟩
  by_cases hwx : w = x
  · subst hwx; exact done X
  obtain ⟨u, j, hof⟩ := of_any hwi ⟨c, o, hwl⟩
  by_cases h0 : cnt (W.st u) 5803 j = 0
  · exact (gone hwx (old_late (E c o ho) ⟨u, j, hof, h0⟩ (.inr hw) hwl X hwx)).elim
  obtain ⟨wr, n, U⟩ := late_use TN F hof h0 (.inr hw) hwl ho
  obtain rfl := U.writes.1.1 hw
  rcases Nat.lt_trichotomy n (trnL W t i) with h | h | h
  · exact (gone hwx (U.copied TN X hwx (.inl h))).elim
  · subst h; exact done U
  · exact (W.ha.not_cause_rf hrf (V.loaded U (by rintro rfl; have := V.writes.1.1 hw; cases this) h)).elim
end World
end Lachesis.MegaMoeEightGpus
