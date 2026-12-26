import Kernels.MegaMoe.OwnFront

/-! # A load of the last copy reads what its own turn's copy brought -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat}
namespace World
/-- **What a load of the last copy reads is from the copy of its own turn**: the earlier copies are overwritten, and the later ones come after the load. -/
theorem last_from (hx : (k.prog d).Executes W.runs W.H) (TN : Totals W N) (R : SafeBuf W 300532992 371311872) {t : Thread k} {i δ c o : Nat} {fp : List Loc} {v : Val} {r w : W.E} (hr : W.H.ev r = .own t (t, i) 0 (.acc ⟨fp, .read .weak .ret v⟩)) (hpc : (W.pc t i, δ) ∈ lastLd) (ho : o < 65536) (hrf : W.H.rf w (sm c o) r) :
    ∃ (u : Thread k) (j : Nat) (e0 : W.E), Mate u t ∧ W.pc u j = 5507 ∧ trnL W u j = trnL W t i ∧ W.H.ev e0 = .own u (u, j) 0 (.issue .bulkMb) ∧ W.H.issueOf w = some e0 := by
  obtain ⟨hw, hrd, hwl, hrl⟩ := W.ha.wf.rf_wf _ _ _ hrf
  have hin : within [(5431, 5873)] (W.pc t i) = true := (by decide : ∀ x ∈ lastLd, within [(5431, 5873)] x.1 = true) _ hpc
  have hi := ev_lt hr
  obtain ⟨wr, V⟩ := late_use TN R (t := t) (i := i) ⟨r, _, _, hr, .inl rfl⟩ (by have := (W.way t).dom c5430 hi.le hin ((W.way t).pc_lt hi); omega) (not_init_own hr) (.inl hrd) hrl ho
  obtain rfl := V.writes.2.1 hrd
  obtain ⟨x, t', i', X, xl, xr, xc, xt⟩ := V.covered TN R ho
  have hxw := X.writes.1.2 rfl
  have hxi : ¬W.H.IsInit x := by
    obtain ⟨-, -, _, _, g4, -, rfl | g5⟩ := X.own
    · exact not_init_own g4
    · obtain ⟨b, hb⟩ := issue_unit g5; exact unit_new hb
  have hwi : ¬W.H.IsInit w := fun h => W.ha.no_read_init hrf h hxw xl hxi xr xc
  -- a write before the turn's copy is overwritten
  have gone : w ≠ x → ¬W.H.Cause w x := fun hne h => by
    exact (W.ha.no_read_overwritten hrf hxw xl hne.symm xr xc (W.ha.co_of_cause hw hxw ⟨_, hwl, xl⟩ hne h)).elim
  have done : ∀ {u : Thread k} {j : Nat}, LateUse W c o true w u j → trnL W u j = trnL W t i → ∃ (u : Thread k) (j : Nat) (e0 : W.E), Mate u t ∧ W.pc u j = 5507 ∧ trnL W u j = trnL W t i ∧ W.H.ev e0 = .own u (u, j) 0 (.issue .bulkMb) ∧ W.H.issueOf w = some e0 := fun {u j} U h => by
    obtain ⟨m, -⟩ := U.same V
    have g := U.how
    simp only [ite_true] at g
    obtain ⟨g1, e0, b, g2, M, -⟩ := g
    exact ⟨u, j, e0, m, g1, h, g2, by simp [Exec.issueOf, M.ev]⟩
  by_cases hwx : w = x
  · subst hwx; exact done X xt
  obtain ⟨u, j, hof⟩ := of_any hwi
  by_cases h0 : cnt (W.st u) 5430 j = 0
  · exact (gone hwx (old_late TN (all_old hx TN c o ho) ⟨u, j, hof, h0⟩ (.inr hw) hwl ho X hwx)).elim
  obtain ⟨wr, U⟩ := late_use TN R hof h0 hwi (.inr hw) hwl ho
  obtain rfl := U.writes.1.1 hw
  rcases Nat.lt_trichotomy (trnL W u j) (trnL W t i) with h | h | h
  · exact (gone hwx (U.copied TN X hwx (.inl (by omega)))).elim
  · exact done U h
  · exact (W.ha.not_cause_rf hrf (V.loaded U (by rintro rfl; have := V.writes.1.1 hw; cases this) h)).elim
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.last_from
