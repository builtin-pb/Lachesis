import Kernels.MegaMoeEightGpus.PoolB
import Kernels.MegaMoeEightGpus.StageY
import Kernels.MegaMoeEightGpus.StageZ
import Kernels.MegaMoeEightGpus.SlicesE

/-! # What an epilogue has heard behind its wait for the accumulator -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

variable {k : Job} {C : Calls} {W : World k C}
namespace World

/-- **An epilogue behind line 3458 has heard its block's loader at the end of the round's steps.** -/
theorem epi_heard (S : Sums W) {t : Thread k} {i j n : Nat} {e : W.E} {y : Ev Loc} (he : W.H.ev e = .own t (t, i) j y) (hw : 8 ≤ wp t) (hn : W.rnd t i = n + 1) (h : 3459 ≤ W.pc t i ∧ W.pc t i < 5767 ∨ 6492 ≤ W.pc t i ∧ W.pc t i < 6502) :
    ∃ (iq : Nat) (q : W.E) (fp : List Loc) (sm : Strength Rd) (c : Cond) (v : Val) (u : Thread k) (iu : Nat) (a : W.E) (ya : Ev Loc), W.H.ev q = .own t (t, iq) 1 (.acc ⟨fp, .read sm (.wait c) v⟩) ∧ iq < i ∧ W.pc t iq = 3458 ∧
      u.1 = t.1 ∧ W.pc u iu = 1442 ∧ wp u = 4 ∧ W.rnd u iu = n + 1 ∧ W.H.ev a = .own u (u, iu) 0 ya ∧ W.H.tcgen05 a = false ∧ W.H.BasePath a q := by
  have hi := ev_len he
  have e1 := (W.way t).pot acE hi.le (show W.pc t i < tlen by unfold tlen; omega) (a := 0) (by
    change tab _ (W.pc t i) = _
    rcases h with h | h
    · simp [tab, ble_dec, blt_dec, show ¬W.pc t i < 286 by omega, show ¬W.pc t i < 1095 by omega, show ¬W.pc t i < 1107 by omega, show ¬W.pc t i < 3256 by omega, show ¬W.pc t i < 3437 by omega, h.1, h.2]
    · simp [tab, ble_dec, blt_dec, show ¬W.pc t i < 286 by omega, show ¬W.pc t i < 1095 by omega, show ¬W.pc t i < 1107 by omega, show ¬W.pc t i < 3256 by omega, show ¬W.pc t i < 3437 by omega, show ¬W.pc t i < 3459 by omega, show ¬W.pc t i < 5767 by omega, h.1, h.2])
  simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at e1
  have h6 : rnd W t i = cnt (W.st t) 3436 i := by unfold rnd; rw [epi_lp hw]
  obtain ⟨iq, q, v, k1, k2, k3, k4, -⟩ := epi_there S he (n := n) (by omega)
  obtain ⟨-, u, iu, a, -, -, g1, g2, -, g3, g4, g5, -, g6⟩ := tfull_heard S k4 k2 k3 le_rfl rfl
  rcases g5.hit.upd with ⟨-, sm, w, va, g7, -, -⟩ | ⟨va, g7⟩
  swap
  · obtain ⟨j', y', g8⟩ := g5.hit.root
    rw [g7] at g8; cases g8
  exact ⟨iq, q, _, _, _, v, u, iu, a, _, k4, k1, k2, g3, g1, g4, g2, g7, by simp [Exec.tcgen05, g7], g6.base (by simp [Exec.IsRestrictedFence, g7]) (by simp [Exec.IsRestrictedFence, k4])⟩
end World
end Lachesis.MegaMoeEightGpus
