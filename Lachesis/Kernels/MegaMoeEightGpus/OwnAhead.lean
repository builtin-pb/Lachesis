import Kernels.MegaMoeEightGpus.OwnCross
import Kernels.MegaMoeEightGpus.FarewellTime

/-! # What a warp's barrier carries, in time as well -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

variable {k : Job} {C : Calls} {W : World k C}
namespace World
/-- **What a lane did before its warp's barrier is before what a mate does after it**, in time as well. -/
theorem warp_ahead {t u : Thread k} (hm : Mate t u) {L : List Nat} (hL : syncLs L = true) {i1 j1 i2 j2 : Nat} {e1 e2 : W.E} {y1 y2 : Ev Loc} (h1 : W.H.ev e1 = .own t (t, i1) j1 y1) (h2 : W.H.ev e2 = .own u (u, i2) j2 y2) (c1 : W.H.tcgen05 e1 = false) (c2 : W.H.tcgen05 e2 = false)
    (hn : W.pc t i1 ∉ L) (hlt : cntL L (W.st t) i1 < cntL L (W.st u) i2) : W.H.Ahead e1 e2 := by
  obtain ⟨i, a, j, y, -, g2, g3, g4, g5, g6, -, i', g8, -, -, -, g9, q, l, sc, d, v, g10, g11⟩ := warp_waited hm hL h2 c2 hlt
  have hi : i1 < i := by
    rcases Nat.lt_trichotomy i1 i with h | h | h
    · exact h
    · subst h; exact absurd g2 hn
    · have := cntL_mono (L := L) (st := W.st t) (show i + 1 ≤ i1 from h)
      simp only [cntL, show (W.st t i).pc ∈ L from g2, ite_true] at this; omega
  exact ⟨(path h1 g4 (.inl hi) c1 g5).trans g6, fun v hv => ⟨q, .inr ((hv.po W.X.po_trans (po h1 g4 (.inl hi)) g9).later.trans (before_time g11)), .inl (wait_holds g10 h2 (.inl g8))⟩⟩
end World
end Lachesis.MegaMoeEightGpus
