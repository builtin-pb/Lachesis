import Kernels.MegaMoeEightGpus.Params
import Kernels.MegaMoeEightGpus.Moves
import Kernels.MegaMoeEightGpus.Site

/-! # The address of the rank's own buffer, as every thread has it -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

theorem d117 : domOk 117 [(118, 6503)] = true := by decide +kernel

/-- What the last visit to a line that dominates a region gave, a thread still has in the region. -/
theorem World.given_at (W : World k C) {K : Nat} {l : List (Nat × Nat)} (hD : domOk K l = true) (hK : K < 6503 ∧ within l K = false) {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (h : within l (W.pc t i) = true) (hl : W.pc t i < tlen) {n x : Nat} (hx : (Instr.dsts (line K).2)[n]? = some x) (hn : n < 8) :
    ∃ j < i, W.pc t j = K ∧ W.ρ t i (ans K n) = ((W.st t (j + 1)).regs x).getD 0 := by
  have T := W.way t
  obtain ⟨j, h1, h2, h3⟩ := T.since_dom hD hi h hl
  refine ⟨j, h1, h2, ?_⟩
  have h5 := T.gave (i := j) (by omega) (k := n) (r := x) (by rw [h2]; exact hx) hn
  rw [h2] at h5
  have h6 := T.hold_ans (K := K) (k := n) (i := j + 1) (j := i) hn (by have := hK.1; change K < 6505; omega) (by omega) hi fun m h7 h8 h9 => by
    have := h3 m (by omega) (by omega)
    rw [h9, hK.2] at this; cases this
  rw [h6, h5]

/-- **The buffer's address**, as every thread has it from line 118 on. -/
theorem World.buf_at {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (h : 118 ≤ W.pc t i) (hl : W.pc t i < tlen) : W.ρ t i 1036 = C.buffer k.r k.r := by
  obtain ⟨j, h1, h2, h3⟩ := W.given_at (K := 117) d117 (by decide) hi (by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; exact ⟨h, hl⟩) hl (n := 0) (x := 103) (by rfl) (by decide)
  have h4 := World.param p117 (i := j) (by omega) (hp j h1) (hp.mono h1.le) h2
  change W.ρ t i (ans 117 0) = _
  rw [h3, h4]; exact W.set.host.peers.1
end Lachesis.MegaMoeEightGpus
