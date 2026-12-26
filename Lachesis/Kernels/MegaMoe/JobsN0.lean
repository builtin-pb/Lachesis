import Kernels.MegaMoe.OwnRow2
import Kernels.MegaMoe.Farewell

/-! # No unit reads the tasks' words -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat}

namespace World
/-- A unit that only reads is at none of these words. -/
theorem no_feed (TN : Totals W N) {e i0 : W.E} {b : Access Loc W.E .unit} (hev : W.H.ev e = .unit i0 b) (hw : b.op.writes = false) {c o : Nat} (hl : W.H.In e (sm c o)) (ho : 205568 ≤ o) : False := by
  have hm : sm c o ∈ b.fp := by simp only [Exec.In, Exec.fp, hev] at hl; exact hl
  obtain ⟨t, i, y, h1, -, -, -, h2 | h2⟩ := feeds TN hev hw hm
  swap
  · omega
  obtain ⟨δ, h3, hδ⟩ : ∃ δ, (W.pc t i, δ) ∈ pullOut ∧ δ ≤ 2048 := by
    have key : ∀ p ∈ rowOuts, ∃ x ∈ pullOut, x.1 = p ∧ x.2 ≤ 2048 := by decide
    obtain ⟨⟨_, δ⟩, h3, rfl, h4⟩ := key _ h2
    exact ⟨δ, h3, h4⟩
  obtain ⟨-, -, -, ls, ld, r, w, u0, vd, h4, h5, h6, -, h7, -⟩ := out_events TN h3 h1
  have hro : wp t < 4 := by
    by_contra hc
    have h8 := role (in_run h1) (past_of h1) ((by decide : ∀ p ∈ rowOuts, 24 ≤ p) _ h2)
    have h9 := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 (by decide +kernel : (rowOuts.all fun p => (List.range 16).all fun w => (List.range 2).all fun r => !(roleAt p).testBit (2 * w + r) || Nat.blt w 4) = true) _ h2) (wp t) (List.mem_range.2 (W.wp_lt t))) (rk t) (List.mem_range.2 (rk_lt t))
    rw [h8] at h9; simp only [Bool.not_true, Bool.false_or, blt_dec, decide_eq_true_eq] at h9; omega
  rcases h7 hev with rfl | rfl
  · rw [h4] at hev; cases hev
    obtain ⟨o', h8, -, h9⟩ := h6 _ hm
    obtain ⟨-, rfl⟩ := sm_inj h8
    unfold rowAt at h9; omega
  · rw [h5] at hev; cases hev; cases hw

end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.no_feed
