import Kernels.MegaMoe.Jobs

/-! # What a task of the second matrix waited for, and in which order tickets are drawn -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

namespace World
/-- **Before a task of the second matrix was told, all first tickets up to its block were drawn**: its scheduler's polls had read so, from draws that came before. -/
theorem posted_gate {c n b s : Nat} (h : Job W c n 2 b s) : ∃ (u : Thread k) (iu : Nat), Told8 W c n 0 2 u iu ∧ ∀ o, o = 28 ∨ o = 32 → ∃ (i : Nat) (e a : W.E) (m : Nat) (cd : Cond) (v : Thread k) (i' p x : Nat), i < iu ∧
    W.H.ev e = .own u (u, i) 1 (.acc ⟨gl k (bufA k + o) 4, .read (.strong .relaxed .sys) (.wait cd) (.num m)⟩) ∧ 8 * b + 8 ≤ m % 2 ^ 32 ∧ W.Tix v i' p a x ∧ ctr v.1 p = o ∧ W.H.Before a e ∧ 8 * b + 7 ≤ x % 2 ^ 32 := by
  have TN := W.told_lanes
  obtain ⟨u, iu, J, s1, g, T, h1, -, h2, h3, h4, -, hW, h5, h6⟩ := job_won TN h.1 (by decide)
  obtain ⟨l1, -⟩ := won_low TN hW
  have hs : 1310 < s1 := by by_contra hn; unfold kd at h5; rw [ite_eq_left (by omega)] at h5; cases h5
  obtain ⟨-, j, rfl, hj⟩ := win_out TN hW.1 hW.2.1 hW.2.2.1 (h2.trans h1.1.le) h4 h3
  obtain ⟨j1, j2⟩ := hj hs
  have hb : b = T / wd s1 := by rw [h6 h.2.1 rfl]; simp only [Term.eval, hW.2.2.2.2.2.1]; exact Nat.mod_eq_of_lt (l1.trans (by decide))
  refine ⟨u, iu, h1, fun o ho => ?_⟩
  obtain ⟨i, e, m, cd, i1, i2, i3, i4⟩ := two_polls (show j < (W.runs u).length by have := h1.1; omega) h4 j1 (j2.trans hb.symm) (by omega) o ho
  obtain ⟨v, i', p, x, a, X, x1, -, x2, x3⟩ := poll_from (show o ∈ ctrL by rcases ho with rfl | rfl <;> decide) i2 i3 (by omega)
  exact ⟨i, e, a, m, cd, v, i', p, x, by omega, i3, i4, X, x1, x2, by omega⟩

/-- A ticket drawn before another's in execution has the smaller number. -/
theorem drawn_later {N : Nat → Nat} (TN : Lanes W N) {t u : Thread k} {i j p q x y : Nat} {e f : W.E} (X : W.Tix t i p e x) (Y : W.Tix u j q f y) (hc : ctr t.1 p = ctr u.1 q) (h : W.H.Before e f) : x % 2 ^ 32 < y % 2 ^ 32 := by
  have ho := ctr_in (c := t.1) (p := p)
  have hC := counted (W := W) ho
  have ha : e ∈ W.drawn (ctr t.1 p) := mem_drawn.2 ⟨_, _, _, _, X, rfl⟩
  have hb : f ∈ W.drawn (ctr t.1 p) := mem_drawn.2 ⟨_, _, _, _, Y, hc.symm⟩
  rw [tix_num TN X, tix_num TN Y, ← hc]
  have hne : e ≠ f := fun h1 => W.ha.time.1 e (by rw [← h1] at h; exact h)
  have hco : W.H.co e f := by
    obtain ⟨l0, hl0⟩ := List.exists_mem_of_ne_nil _ hC.ne
    refine (W.ha.wf.co_total e f (hC.rmw e ha).2.1 (hC.rmw f hb).2.1 ⟨l0, (hC.mem_fp ha).2 hl0, (hC.mem_fp hb).2 hl0⟩ hne).resolve_right fun h1 => ?_
    have h2 := hC.chain W.ha f hb e ha h1
    have h3 : W.H.Before f e := by
      clear h h1 hne ha hb X Y hc
      induction h2 with
      | single h => exact .single (.inr (.inr h.1.1))
      | tail _ h ih => exact ih.tail (.inr (.inr h.1.1))
    exact W.ha.time.1 e (h.trans h3)
  classical
  have := (CountedFp.lt_iff W.ha hC ha hb).1 hco
  unfold rank; convert this
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.posted_gate
#print axioms Lachesis.MegaMoe.World.drawn_later
