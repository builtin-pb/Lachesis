import Kernels.MegaMoeEightGpus.CountR
import Kernels.MegaMoeEightGpus.Spec

/-!
# The beginning: the pair's two blocks meet

Up to line 278 a thread reads one parameter and meets four or five times. So its meetings go well (`dawn`), and past line 278 all threads of the pair have been at line 277, their barriers initialized. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

/-- The first meetings' lines. -/
def firsts : List (Nat × Int) := [(23, 1), (118, 1), (119, 1), (146, 1), (191, 1), (277, 1), (278, 1)]
/-- How far the visits to the first lines stand, for the warps that allocate and initialize, and for the others. -/
def dawn23 : List (Nat × Nat × Int) := [(0, 24, 0), (24, 27, 1), (117, 119, 1), (119, 120, 2), (120, 122, 3), (138, 142, 3), (143, 147, 3), (147, 148, 4), (188, 192, 3), (192, 278, 4), (278, 279, 5), (279, 280, 6)]
def dawnX : List (Nat × Nat × Int) := [(0, 24, 0), (24, 119, 1), (119, 120, 2), (120, 126, 3), (127, 143, 3), (148, 188, 3), (277, 278, 3), (278, 279, 4), (279, 280, 5)]

theorem er23 : ∀ j ∈ [4, 5, 6, 7], ∀ q < tlen, potR (tab dawn23) firsts j q = true := tabR_ok (by decide +kernel)
theorem erX : ∀ j ∈ [0, 1, 2, 3, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], ∀ q < tlen, potR (tab dawnX) firsts j q = true := tabR_ok (by decide +kernel)

/-- How often a warp has met when it leaves line 278. -/
def dl (w : Nat) : Nat := if w = 2 ∨ w = 3 then 6 else 5

theorem firsts_after : ((List.range tlen).all fun p => Nat.blt p 279 || (decide (wt firsts p = 0) && (Warp.succs p (line p).1 (line p).2).all fun q => Nat.ble 279 q)) = true := by decide +kernel
theorem firsts_into : ((List.range 279).all fun p => (Warp.succs p (line p).1 (line p).2).all fun q => Nat.ble q 279) = true := by decide +kernel
theorem firsts_only : ((List.range 279).all fun p => (line p).2.mask.isNone || Nat.blt 0 (wt firsts p).toNat) = true ∧ ((List.range len).all fun p => !(decide (0 < wt firsts p)) || ((line p).2.mask.isSome && Nat.blt p 279)) = true := by decide +kernel

/-- A line that goes on to a line. -/
def onward (p : Nat) : Bool := match line p with
  | (none, .bra q) => Nat.blt q tlen
  | (some (_, true), .bra q) => Nat.blt q tlen && Nat.blt (p + 1) tlen
  | (_, i) => plain i && !i.holds && Nat.blt (p + 1) tlen
theorem firsts_stay : ((List.range 279).all onward) = true := by decide +kernel

theorem Way.stays {e : Env Nat Loc} {rs : List Rec} {z : State} {st : Nat → State} {ρ : Nat → Valuation} (T : Way e rs z st ρ) {i : Nat} (hi : i < rs.length) (h : onward (st i).pc = true) : (st (i + 1)).pc ≠ e.code.length := by
  have N := T.nx hi
  have hc : tlen ≤ e.code.length := by have := T.code.cases; unfold tlen; omega
  unfold onward at h
  split at h
  · rename_i q hl; rw [Nat.blt_eq] at h; rw [(N.goes hl).1]; omega
  · rename_i c q hl
    rw [Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq] at h
    obtain ⟨v, -, h2, -⟩ := N.branch hl
    rw [h2]; split <;> omega
  · rename_i g i0 h1 h2 hl
    simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq] at h
    rw [N.straight hl h.1.1 (.inl h.1.2)]; omega

namespace World

theorem first_level (W : World k C) {t : Thread k} : (∀ q < tlen, potR (tab (if wp t = 2 ∨ wp t = 3 then dawn23 else dawnX)) firsts (2 * wp t + rk t) q = true) := by
  have h1 := rk_lt t
  have h2 := W.wp_lt t
  split
  · refine er23 _ ?_; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  · refine erX _ ?_; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega

/-- Past line 278 a thread has been at its first lines, once each, and never comes back. -/
theorem past_dawn {t : Thread k} : ∀ {i}, skip (env k t) ≤ i → i ≤ (W.runs t).length → W.Past t i → 279 ≤ W.pc t i → weigh (W.st t) firsts i = dl (wp t) := by
  have T := W.way t
  intro i
  induction i with
  | zero => intro hs _ _ h; have h0 := T.at_skip (by omega); rw [show skip (env k t) = 0 by omega] at h0; rw [show W.pc t 0 = 0 from h0] at h; omega
  | succ i ih =>
    intro hs hi hp h
    have hs : skip (env k t) ≤ i := by
      by_contra h0
      have := T.at_skip (by omega); rw [show skip (env k t) = i + 1 by omega] at this; rw [show W.pc t (i + 1) = 0 from this] at h; omega
    have hl := T.lt_text (i := i) hs (by omega)
    by_cases h1 : 279 ≤ W.pc t i
    · have h2 := List.all_eq_true.1 firsts_after _ (List.mem_range.2 hl)
      rw [Bool.or_eq_true, blt_dec, decide_eq_true_eq, Bool.and_eq_true, decide_eq_true_eq] at h2
      rw [weigh_succ, ih hs (by omega) (hp.mono (by omega)) h1, (h2.resolve_left (by change ¬W.pc t i < 279; omega)).1]; simp
    · have h242 : W.pc t (i + 1) = 279 := by
        rcases T.goes (i := i) (by omega) with h3 | ⟨h3, -⟩
        · exfalso
          have h4 := T.stays (i := i) (by omega) (List.all_eq_true.1 firsts_stay _ (List.mem_range.2 (by change W.pc t i < 279; omega)))
          exact h4 h3
        · have h2 := List.all_eq_true.1 (List.all_eq_true.1 firsts_into _ (List.mem_range.2 (by change W.pc t i < 279; omega))) _ h3
          rw [ble_dec, decide_eq_true_eq] at h2
          change W.pc t (i + 1) ≤ 279 at h2; omega
      have h3 := potR_at (W := W) (t := t) (first_level W) (i := i + 1) hi hp (a := dl (wp t)) (by rw [h242]; decide) (by
        rw [h242]; unfold dl; split <;> decide +kernel)
      exact h3
end World
end Lachesis.MegaMoeEightGpus
