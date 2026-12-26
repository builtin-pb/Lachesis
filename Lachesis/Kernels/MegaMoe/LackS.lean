import Kernels.MegaMoe.TaskD
import Kernels.MegaMoe.Slices
import Kernels.MegaMoe.LackS9

/-! # What the waits on the device's memory lack -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

namespace World

variable (S : W.Stopped)
include S

/-- Every row is there; and no task has the fourth kind; and no second task has begun to count where a first is still to be written. -/
theorem no_lack {t : Thread k} {i : Nat} (h : W.Real t i) : W.pc t i ≠ 1437 ∧ W.pc t i ≠ 1443 ∧ W.pc t i ≠ 2965 := ⟨no_1437 S h, no_1443 S h, no_2965 S h⟩
/-- A loader waits for a slice of the numbers between the products: an epilogue has not written it, in the round of its pair that has the slice's task. -/
theorem lack_slice {t : Thread k} {i n b s : Nat} (h : W.Real t i) (hp : W.pc t i = 1483) (hn : rnd W t i = n + 1) (hj : Job W (ld t.1) n 2 b s) :
    ∃ u iu c' n' s', W.Real u iu ∧ 8 ≤ wp u ∧ ld u.1 = c' ∧ Job W c' n' 1 b s' ∧ (rnd W u iu ≤ n' ∨ rnd W u iu = n' + 1 ∧ W.pc u iu ≠ 2918) := by
  have h' := h
  obtain ⟨-, j, a, hh, hno⟩ := h'
  have TN := W.told_all_right
  obtain ⟨-, h64, h16⟩ := buf_room W
  -- its task, and the mark that it lacks
  obtain ⟨n1, u1, iu1, a1, a2⟩ := la_word (p := 1379) (x := 0) (by simp) hh.lt hh.past (by omega)
  obtain rfl : n1 = n := by omega
  have hll : ld (ld t.1) = ld t.1 := by unfold ld; omega
  have hk : W.ρ t i 11132 = 2 := post_pair ⟨_, _, a2⟩ hj.1 hll.symm
  obtain ⟨n2, u2, iu2, b1, -, b3, -, h87, early⟩ := la_task S h (by omega) (by omega)
  obtain rfl : n2 = n1 := by omega
  have hb : W.ρ t i 11140 = b := post_pair ⟨_, _, b3⟩ hj.2.1 hll.symm
  obtain ⟨g16, r, hr, hbit⟩ := kept_lacks hh.lt hh.past hp
  -- its poll
  obtain ⟨l1, l2, l3, -, -⟩ := line1483
  have Nx := W.nx (List.getElem?_eq_getElem hh.lt)
  have hva : (W.st t i).val (env k d t) (.disp 1104 64 0) = some (bufA k + 8426240 + 8 * b) := by
    obtain ⟨tm, h1, h2⟩ := (Option.any_eq_true _ _).1 l2
    rw [rd_ok Nx.win Nx.lt32 Nx.on.2 (a := .disp 1104 64 0) (by rw [show (W.st t i).pc = 1483 from hp]; exact h1), ← strip_eval, sameT_eq h2, word_eval (buf hh.lt.le hh.past (by omega) Nx.lt) h64 (by omega), hb, Nat.mod_eq_of_lt (by omega)]
  have v2 := rd_ok Nx.win Nx.lt32 Nx.on.2 (a := .reg 1135) (by rw [show (W.st t i).pc = 1483 from hp]; exact l3)
  obtain ⟨c, u0, rfl, hc⟩ := hh.spin hno ((congrArg line hp).trans l1) (.inr ⟨1135, rfl, by decide, v2⟩) hva (by omega) (by omega) (by omega) (by decide)
  have lacks : ∀ {w : W.E} {u : Thread k} {m : Nat}, W.MarkAt b w u m → amt W w ≠ 2 ^ (2 * W.ρ t i 123809 + r) := fun {w u m} hM ha => by
    obtain ⟨w', w1, ⟨z, w2, w3, w4⟩, w5⟩ := marks_last S early (by omega) (by omega) hM ha
    have hlen : (gl k (bufA k + 8426240 + 8 * b) 8).length = 8 := (gl_at W (by omega) (by omega)).1
    refine hh.number S (fun l hl => bits_gl (by omega) (by omega) hl) (fun h0 => by rw [h0] at hlen; cases hlen) w1 w2 (by rw [hlen]; exact w3) w5 (hc _ ?_)
    rw [op_eq]
    refine ite_eq_right fun he => ?_
    rw [Nat.mod_eq_of_lt w3, Term.eval] at he
    rw [he, hbit] at w4; cases w4
  -- the first task of that slice is told
  obtain ⟨c0, n', hc0, hJ, all⟩ := first_told S hj g16
  obtain ⟨v, v1, v2', -⟩ := W.thread (ld c0 + r) 8 0 (by unfold ld; omega) (by decide) (by decide)
  have hlv : ld v.1 = ld c0 := by rw [v1]; unfold ld; omega
  by_contra hno'
  have hlvv : ld (ld v.1.val) = ld c0 := by rw [hlv]; unfold ld; omega
  have through : ∀ u, Mate v u → ∃ m, m < (W.runs u).length ∧ W.Past u (m + 1) ∧ W.pc u m = 4922 ∧ cnt (W.st u) 2918 m = n' + 1 := fun u hm => by
    refine epi_through S (by rw [← hm.2]; omega) (by rw [← hm.1]; exact hlv.symm) hJ fun {u' iu} hm' hR => ?_
    have hm2 : Mate v u' := ⟨hm.1.trans hm'.1, hm.2.trans hm'.2⟩
    by_contra hcon
    refine hno' ⟨u', iu, _, n', _, hR, by rw [← hm2.2]; omega, rfl, all _ (by rw [← hm2.1]; exact hlvv), ?_⟩
    by_cases h1 : rnd W u' iu ≤ n'
    · exact .inl h1
    · exact .inr ⟨by omega, fun h2 => hcon (.inr ⟨by omega, h2⟩)⟩
  obtain ⟨w, u, m, hm, hM, hcm⟩ := mark_there TN v2' (all _ hlv) through
  obtain ⟨n3, s3, z, c1, c2, c3, c4, c5⟩ := mark_is TN hM
  rw [epi_count (by omega)] at c3
  obtain rfl : n3 = n' := by omega
  have hs3 : s3 = W.ρ t i 123809 := post_pair c4.2.2 hJ.2.2 (by rw [← hm.1]; exact hlv)
  have hrk : rk u = r := by unfold rk; rw [← hm.1, v1]; unfold ld; omega
  exact lacks hM (by unfold amt; rw [c5, hs3, hrk])
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.no_lack
#print axioms Lachesis.MegaMoe.World.lack_slice
