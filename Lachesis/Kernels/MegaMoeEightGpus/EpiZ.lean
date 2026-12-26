import Kernels.MegaMoeEightGpus.EpiF
import Kernels.MegaMoeEightGpus.EpiH

/-! # The numbers between the products are in order

What the first epilogue writes in a task is over for whoever is behind the task's last barrier: so for the mark or the count that says so, and by it for the loader that takes the slice. -/

namespace Lachesis.MegaMoeEightGpus.Epi
open Lachesis.MegaMoeEightGpus Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

/-- At the mark of a slice its task is behind the block. -/
theorem rnd_mark {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (hw : 8 ≤ wp t) (h : 5161 ≤ W.pc t i ∧ W.pc t i < 5189 ∨ W.pc t i = 5766) : W.rnd t i = tk W t i := by
  unfold World.rnd; rw [epi_lp hw]
  have h2 := (W.way t).pot tasksT hi (a := 0) (by change W.pc t i < tlen; unfold tlen; omega) (by
    change tab _ (W.pc t i) = _
    rcases h with h | h
    · simp only [tab, ble_dec, blt_dec, show ¬ W.pc t i < 286 by omega, show ¬ W.pc t i < 1095 by omega, show ¬ W.pc t i < 1107 by omega, show ¬ W.pc t i < 3256 by omega, show ¬ W.pc t i < 3437 by omega, show ¬ W.pc t i < 5161 by omega, show 5161 ≤ W.pc t i by omega, show W.pc t i < 5189 by omega, decide_true, decide_false, Bool.and_false, Bool.and_true, Bool.cond_false, Bool.cond_true]
    · rw [h]; decide)
  simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h2
  change _ = cntL [5160, 5765, 5777, 5787] _ _
  rw [cntL_cons (by decide), cntL_cons (by decide), cntL_cons (by decide), cntL_cons (by decide), cntL_nil]
  omega

theorem mid_forms : ∀ x ∈ midL, ∃ a y, line x.1 = (none, .st .weak (.sp .global) 2 a [y]) := by
  have h : (midL.all fun x => match line x.1 with | (none, .st .weak (.sp .global) 2 _ [_]) => true | _ => false) = true := by decide +kernel
  intro x hx
  have := List.all_eq_true.1 h x hx
  split at this
  · rename_i a y e; exact ⟨a, y, e⟩
  · cases this
theorem mid_bars : (∀ p ∈ rowCp, p ∉ barLs 2) ∧ (∀ p ∈ midL.map (·.1), p ∉ barLs 2) ∧ 5157 ∉ barLs 2 := by decide

/-- What is known of a write there: it is of data, a number, in the rank's own buffer; and over for whoever is behind the task's last barrier. -/
structure MidOut (W : World k C) (x : W.E) (t : Thread k) (i : Nat) : Prop where
  data : Plainly W x
  addr : W.H.address x = some (C.buffer k.r k.r)
  num : ∃ n, W.H.wv x = .num n
  gone : ∀ {u : Thread k} {iu j : Nat} {y : Ev Loc} {a : W.E}, W.H.ev a = .own u (u, iu) j y → t.1.val = u.1.val → 8 ≤ wp u → W.H.tcgen05 a = false → tk W t i < tk W u iu → ∃ f, W.H.BaseCause x f ∧ W.H.Surfaces x f ∧ W.H.BasePath f a

/-- **What a line of the first epilogue's writes in a task.** -/
theorem MidPut.out (front : SafeSm W 0 114688) {x : W.E} {o : Nat} {t : Thread k} {i n kd b s y : Nat} {cp : Bool} (h : MidPut W x o t i n kd b s y cp) (hl : W.H.In x (buf k o)) : MidOut W x t i := by
  obtain ⟨b1, b2, b3⟩ := mid_bars
  cases cp with
  | false =>
    obtain ⟨⟨u, hu⟩, -, -, j, a, L⟩ := h.store rfl
    obtain ⟨ad, v, hln⟩ := mid_forms _ hu
    obtain ⟨rfl, -, -, m, z, x', hm, -, -, -, -, -, rfl⟩ := st_word L.ev (.inl rfl) (by simp) (by decide) hln W.set.gpu hl
    have hev := L.ev
    have hg : W.H.tcgen05 x = false := by simp [Exec.tcgen05, hev]
    refine ⟨⟨by simp [Exec.obj, Exec.acc?, hev, Op.obj, Op.mapR], fun op hop _ => ?_, fun _ _ => ⟨x' % 2 ^ (8 * 2), by simp [Exec.wv, Exec.acc?, hev, Op.mapR]⟩⟩, ?_, ⟨x' % 2 ^ (8 * 2), by simp [Exec.wv, Exec.acc?, hev, Op.mapR]⟩, fun ha hc hw ht hlt => ?_⟩
    · simp only [Exec.acc?, hev, Option.mem_def, Option.some.injEq] at hop
      subst hop; simp [Op.defined, Op.mapR]
    · unfold Exec.address; rw [hev]; exact bytes_name W.set W.set.gpu (by decide)
    · exact ⟨x, ⟨x, .refl, .refl⟩, .inl (by simp [Exec.proxy, hev]), bar_cross (b := 2) hev ha hc (late_two h.warp) (late_two ⟨hw, W.wp_lt _⟩) (b2 _ (List.mem_map.2 ⟨_, hu, rfl⟩)) hlt hg ht⟩
  | true =>
    obtain ⟨hm, -, i0, x0, c, q, ev, ev0, shape⟩ := h.copy rfl
    obtain ⟨rfl, D, had, m, hnum⟩ := row_copied front ev ev0 hm shape
    have hne : x0.fp ≠ [] := by
      intro h0
      have : W.H.fp x = x0.fp.map k.byte := W.fp_unit ev
      unfold Exec.In at hl; rw [this, h0] at hl; cases hl
    have hiss : W.H.issueOf x = some i0 := by simp [Exec.issueOf, ev]
    refine ⟨⟨D.obj, D.data.2.2, fun _ _ => ⟨m, hnum⟩⟩, had hne, ⟨m, hnum⟩, fun ha hc hw ht hlt => ?_⟩
    obtain ⟨iu, l1, l2, l3, l4⟩ := bar_all (b := 2) (n := tk W t i) ha hc (late_two h.warp) (late_two ⟨hw, W.wp_lt _⟩) hlt
    obtain ⟨iw, -, w0, w, w1, w2, -, w3⟩ := drained ev0 rfl hm l1 l2 l3 l4
    have hcx := w3 x hiss D.obj
    exact ⟨w, hcx.reach, .inr (.inr (.inr ⟨⟨i0, hiss, by simp [Exec.asyncOp, ev0, AsyncOp.bulk]⟩, hcx, .inr fun t r k n => by rw [w1]; simp⟩)),
      bar_cross (b := 2) w1 ha hc (late_two h.warp) (late_two ⟨hw, W.wp_lt _⟩) (by rw [w0]; exact b3) (by change tk W t iw < _; rw [w2]; exact hlt) (by simp [Exec.tcgen05, w1]) ht⟩
end Lachesis.MegaMoeEightGpus.Epi
