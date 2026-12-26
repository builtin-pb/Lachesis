import Kernels.MegaMoeEightGpus.StageS
import Proofs.Kit.Cut

/-! # The rules of the stages' ring -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Exec.Ring2

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}
namespace World

/-- An update is of one record. -/
theorem hit_whose {t t' : Thread k} {i i' c c' o o' : Nat} {u u' : Upd} {a i0 i1 : W.E} (h : Hit W t i c o u a i0) (h' : Hit W t' i' c' o' u' a i1) : t = t' ∧ i = i' := by
  obtain ⟨j, y, h1⟩ := h.root
  obtain ⟨j', y', h1'⟩ := h'.root
  rcases h.upd with ⟨rfl, _, _, _, h2, -⟩ | ⟨v, h2⟩ <;> rcases h'.upd with ⟨rfl, _, _, _, h2', -⟩ | ⟨v', h2'⟩
  · rw [h2] at h2'; injection h2' with e1 e2 _ _; obtain rfl := k.th_inj e1; cases e2; exact ⟨rfl, rfl⟩
  · rw [h2] at h2'; cases h2'
  · rw [h2] at h2'; cases h2'
  · rw [h2] at h2'; injection h2' with e _; subst e; rw [h1] at h1'; cases h1'; exact ⟨rfl, rfl⟩

theorem hit_update {t : Thread k} {i c o x : Nat} {z : Int} {a i0 : W.E} (h : Hit W t i c o (.mb x z) a i0) : Update W.H a (.mb x z) ∧ W.H.obj a = true ∧ W.H.fp a = mb k c o := by
  rcases h.upd with ⟨-, sm, w', v, h6, ⟨o', sc, rfl⟩, hw⟩ | ⟨v, h6⟩
  · exact ⟨⟨.thread, o', sc, w', v, by simp [Exec.acc?, h6], by rcases hw with rfl | rfl <;> trivial⟩, by simp [Exec.obj, Exec.acc?, h6, Op.obj, Upd.obj], by first | exact fp_own_lone h6 mb_lone | exact fp_unit_lone h6 mb_lone⟩
  · exact ⟨⟨.unit, .release, .cluster, none, v, by simp [Exec.acc?, h6, Access.signal], trivial⟩, by simp [Exec.obj, Exec.acc?, h6, Op.obj, Upd.obj, Access.signal], by first | exact fp_own_lone h6 mb_lone | exact fp_unit_lone h6 mb_lone⟩

theorem updOf_mb (W : World k C) (c g j : Nat) : ∃ x z, updOf W c g j = .mb x z := by unfold updOf; split <;> exact ⟨_, _, rfl⟩
theorem _root_.Lachesis.MegaMoeEightGpus.full_kinds : ∀ y ∈ fullL, y.2 < 7 := by decide
theorem _root_.Lachesis.MegaMoeEightGpus.empty_kinds : ∀ y ∈ emptyL, y.2 < 2 := by decide

theorem stage_arrives {w : SW} {m p : Nat} {a : W.E} (h : (stageP W).arr w m p a) : p < ((stageP W).mode w m).slots ∧ Update W.H a (((stageP W).mode w m).upd p) ∧ W.H.obj a = true ∧ W.H.fp a = mb k w.c w.off := by
  obtain ⟨f, c, s⟩ := w
  cases f with
  | true =>
    obtain ⟨-, t, i, j, i0, -, -, hx, -, ⟨hc, rfl⟩, hh⟩ := arr_full.1 h
    have hj := full_kinds _ hx
    simp only at hj
    have hm : (stageP W).mode ⟨true, c, s⟩ m = .ring (if c % 2 = 0 then [tileB W c (turnOf W c (6 * m + s)) + 1024, matB W c (turnOf W c (6 * m + s)) + 512, 0] else [tileB W c (turnOf W c (6 * m + s)) + 1024, matB W c (turnOf W c (6 * m + s)) + 512]) [tileB W c (turnOf W c (6 * m + s)), 1024, matB W c (turnOf W c (6 * m + s)), 512] := by simp only [stageP, ite_true]
    have hu : (if c % 2 = 0 ∨ j < 2 then j else j - 1) < ((stageP W).mode ⟨true, c, s⟩ m).slots ∧ ((stageP W).mode ⟨true, c, s⟩ m).upd (if c % 2 = 0 ∨ j < 2 then j else j - 1) = updOf W c (6 * m + s) j := by
      rw [hm]
      by_cases hc2 : c % 2 = 0
      · simp only [hc2, true_or, ite_true]
        interval_cases j <;> exact ⟨by simp [Mode.slots], by simp [Mode.upd, updOf]⟩
      · have hj2 : j ≠ 2 := by rintro rfl; simp only [ite_true] at hc; apply hc2; rw [hc.2]; unfold ld; omega
        simp only [hc2, false_or, ite_false]
        interval_cases j <;> first | exact absurd rfl hj2 | exact ⟨by simp [Mode.slots], by simp [Mode.upd, updOf]⟩
    refine ⟨hu.1, ?_⟩
    rw [hu.2]
    obtain ⟨x, z, e⟩ := updOf_mb W c (6 * m + s) j
    rw [e] at hh ⊢
    exact hit_update hh
  | false =>
    obtain ⟨-, t, i, j, i0, -, -, hx, -, ⟨hc, rfl⟩, hh⟩ := arr_empty.1 h
    have hj := empty_kinds _ hx
    simp only at hj
    have hm : (stageP W).mode ⟨false, c, s⟩ m = .ring (if c % 2 = 0 then [0] else [0, 0]) [] := by simp only [stageP, Bool.false_eq_true, ite_false]
    have hu : p < ((stageP W).mode ⟨false, c, s⟩ m).slots ∧ ((stageP W).mode ⟨false, c, s⟩ m).upd p = .mb 1 0 := by
      rw [hm]
      by_cases hc2 : c % 2 = 0
      · have hj2 : p = 0 := by
          by_contra h0
          rw [ite_eq_right h0] at hc
          obtain ⟨h1, h2⟩ := hc
          unfold rk at h1; omega
        subst hj2; simp [hc2, Mode.slots, Mode.upd]
      · simp only [hc2, ite_false]
        interval_cases p <;> simp [Mode.slots, Mode.upd]
    refine ⟨hu.1, ?_⟩
    rw [hu.2]; exact hit_update hh

theorem stage_waits {w : SW} {q : W.E} (h : (stageP W).Wait w q) : W.H.fp q = mb k w.c w.off := by
  obtain ⟨m, -, t, i, g, o, sc, v, -, -, -, -, -, -, hq⟩ := h
  exact fp_own_lone hq mb_lone

theorem stage_seat {w : SW} {m p j r : Nat} {a : W.E} (h : (stageP W).arr w m p a) (h' : (stageP W).arr w j r a) : m = j ∧ p = r := by
  have fn : (∀ y ∈ fullL, ∀ y' ∈ fullL, y.1 = y'.1 → y.2 = y'.2) ∧ ∀ y ∈ emptyL, ∀ y' ∈ emptyL, y.1 = y'.1 → y.2 = y'.2 := by decide
  obtain ⟨f, c, s⟩ := w
  cases f with
  | true =>
    obtain ⟨-, t, i, j1, i0, -, -, hx, hg, ⟨-, rfl⟩, hh⟩ := arr_full.1 h
    obtain ⟨-, t', i', j2, i0', -, -, hx', hg', ⟨-, rfl⟩, hh'⟩ := arr_full.1 h'
    obtain ⟨rfl, rfl⟩ := hit_whose hh hh'
    obtain rfl : j1 = j2 := fn.1 _ hx _ hx' rfl
    exact ⟨by omega, rfl⟩
  | false =>
    obtain ⟨-, t, i, j1, i0, -, -, hx, hg, ⟨-, rfl⟩, hh⟩ := arr_empty.1 h
    obtain ⟨-, t', i', j2, i0', -, -, hx', hg', ⟨-, rfl⟩, hh'⟩ := arr_empty.1 h'
    obtain ⟨rfl, rfl⟩ := hit_whose hh hh'
    exact ⟨by omega, fn.2 _ hx _ hx' rfl⟩

theorem block_eq {t u : Thread k} (h1 : rk t = rk u) (h2 : ld t.1 = ld u.1) : t.1 = u.1 := Fin.ext (by unfold rk ld at *; omega)

theorem stage_unique (TN : Sums W) {w : SW} {m p : Nat} {a b : W.E} (h : (stageP W).arr w m p a) (h' : (stageP W).arr w m p b) : a = b := by
  obtain ⟨f, c, s⟩ := w
  cases f with
  | true =>
    obtain ⟨hs, t, i, j, i0, hp, hi, hx, hg, ⟨hc, rfl⟩, hh⟩ := arr_full.1 h
    obtain ⟨-, t', i', j', i0', hp', hi', hx', hg', ⟨hc', hj⟩, hh'⟩ := arr_full.1 h'
    have n2 : ∀ {t : Thread k} {j : Nat}, (if j = 2 then rk t = 1 ∧ c = ld t.1 else t.1.val = c) → c % 2 ≠ 0 → j ≠ 2 := fun h h1 h2 => by
      rw [ite_eq_left h2] at h; apply h1; rw [h.2]; unfold ld; omega
    obtain rfl : j = j' := by
      by_cases hc2 : c % 2 = 0
      · simpa only [hc2, true_or, ite_true] using hj
      · have := n2 hc hc2; have := n2 hc' hc2
        simp only [hc2, false_or] at hj
        split at hj <;> split at hj <;> omega
    obtain ⟨-, -, w1, r1⟩ := full_role hx hi hp rfl
    obtain ⟨-, -, w2, r2⟩ := full_role hx' hi' hp' rfl
    have hm : Mate t t' := ⟨by
      split at hc
      · rename_i h2; rw [ite_eq_left h2] at hc'; exact block_eq (hc.1.trans hc'.1.symm) (hc.2.symm.trans hc'.2)
      · rename_i h2; rw [ite_eq_right h2] at hc'; exact Fin.ext (hc.trans hc'.symm), w1.trans w2.symm⟩
    obtain ⟨rfl, rfl⟩ := act_one (List.mem_append_left _ hx) (List.mem_append_left _ hx') hm hi hi' hp hp' rfl rfl (hg.trans hg'.symm)
    have hr := List.getElem?_eq_getElem hi
    have := one_full TN hx hi hp hg hr (hit_valid hh hr) (c := c)
    rw [show (6 * m + s) % 6 = s by omega] at this
    exact hit_same hh hh' hr this
  | false =>
    obtain ⟨hs, t, i, j, i0, hp, hi, hx, hg, ⟨hc, rfl⟩, hh⟩ := arr_empty.1 h
    obtain ⟨-, t', i', j', i0', hp', hi', hx', hg', ⟨hc', rfl⟩, hh'⟩ := arr_empty.1 h'
    obtain ⟨-, -, w1, r1, -⟩ := empty_role hx hi hp rfl
    obtain ⟨-, -, w2, r2, -⟩ := empty_role hx' hi' hp' rfl
    have hm : Mate t t' := ⟨by
      split at hc
      · rename_i h2; rw [ite_eq_left h2] at hc'; exact block_eq (r1.trans r2.symm) (hc.2.trans hc'.2.symm)
      · rename_i h2; rw [ite_eq_right h2] at hc'; exact Fin.ext (hc.2.trans hc'.2.symm), w1.trans w2.symm⟩
    obtain ⟨rfl, rfl⟩ := act_one (j := p + 7) (List.mem_append_right _ (List.mem_map.2 ⟨_, hx, rfl⟩)) (List.mem_append_right _ (List.mem_map.2 ⟨_, hx', rfl⟩)) hm hi hi' hp hp' rfl rfl (hg.trans hg'.symm)
    have hr := List.getElem?_eq_getElem hi
    have := one_empty hx hi hp hr (hit_valid hh hr) (c := c) hg
    rw [show (6 * m + s) % 6 = s by omega] at this
    exact hit_same hh hh' hr this

/-! ## Coming back to a word -/

/-- **An update of a full word comes after a wait for the stage to be empty**, of its own thread; the relay's, after its wait for its own block's to be full. -/
theorem full_after (TN : Sums W) {c s m p : Nat} {a : W.E} (h : (stageP W).arr ⟨true, c, s⟩ m p a) : (∃ q, (stageP W).wait ⟨false, c, s⟩ m q ∧ W.H.Before q a) ∧ ¬(c % 2 = 0 ∧ p = 2) ∨ c % 2 = 0 ∧ p = 2 ∧ ∃ q, (stageP W).wait ⟨true, c + 1, s⟩ (m + 1) q ∧ W.H.Before q a := by
  obtain ⟨hs, t, i, j, i0, hp, hi, hx, hg, ⟨hc, hpj⟩, hh⟩ := arr_full.1 h
  obtain ⟨-, -, hw, -⟩ := full_role hx hi hp rfl
  obtain ⟨jr, yr, hroot⟩ := hh.root
  have hw6 : 4 ≤ wp t ∧ wp t ≤ 6 := by rw [hw]; split <;> [decide; (split <;> decide)]
  obtain ⟨jq, q, o, sc, v, h1, -, h3, -, h5, h6⟩ := stage_there TN hw6 hroot (n := 6 * m + s) (by omega)
  have hr := List.getElem?_eq_getElem hi
  have one := one_full TN hx hi hp hg hr (hit_valid hh hr) (c := c)
  rw [show (6 * m + s) % 6 = s by omega] at one h6
  have hb := hit_held h5 hh h1 (hit_shape hh hr one)
  by_cases hj : j = 2
  · rw [ite_eq_left hj] at hw hc
    right
    have e : t.1.val = c + 1 := by obtain ⟨h1, h2⟩ := hc; unfold rk ld at *; omega
    rw [hw, e] at h6
    have hc2 : c % 2 = 0 := by obtain ⟨h1, h2⟩ := hc; unfold ld at h2; omega
    refine ⟨hc2, by rw [hpj, ite_eq_left (.inl hc2), hj], q, ?_, hb⟩
    have : lapW 6 (6 * m + s) = m + 1 := by unfold lapW; rw [ite_eq_left rfl]; omega
    rw [this] at h6; exact h6
  · rw [ite_eq_right hj] at hw hc
    left
    have h7 : wp t ≠ 6 := by rw [hw]; split <;> decide
    rw [decide_eq_false h7, hc, show lapW (wp t) (6 * m + s) = m by unfold lapW; rw [ite_eq_right h7]; omega] at h6
    exact ⟨⟨q, h6, hb⟩, fun ⟨h8, h9⟩ => by rw [hpj, ite_eq_left (.inl h8)] at h9; exact hj h9⟩

/-- **An update of an empty word comes after its own thread's wait for the stage to be full.** -/
theorem empty_after (TN : Sums W) {c s m p : Nat} {a : W.E} (h : (stageP W).arr ⟨false, c, s⟩ m p a) : (p = 0 ∨ p = 1 ∧ c % 2 = 1) ∧ ∃ q, (stageP W).wait ⟨true, if p = 0 then ld c else c, s⟩ (m + 1) q ∧ W.H.Before q a := by
  obtain ⟨hs, t, i, j, i0, hp, hi, hx, hg, ⟨hc, rfl⟩, hh⟩ := arr_empty.1 h
  obtain ⟨-, -, hw, hrk, hkind⟩ := empty_role hx hi hp rfl
  obtain ⟨jr, yr, hroot⟩ := hh.root
  obtain ⟨jq, q, o, sc, v, h1, -, h3, -, h5, h6⟩ := stage_there TN (by omega) hroot (n := 6 * m + s) (by omega)
  have hr := List.getElem?_eq_getElem hi
  have one := one_empty hx hi hp hr (hit_valid hh hr) (c := c) hg
  rw [show (6 * m + s) % 6 = s by omega] at one h6
  have hb := hit_held h5 hh h1 (hit_shape hh hr one)
  have e : t.1.val = if p = 0 then ld c else c := by
    split at hc
    · rename_i h2; rw [ite_eq_left h2]; obtain ⟨h1, h2⟩ := hc; unfold rk ld at *; omega
    · rename_i h2; rw [ite_eq_right h2]; exact hc.2
  rw [hw, e, show lapW 6 (6 * m + s) = m + 1 by unfold lapW; rw [ite_eq_left rfl]; omega] at h6
  refine ⟨?_, q, h6, hb⟩
  rcases hkind with ⟨h0, -⟩ | ⟨h0, -⟩
  · exact .inl h0
  · subst h0; rw [ite_eq_right (by decide)] at e; exact .inr ⟨rfl, by rw [← e]; exact hrk⟩

section chain
variable (TN : Sums W) {e q : W.E} (E : (stageP W).Earlier W.H e) {c s m : Nat} (hb : W.H.Before q e)
include TN E hb

/-- Of a full stage: its block's loader had waited until it was empty. -/
theorem full_hears_empty (hq : (stageP W).wait ⟨true, c, s⟩ (m + 1) q) : ∃ q', (stageP W).wait ⟨false, c, s⟩ m q' ∧ W.H.Before q' e := by
  obtain ⟨a, h1, h2, -⟩ := E _ _ _ hq hb m (Nat.lt_succ_self m) 0 (by simp only [stageP, ite_true, Mode.slots]; split <;> simp)
  rcases full_after TN h1 with ⟨⟨q', h3, h4⟩, -⟩ | ⟨-, h3, -⟩
  · exact ⟨q', h3, h4.trans (h2.trans hb)⟩
  · cases h3
/-- And if it is the pair's first block's: the relay had waited until the other's was full. -/
theorem full_hears_full (hq : (stageP W).wait ⟨true, c, s⟩ (m + 1) q) (hc : c % 2 = 0) : ∃ q', (stageP W).wait ⟨true, c + 1, s⟩ (m + 1) q' ∧ W.H.Before q' e := by
  obtain ⟨a, h1, h2, -⟩ := E _ _ _ hq hb m (Nat.lt_succ_self m) 2 (by simp [stageP, Mode.slots, hc])
  rcases full_after TN h1 with ⟨-, h3⟩ | ⟨-, -, q', h3, h4⟩
  · exact absurd ⟨hc, rfl⟩ h3
  · exact ⟨q', h3, h4.trans (h2.trans hb)⟩
/-- Of an empty stage: the matrix unit had waited until it was full. -/
theorem empty_hears_full (hq : (stageP W).wait ⟨false, c, s⟩ (m + 1) q) : ∃ q', (stageP W).wait ⟨true, c, s⟩ (m + 1) q' ∧ W.H.Before q' e := by
  obtain ⟨a, h1, h2, -⟩ := E _ _ _ hq hb m (Nat.lt_succ_self m) (c % 2) (by simp only [stageP, Bool.false_eq_true, ite_false, Mode.slots]; split <;> simp <;> omega)
  obtain ⟨-, q', h3, h4⟩ := empty_after TN h1
  refine ⟨q', ?_, h4.trans (h2.trans hb)⟩
  have : (if c % 2 = 0 then ld c else c) = c := by split <;> [(unfold ld; omega); rfl]
  rw [this] at h3; exact h3
end chain

theorem stage_reuse (TN : Sums W) {w : SW} {m p : Nat} {a : W.E} (h : (stageP W).arr w (m + 1) p a) (E : (stageP W).Earlier W.H a) : ∃ q, (stageP W).wait w (m + 1) q ∧ W.H.Before q a := by
  obtain ⟨f, c, s⟩ := w
  cases f with
  | true =>
    rcases full_after TN h with ⟨⟨q, h1, h2⟩, -⟩ | ⟨hc, -, q, h1, h2⟩
    · exact empty_hears_full TN E h2 h1
    · obtain ⟨q1, h3, h4⟩ := full_hears_empty TN E h2 h1
      -- the matrix unit's signal is at the other block's word too
      obtain ⟨a1, h5, h6, -⟩ := E _ _ _ h3 h4 m (Nat.lt_succ_self m) 0 (by simp only [stageP, Bool.false_eq_true, ite_false, Mode.slots]; split <;> simp)
      obtain ⟨-, q2, h7, h8⟩ := empty_after TN h5
      rw [ite_eq_left rfl, show ld (c + 1) = c by unfold ld; omega] at h7
      exact ⟨q2, h7, h8.trans (h6.trans h4)⟩
  | false =>
    obtain ⟨hp, q, h1, h2⟩ := empty_after TN h
    by_cases hc : c % 2 = 0
    · rw [show (if p = 0 then ld c else c) = c by split <;> [(unfold ld; omega); rfl]] at h1
      exact full_hears_empty TN E h2 h1
    · rcases hp with rfl | ⟨rfl, -⟩
      · obtain ⟨q1, h3, h4⟩ := full_hears_full TN E h2 h1 (by simp only [ite_true]; unfold ld; omega)
        rw [ite_eq_left rfl, show ld c + 1 = c by unfold ld; omega] at h3
        exact full_hears_empty TN E h4 h3
      · exact full_hears_empty TN E h2 h1

theorem stage_floor (TN : Sums W) {w : SW} {j : Nat} {q : W.E} (h : (stageP W).wait w (j + 2) q) : ∃ r, (stageP W).wait w (j + 1) r ∧ W.H.po r q := by
  obtain ⟨f, c, s⟩ := w
  obtain ⟨hs, t, i, g, o, sc, v, hi, hc, hpc, hg, hgs, hm, hq⟩ := h
  simp only at hs hc hgs hm
  have hw : 4 ≤ wp t ∧ wp t ≤ 6 ∧ f = decide (wp t = 6) ∧ j + 2 = lapW (wp t) g := by
    cases f <;> simp only [Bool.false_eq_true, ite_true, ite_false] at hm
    · have : wp t ≠ 6 := by omega
      exact ⟨by omega, by omega, (decide_eq_false this).symm, by simp [lapW, this, hm.2]⟩
    · exact ⟨by omega, by omega, (decide_eq_true hm.1).symm, by simp [lapW, hm.1, hm.2]⟩
  obtain ⟨h4, h6, rfl, hl⟩ := hw
  have hg5 : 6 ≤ g ∧ lapW (wp t) (g - 6) = j + 1 := by unfold lapW at hl ⊢; split at hl <;> rename_i h7 <;> simp only [h7, ite_true, ite_false] <;> omega
  obtain ⟨jq, r, o', sc', v', h1, -, -, -, h2, h3⟩ := stage_there TN ⟨h4, h6⟩ hq (n := g - 6) (by omega)
  rw [hg5.2, show (g - 6) % 6 = s by omega, hc] at h3
  exact ⟨r, h3, po h2 hq (.inl h1)⟩

theorem stage_word (TN : Sums W) {w : SW} (h : (stageP W).Active w) : ∃ z, (stageP W).Word W.H w z := by
  have S : ∀ {a : W.E}, (stageP W).Arr w a → W.H.obj a = true ∧ W.H.fp a = mb k w.c w.off := fun ⟨m, p, h⟩ => (stage_arrives h).2.2
  have Q : ∀ {q : W.E}, (stageP W).Wait w q → W.H.fp q = mb k w.c w.off := fun h => stage_waits h
  have go : w.s < 6 ∧ ∃ (e : W.E) (t : Thread k) (i j : Nat) (y : Ev Loc), W.H.ev e = .own t (t, i) j y ∧ (279 ≤ W.pc t i ∧ W.pc t i < 6503) ∧ ld w.c = ld t.1 := by
    obtain ⟨e, ⟨m, p, h⟩ | ⟨m, h⟩⟩ := h
    · obtain ⟨f, c, s⟩ := w
      cases f with
      | true =>
        obtain ⟨hs, t, i, j, i0, -, -, hx, -, ⟨hc, -⟩, hh⟩ := arr_full.1 h
        obtain ⟨jr, yr, hroot⟩ := hh.root
        exact ⟨hs, i0, t, i, jr, yr, hroot, (by decide : ∀ y ∈ fullL, 279 ≤ y.1 ∧ y.1 < 6503) _ hx, by change ld c = _; split at hc <;> [(rw [hc.2]; unfold ld; omega); rw [hc]]⟩
      | false =>
        obtain ⟨hs, t, i, j, i0, -, -, hx, -, ⟨hc, -⟩, hh⟩ := arr_empty.1 h
        obtain ⟨jr, yr, hroot⟩ := hh.root
        exact ⟨hs, i0, t, i, jr, yr, hroot, (by decide : ∀ y ∈ emptyL, 279 ≤ y.1 ∧ y.1 < 6503) _ hx, by change ld c = _; split at hc <;> [exact hc.2.symm; rw [hc.2]]⟩
    · obtain ⟨hs, t, i, g, o, sc, v, -, hc, hpc, -, -, -, hq⟩ := h
      refine ⟨hs, e, t, i, _, _, hq, ?_, by rw [hc]⟩
      have : ∀ w r, ∀ p ∈ stLs w r, 279 ≤ p ∧ p < 6503 := fun w r => by
        unfold stLs
        cases Nat.beq w 4 <;> cases Nat.beq w 5 <;> cases Nat.beq w 6 <;> cases Nat.beq r 0 <;> decide
      exact this _ _ _ hpc
  obtain ⟨hs, e, t, i, j, y, he, h242, hc⟩ := go
  exact start_word hs he h242 hc TN S Q

/-- **The plan of the stages is kept.** -/
theorem stage_ruled (TN : Sums W) : (stageP W).Rules W.H where
  finite := W.he.finite_noninitial
  valid w m := by
    have h := tileB_in W w.c (turnOf W w.c (6 * m + w.s))
    have h2 := matB_in W w.c (turnOf W w.c (6 * m + w.s))
    simp only [stageP]
    split <;> split <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega
  next w m := by
    simp only [stageP]
    split <;> split <;> simp [Mode.state, Mode.came, Mode.debt, Mode.brought, Mode.told]
  word w h := stage_word TN h
  bounds h := (stage_arrives h).1
  unique h h' := stage_unique TN h h'
  seat h h' := stage_seat h h'
  update h := (stage_arrives h).2.1
  test := by
    rintro w m q ⟨-, t, i, g, o, sc, v, -, -, -, -, -, -, hq⟩
    refine .inl ⟨by simp only [stageP]; split <;> rfl, _, _, _, _, _, _, _, hq⟩
  reuse h E := stage_reuse TN h E
  floor h _ := stage_floor TN h
end World
end Lachesis.MegaMoeEightGpus
