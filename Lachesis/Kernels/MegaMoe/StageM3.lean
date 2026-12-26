import Kernels.MegaMoe.StageM2

/-! # The updates of the rings of the matrix work fall into their blocks' lives -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Exec.Ring2

set_option maxRecDepth 100000

theorem signals_freed : freedAt 6 0 2209 0 = true ∧ freedAt 6 0 2306 0 = true ∧ freedAt 6 0 2318 0 = true ∧ standIn 6 0 2209 1 16 = true ∧ standIn 6 0 2306 1 16 = true := by decide +kernel

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

namespace World
theorem behind_end {v : Thread k} (hc : Con v) {m : Nat} (h : W.pc v m = 5923) : within (exitS v) (W.pc v m) = true := by
  rw [h]; exact con_all (P := fun w r => within (exitOf w r).2.2.2 5923) (by decide) W hc

/-- A tokens' loader that is through has waited five steps beyond each round that had a task. -/
theorem end_steps {v : Thread k} (hw : wp v = 4) {m g c : Nat} (hm : m < (W.runs v).length) (hp : W.Past v m) (hpc : W.pc v m = 5923) (hL : Live W c (g / 16)) (hl : ld v.1 = ld c) : g + 5 < stp W v m := by
  have hc : Con v := ⟨by omega, by omega⟩
  obtain ⟨n, j, h1, h2, -⟩ := exit_late hc hm hp (behind_end hc hpc) hL hl
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := by
    cases m with
    | zero => exact absurd ((W.way v).pc0.symm.trans hpc) (by decide)
    | succ m => exact ⟨m, rfl⟩
  have h3 := from_role (t := v) (i := m) (by omega) hp (by rw [hpc]; decide)
  rw [hw, hpc, end_preds.1 _ (rk_lt v), List.mem_singleton] at h3
  have hK : (lp v).K = 1377 := by unfold lp; rw [hw]; rfl
  have h4 : rnd W v (m + 1) = rnd W v m := by
    unfold rnd; rw [hK, cnt, ite_eq_right (by rw [show (W.st v m).pc = 5922 from h3]; decide)]; rfl
  have h5 : stp W v (m + 1) = stp W v m := by
    show cntL _ _ _ = _
    rw [cntL, ite_eq_right (by rw [show (W.st v m).pc = 5922 from h3, hw]; exact end_preds.2.1)]; rfl
  obtain ⟨J, h6, h7⟩ := stands (s := .is 5) (by omega) (show m < _ by omega) (hp.mono (Nat.le_succ m)) (by rw [hw, h3]; rfl)
  have h6 : J = 5 := h6
  omega
/-- And an epilogue's for the products of each such round. -/
theorem end_rounds {v : Thread k} (hw : 8 ≤ wp v) {m n c : Nat} (hm : m < (W.runs v).length) (hp : W.Past v m) (hpc : W.pc v m = 5923) (hL : Live W c n) (hl : ld v.1 = ld c) : n < cnt (W.st v) 2940 m := by
  have hc : Con v := ⟨by omega, by omega⟩
  obtain ⟨N, j, h1, h2, h3, h4, h5, -⟩ := exit_late hc hm hp (behind_end hc hpc) hL hl
  have h6 := (W.way v).pot acE (show j ≤ _ by omega) ((W.way v).pc_lt (show j < _ by omega)) (a := 1) (by rw [show (W.st v j).pc = exitB v from h4]; exact end_preds.2.2 _ (W.wp_lt v) hw _ (rk_lt v))
  simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h6
  rw [epi_rnd hw] at h5
  have := (W.way v).cnt_mono (K := 2940) h3.le
  omega

/-- What issued an update, or made it. -/
theorem hit_root {t : Thread k} {i c o : Nat} {u : Upd} {a i0 : W.E} (h : Hit W t i c o u a i0) : a = i0 ∨ W.H.issueOf a = some i0 := by
  rcases h.upd with ⟨h, -⟩ | ⟨v, h⟩
  · exact .inl h
  · exact .inr (by simp [Exec.issueOf, h])

variable (hx : (k.prog d).Executes W.runs W.H) (hd : (k.prog d).Complete W.runs)
include hx hd

/-- A thread's own update before the farewell. -/
theorem life_own {t : Thread k} {i c c' o n : Nat} {z : Int} {a i0 : W.E} (hc : c < 148) (hl : ld c = ld t.1) (h : Hit W t i c' o (.mb n z) a i0) (hf : W.pc t i ∈ ringFs) (hcon : Con t) {rc : Rec} (hr : (W.runs t)[i]? = some rc) {x : Access Loc Empty .thread} (hrc : rc = ⟨[[.acc x]], []⟩) : W.H.InLifetime c a := by
  obtain ⟨j, y, hroot⟩ := h.root
  obtain ⟨rfl, hev⟩ := own_lone hr hroot ((hit_root h).imp Eq.symm id) hrc
  have hi : i < (W.runs t).length := (List.getElem?_eq_some_iff.1 hr).1
  refine lives hx hd told_all_right hc hev (ringFs_text _ hf).1 hl (.inl rfl) hev (fore_ring hcon hi (past_of hev) hf) ?_ (.inl rfl)
  rcases h.upd with ⟨-, _, _, _, h6, -⟩ | ⟨_, h6⟩
  · simp [Exec.tcgen05, h6]
  · rw [h6] at hev; cases hev

/-- **An update of a stage's word falls into its block's life.** -/
theorem stage_life {w : SW} {m p o : Nat} {a : W.E} (h : (stageP W).arr w m p a) (hr : W.H.Remote a (sm w.c o)) : W.H.InLifetime w.c a := by
  have TN := told_all_right W
  obtain ⟨f, c, s⟩ := w
  have away : ∀ {t : Thread k} {i o' : Nat} {u : Upd} {i0 : W.E}, Hit W t i c o' u a i0 → t.1.val ≠ c := fun {t i o' u i0} hh h1 => hr.2.2.2 (by rw [hit_origin hh, h1]; exact (home_sm W c o).1.symm)
  cases f with
  | true =>
    obtain ⟨hs, t, i, j, i0, hp, hi, hxl, hg, ⟨hc, -⟩, hh⟩ := arr_full.1 h
    have hj : j = 2 := by
      by_contra hj; rw [ite_eq_right hj] at hc; exact away hh hc
    subst hj
    simp only [ite_true] at hc
    obtain ⟨-, -, hw, -⟩ := full_role hxl hi hp rfl
    simp only [ite_true] at hw
    have hr' := List.getElem?_eq_getElem hi
    have hcon : Con t := ⟨by omega, by omega⟩
    have hf : W.pc t i ∈ ringFs := by
      have : ∀ y ∈ fullL, y.2 = 2 → y.1 ∈ ringFs := by decide
      exact this _ hxl rfl
    rcases full_rec TN (g := 5 * m + s) hxl hi hp rfl hg hr' (hit_valid hh hr') with ⟨sem, u, -, hrc⟩ | ⟨h3, -⟩
    · exact life_own hx hd (show c < 148 by rw [hc.2]; have := W.set.cta t; unfold ld; omega) (by change ld c = _; rw [hc.2]; unfold ld; omega) hh hf hcon hr' hrc
    · omega
  | false =>
    obtain ⟨hs, t, i, j, i0, hp, hi, hxl, hg, ⟨hc, rfl⟩, hh⟩ := arr_empty.1 h
    have hj : p = 0 := by
      by_contra hj; rw [ite_eq_right hj] at hc; exact away hh hc.2
    subst hj
    simp only [ite_true] at hc
    obtain ⟨h24, -, hw, hrk, hkind⟩ := empty_role hxl hi hp rfl
    have hpc : W.pc t i = 2209 ∨ W.pc t i = 2306 := by
      rcases hkind with ⟨-, h⟩ | ⟨h, -⟩
      · exact h
      · cases h
    have hc148 : c < 148 := by have := W.set.cta t; have := hc.2; unfold ld at this; omega
    -- the step's round had a task
    obtain ⟨f1, f2, -, f4, f5⟩ := signals_freed
    have hcon : Con t := ⟨by omega, by omega⟩
    have hA := slot_freed (W := W) (x := 0) hi (by rw [hw, hrk]; rcases hpc with h | h <;> rw [h] <;> [exact f1; exact f2])
    obtain ⟨J, -, j2, j3⟩ := stand_steps (W := W) (lo := 1) (hi := 16) (by omega) hi hp (by rw [hw, hrk]; rcases hpc with h | h <;> rw [h] <;> [exact f4; exact f5])
    have hL : Live W c ((5 * m + s) / 16) := live_at hcon hi.le hp (by omega) hc.2
    -- the tokens' loader's wait five steps on
    obtain ⟨v, v1, v2, -⟩ := W.thread c 4 0 hc148 (by decide) (by decide)
    obtain ⟨z, mz, z1, z2, z3, z4⟩ := ended_at hx hd v
    obtain ⟨jq, q, o', sc, x, q1, q2, q3, -, q5, -⟩ := stage_there TN (t := v) (by omega) z3 (end_steps v2 z1 z2 z4 hL (by rw [v1]))
    obtain ⟨⟨u, iu, a', i0', b1, b2, b3, b4, b5, b6, b7, b8, -⟩, -⟩ := empty_heard q5 (.inl v2) q2 q3 (g' := 5 * m + s) (by omega) (by omega)
    have ha : (stageP W).arr ⟨false, c, s⟩ m 0 a' := arr_empty.2 ⟨hs, u, iu, 0, i0', b2, b1, by rcases b3 with h | h <;> rw [h] <;> decide, b4, ⟨by simp only [ite_true]; exact ⟨b5, by rw [b6, v1]⟩, rfl⟩, by
      have := b8.hit; rwa [v1, show (5 * m + s) % 5 = s by omega] at this⟩
    obtain rfl := (stage_rules W).unique h ha
    obtain ⟨j', y, hroot⟩ := hh.root
    have := life_heard hx hroot (by rcases hpc with h | h <;> omega) (by rw [v1, hc.2]) (hit_root hh) q5 b8.before z3 q1
    rwa [v1] at this

/-- **And an update of an accumulator's word.** -/
theorem acc_life {w : SW} {m p o : Nat} {a : W.E} (h : (accP W).arr w m p a) (hr : W.H.Remote a (sm w.c o)) : W.H.InLifetime w.c a := by
  have TN := told_all_right W
  obtain ⟨f, c, s⟩ := w
  have away : ∀ {t : Thread k} {i o' : Nat} {u : Upd} {i0 : W.E}, Hit W t i c o' u a i0 → t.1.val ≠ c := fun {t i o' u i0} hh h1 => hr.2.2.2 (by rw [hit_origin hh, h1]; exact (home_sm W c o).1.symm)
  cases f with
  | true =>
    obtain ⟨hs, t, i, i0, hp, hi, hn, hk, hh⟩ := acc_full.1 h
    rcases hk with ⟨hpc, hc, rfl⟩ | ⟨-, hc, -⟩
    swap
    · exact (away hh hc).elim
    have hwt := last_wp hpc hi hp
    have hc148 : c < 148 := by have := W.set.cta t; unfold ld at hc; omega
    have hcon : Con t := ⟨by omega, by omega⟩
    have hA := slot_freed (W := W) (x := 0) hi (by rw [hwt.1, hwt.2, hpc]; exact signals_freed.2.2.1)
    have hL : Live W c (2 * m + s) := live_at hcon hi.le hp (by omega) hc
    obtain ⟨v, v1, v2, -⟩ := W.thread c 8 0 hc148 (by decide) (by decide)
    obtain ⟨z, mz, z1, z2, z3, z4⟩ := ended_at hx hd v
    obtain ⟨jq, q, x, q1, q2, q3, q5, -⟩ := epi_there TN (t := v) z3 (end_rounds (by omega) z1 z2 z4 hL (by rw [v1]))
    obtain ⟨⟨u, iu, a', i0', b1, b2, b3, b4, -, b5, b6, b7, b8, -⟩, -⟩ := tfull_heard q5 q2 q3 le_rfl rfl
    have ha : (accP W).arr ⟨true, c, s⟩ m 0 a' := acc_full.2 ⟨hs, u, iu, i0', b2, b1, b4, .inl ⟨b3, by rw [b6, v1], rfl⟩, by
      have := b8.hit; rwa [v1, show (2 * m + s) % 2 = s by omega] at this⟩
    obtain rfl := (acc_rules W).unique h ha
    obtain ⟨j', y, hroot⟩ := hh.root
    have := life_heard hx hroot (by omega) (by rw [v1, hc]) (hit_root hh) q5 b8.before z3 q1
    rwa [v1] at this
  | false =>
    obtain ⟨hs, t, i, i0, hp, hi, hn, ⟨hb, hc, -⟩, hh⟩ := acc_empty.1 h
    have hr' := List.getElem?_eq_getElem hi
    obtain ⟨hw, n, u, -, hrc⟩ := back_rec hb hi hp hr' (hit_valid hh hr')
    exact life_own hx hd (show c < 148 by have := W.set.cta t; unfold ld at hc; omega) (by change ld c = _; rw [← hc]; unfold ld; omega) hh (List.mem_append_right _ hb) ⟨by omega, by omega⟩ hr' hrc
end World
end Lachesis.MegaMoe
