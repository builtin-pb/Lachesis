import Kernels.MegaMoeEightGpus.StageM2

/-! # The updates of the rings of the matrix work fall into their blocks' lives -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Exec.Ring2

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

namespace World

/-- **A tokens' loader that exits has waited six steps beyond the last round's.** -/
theorem end_steps {v : Thread k} (hw : wp v = 4) {m : Nat} (hm : m < (W.runs v).length) (hp : W.Past v m) (h8 : W.pc v m = 6486) : ∃ n, W.Posted v.1 n 0 0 ∧ Told7 W v.1 n ∧ begins W v.1 n + 6 ≤ stp W v m := by
  obtain ⟨hw1, hw2, hw3⟩ := la_ways (rk v) (rk_lt v)
  obtain ⟨j, n, h1, h2, h3, h4, -⟩ := heard_end (v := v) ⟨by omega, by omega⟩ hm hp (by rw [h8, hw]; exact hw2)
  rw [hw, hw3] at h2
  obtain ⟨e1, e2, e3, -⟩ := end_lines
  have hj : j < (W.runs v).length := by omega
  have hpj := hp.mono h1.le
  obtain ⟨n', a1, a2⟩ := step_pre hj hpj (by rw [h2]; exact e1)
  obtain rfl : n = n' := by omega
  refine ⟨n, h4, told7 ⟨by omega, by omega⟩ hj.le hpj (by rw [h2]; decide) ?_ h3, ?_⟩
  · rw [h2, hw]; exact e3
  obtain ⟨m, rfl, h10⟩ := end_line hm hp h8
  rw [hw] at h10
  have h12 := List.all_eq_true.1 hw1 _ h10
  simp only [Bool.and_eq_true, blt_dec, decide_eq_true_eq, Bool.not_eq_true'] at h12
  have l1 := (W.way v).pot lateW_pot (i := m) (by omega) h12.1.1 h12.2
  have l2 := (W.way v).pot lateW_pot (i := j) hj.le (by rw [show (W.st v j).pc = 1226 from h2]; decide) (by rw [show (W.st v j).pc = 1226 from h2]; exact e2)
  rw [← lap_weigh (by decide)] at l1 l2
  have hjm : j ≤ m := by omega
  -- the other line, and the six
  have split : ∀ i, stp W v i = cntL lateW (W.st v) i + cntL [1395] (W.st v) i := fun i => by
    unfold stp; rw [hw]
    induction i with
    | zero => rfl
    | succ i ih =>
      have ih : cntL (stLs 4 (rk v)) (W.st v) i = _ := ih
      simp only [cntL, ih]
      by_cases h : (W.st v i).pc = 1395
      · rw [h, ite_eq_left (show 1395 ∈ stLs 4 (rk v) by change 1395 ∈ [1233, 1243, 1253, 1263, 1273, 1283, 1395]; decide), ite_eq_right (by decide), ite_eq_left (by decide)]; omega
      · by_cases h' : (W.st v i).pc ∈ lateW
        · rw [ite_eq_left (show _ ∈ stLs 4 (rk v) by change _ ∈ lateW ++ [1395]; exact List.mem_append_left _ h'), ite_eq_left h', ite_eq_right (by simpa using h)]; omega
        · rw [ite_eq_right (show _ ∉ stLs 4 (rk v) by change _ ∉ lateW ++ [1395]; simpa [h] using h'), ite_eq_right h', ite_eq_right (by simpa using h)]; omega
  have s1 := split j
  have s2 := split (m + 1)
  have c1 := cntL_mono (L := [1395]) (st := W.st v) (show j ≤ m + 1 by omega)
  have c2 := cntL_mono (L := lateW) (st := W.st v) (show m ≤ m + 1 by omega)
  omega

/-- A task that the matrix unit is at has its round before the end that either block hears. -/
theorem unit_before (TN : Sums W) {t : Thread k} (hw : wp t = 6 ∧ rk t = 0) {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 2255 ∨ W.pc t i = 2352 ∨ W.pc t i = 2364) {N : Nat} (hn : rnd W t i = N + 1) : Told7 W t.1 N ∧ ∀ {c n : Nat}, ld c = ld t.1 → W.Posted c n 0 0 → N < n := by
  obtain ⟨-, -, -, d1, d2, d3, e1, e2, e3⟩ := end_lines
  have hD : within (byeOf 6 0).D (W.pc t i) = true := by rcases hpc with h | h | h <;> rw [h] <;> assumption
  have hE : tab (loadsOf 6 0).T (W.pc t i) = some 0 := by rcases hpc with h | h | h <;> rw [h] <;> assumption
  obtain ⟨n', y, b1, b2, b3⟩ := heard_task (v := t) ⟨by omega, by omega⟩ hi hp (by rw [hw.1, hw.2]; exact hD)
  obtain rfl : n' = N := by omega
  have hT := told7 (n := n') ⟨by omega, by omega⟩ hi.le hp (by rcases hpc with h | h | h <;> rw [h] <;> decide) (by rw [hw.1, hw.2]; exact hE) b1
  exact ⟨hT, fun hc h0 => task_before TN hc.symm hT b3 b2 h0⟩

variable (TN : Sums W) (B : Begins W) (hx : k.prog.Executes W.X.all W.H) (ok : ¬W.H.Failed) (hd : k.prog.Complete W.X.all)
include TN B hx ok hd

/-- **An update of a stage's word falls into its block's life.** -/
theorem stage_life {w : SW} {m p o : Nat} {a : W.E} (h : (stageP W).arr w m p a) (hr : W.H.Remote a (sm k w.c o)) : W.H.InLifetime (k.κ.val, w.c) a := by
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
    have hf : W.pc t i ∈ relayF := (by decide : ∀ y ∈ fullL, y.2 = 2 → y.1 ∈ relayF) _ hxl rfl
    rcases full_rec TN (g := 6 * m + s) hxl hi hp rfl hg hr' (hit_valid hh hr') with ⟨sem, u, -, hrc⟩ | ⟨h3, -⟩
    · obtain ⟨j, y, hroot⟩ := hh.root
      obtain ⟨rfl, hev⟩ := own_lone hr' hroot ((hit_root hh).imp Eq.symm id) hrc
      exact life_fore B hx ok hd hev (relay_text _ hf).1 (by change ld c = _; rw [hc.2]; unfold ld; omega) (relay_fore hw hi hf) (by simp [Exec.tcgen05, hev, updOf])
    · omega
  | false =>
    obtain ⟨hs, t, i, j, i0, hp, hi, hxl, hg, ⟨hc, rfl⟩, hh⟩ := arr_empty.1 h
    have hj : p = 0 := by
      by_contra hj; rw [ite_eq_right hj] at hc; exact away hh hc.2
    subst hj
    simp only [ite_true] at hc
    obtain ⟨h24, -, hw, hrk, hkind⟩ := empty_role hxl hi hp rfl
    have hpc : W.pc t i = 2255 ∨ W.pc t i = 2352 := by
      rcases hkind with ⟨-, h⟩ | ⟨h, -⟩
      · exact h
      · cases h
    have hc148 : c < 148 := by have := W.set.cta t; have := hc.2; unfold ld at this; omega
    -- the step's round had a task
    obtain ⟨-, -, N, g, q1, q2, q3⟩ := act_round (List.mem_append_left _ (List.mem_append_right _ hxl)) hi hp rfl
    obtain rfl : g = 6 * m + s := by omega
    obtain ⟨hT, hN⟩ := unit_before TN ⟨hw, hrk⟩ hi hp (hpc.imp_right .inl) q1
    -- the tokens' loader's wait six steps on
    obtain ⟨v, v1, v2, -⟩ := W.thread c 4 0 hc148 (by decide) (by decide)
    obtain ⟨z, mz, qz, z3, z4⟩ := exits hx ok hd v
    obtain ⟨n, n1, n2, n3⟩ := end_steps v2 (ev_lt z3) (past_of z3) z4
    have hld : ld t.1 = ld v.1 := by rw [v1]; exact hc.2
    have hNn := hN hld.symm n1
    have hg6 : 6 * m + s + 6 < stp W v mz := by
      have e1 := begins_pair TN hld hT n2 (m := N + 1) le_rfl (by omega)
      have e2 := (round_in (len_pos W t.1) (6 * m + s)).2
      change 6 * m + s < begins W t.1 (turnOf W t.1 (6 * m + s) + 1) at e2
      rw [q3, e1] at e2
      have e3 := steps_mono (N := lenAt W v.1) (show N + 1 ≤ n by omega)
      change begins W v.1 (N + 1) ≤ begins W v.1 n at e3
      omega
    obtain ⟨jq, q, o', sc, x, q1, q2, q3, -, q5, -⟩ := stage_there TN (t := v) (by omega) z3 hg6
    obtain ⟨⟨u, iu, a', i0', b1, b2, b3, b4, b5, b6, b7, b8, -⟩, -⟩ := empty_heard TN q5 (.inl v2) q2 q3 (g' := 6 * m + s) (by omega) (by omega)
    have ha : (stageP W).arr ⟨false, c, s⟩ m 0 a' := arr_empty.2 ⟨hs, u, iu, 0, i0', b2, b1, by rcases b3 with h | h <;> rw [h] <;> decide, b4, ⟨by simp only [ite_true]; exact ⟨b5, by rw [b6, v1]⟩, rfl⟩, by
      have := b8.hit; rwa [v1, show (6 * m + s) % 6 = s by omega] at this⟩
    obtain rfl := stage_unique TN h ha
    obtain ⟨j', y, hroot⟩ := hh.root
    have := life_heard hroot (by rcases hpc with h | h <;> omega) (by rw [v1, hc.2]) (hit_root hh) q5 b8.before z3 q1
    rwa [v1] at this

/-- **And an update of an accumulator's word.** -/
theorem acc_life {w : SW} {m p o : Nat} {a : W.E} (h : (accP W).arr w m p a) (hr : W.H.Remote a (sm k w.c o)) : W.H.InLifetime (k.κ.val, w.c) a := by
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
    obtain ⟨hT, hN⟩ := unit_before TN hwt hi hp (.inr (.inr hpc)) (N := 2 * m + s) hn
    obtain ⟨v, v1, v2, -⟩ := W.thread c 8 0 hc148 (by decide) (by decide)
    obtain ⟨z, mz, qz, z3, z4⟩ := epi_exit hx ok hd (u := v) (by omega)
    obtain ⟨n, n1, n2⟩ := epi_all (by omega) (ev_lt z3).le (past_of z3) z4
    have hNn := hN (c := v.1) (n := n) (by rw [v1]; exact hc.symm) n1
    obtain ⟨jq, q, x, q1, q2, q3, q5, -⟩ := epi_there TN (t := v) z3 (n := 2 * m + s) (by omega)
    obtain ⟨⟨u, iu, a', i0', b1, b2, b3, b4, -, b5, b6, b7, b8, -⟩, -⟩ := tfull_heard TN q5 q2 q3 le_rfl rfl
    have ha : (accP W).arr ⟨true, c, s⟩ m 0 a' := acc_full.2 ⟨hs, u, iu, i0', b2, b1, b4, .inl ⟨b3, by rw [b6, v1], rfl⟩, by
      have := b8.hit; rwa [v1, show (2 * m + s) % 2 = s by omega] at this⟩
    obtain rfl := (acc_ruled TN).unique h ha
    obtain ⟨j', y, hroot⟩ := hh.root
    have := life_heard hroot (by omega) (by rw [v1, hc]) (hit_root hh) q5 b8.before z3 q1
    rwa [v1] at this
  | false =>
    obtain ⟨hs, t, i, i0, hp, hi, hn, ⟨hb, hc, -⟩, hh⟩ := acc_empty.1 h
    have hr' := List.getElem?_eq_getElem hi
    obtain ⟨hw, n, u, -, hrc⟩ := back_rec hb hi hp hr' (hit_valid hh hr')
    obtain ⟨j, y, hroot⟩ := hh.root
    obtain ⟨rfl, hev⟩ := own_lone hr' hroot ((hit_root hh).imp Eq.symm id) hrc
    exact life_fore B hx ok hd hev (back_text _ hb).1 (by change ld c = _; rw [← hc]; unfold ld; omega) (back_fore hw hi hb) (by simp [Exec.tcgen05, hev])
end World
end Lachesis.MegaMoeEightGpus
