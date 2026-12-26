import Kernels.MegaMoe.Places8
import Kernels.MegaMoe.Trap

/-! # Every row of the experts' is put into the pool and counted

A lane that is through with the pulls has gone on until the rows were at an end; and behind each row of its warp stands the row's add. -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat}

theorem pull_out : domOk 417 [(418, 576)] = true ∧ predT 575 = [419, 574] ∧ predT 574 = [557, 573] ∧ predT 846 = [829, 845] ∧ predT 849 = [681, 848] ∧ headOf 851 = 849 ∧ headOf 848 = 846 ∧ headOf 417 = 416 ∧ headOf 419 = 416 := by decide +kernel
theorem first395 : ∀ q < len, potOk (tab [(0, 395, 0)]) [(395, 1)] q = true := tab_ok (by decide +kernel)

/-- A row has one place. -/
theorem Seat.same {P p q f g : Nat} (hc : ∀ e e', e ≤ 15 → e < e' → cum N (e + 1) ≤ cum N e') (h : Seat N P p f) (h' : Seat N P q g) : p = q := by
  obtain ⟨e, h15, h1, h2, h3, -⟩ := h
  obtain ⟨e', h15', h1', h2', h3', -⟩ := h'
  obtain rfl : e = e' := by
    rcases Nat.lt_trichotomy e e' with h | h | h
    · have := hc e e' h15 h; omega
    · exact h
    · have := hc e' e h15' h; omega
  rw [h3, h3']
theorem cum_mono (N : Nat → Nat) {a b : Nat} (h : a ≤ b) : cum N a ≤ cum N b := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (by simp only [cum]; exact Nat.le_add_right _ _)

namespace World
/-- **Where the scan of the experts ends without one**, the row is behind all. -/
theorem scan_past (TN : Lanes W N) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 416) (h : ¬W.ρ t i 105632 < 16) : cum N 16 ≤ W.ρ t i 105121 := by
  have T := W.way t
  obtain ⟨-, -, p416, -, -, -, -, -, -, -, h415, h396, h402, -⟩ := pull_heads
  obtain ⟨-, -, e1, e2, -, -, e3⟩ := pull4
  obtain ⟨-, ⟨t1, t1'⟩, ⟨t2, t2'⟩, -⟩ := pull_tests
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := by
    cases i with
    | zero => rw [show W.pc t 0 = 0 from T.pc0] at hpc; cases hpc
    | succ m => exact ⟨m, rfl⟩
  have hm : m < (W.runs t).length := by omega
  have hpm := hp.mono (Nat.le_succ m)
  have hpr := came_from W hm hpc (by decide) (by decide +kernel)
  rw [p416] at hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
  have k0 : W.ρ t (m + 1) 105121 = W.ρ t m 105121 := stays W hm (by decide) (List.all_eq_true.1 own395 105121 (by simp)) (by rw [hpc]; decide)
  rw [k0]
  rcases hpr with h1 | h1 | h1
  · -- the row before is still in its expert
    exfalso
    obtain ⟨g1, g⟩ := at_head W hm.le h1 (by decide) h396 (by decide)
    obtain ⟨b1, b2, b3⟩ := (scan_ok TN (m - (396 - 395)) (by omega) (hpm.mono (by omega))).b (by rw [g1]; decide)
    have hc := (took_br hm h1 t1 t1').1 (by rw [hpc]; decide)
    rw [edge_far W hm h1 hpc rfl e1 (by decide)] at h
    simp only [Term.eval, op_lt] at hc h
    rw [g 105121 (.inl (by decide)), g 105128 (.inl (by decide))] at hc
    rw [g 105130 (.inl (by decide))] at h
    rcases b3 with ⟨-, b3, -⟩ | ⟨b3, b4, -⟩
    · rw [b3] at hc; simp at hc
    · omega
  · -- the sixteenth is passed
    obtain ⟨g1, g⟩ := at_head W hm.le h1 (by decide) h402 (by decide)
    have hl : m - (402 - 399) < (W.runs t).length := by omega
    have hp' : W.Past t (m - (402 - 399)) := hpm.mono (by omega)
    obtain ⟨c1, c2⟩ := (scan_ok TN _ hl.le hp').c g1
    have hS := (seats TN _ hl hp').c (by have : (W.st t (m - (402 - 399))).pc = 399 := g1; simp only [cnt, this, ite_true]; omega)
    rw [edge_far W hm h1 hpc rfl e2 (by decide)] at h
    simp only [Term.eval, op_add] at h
    rw [g 105376 (.inl (by decide))] at h
    rw [g 105121 (.inl (by decide))]
    rcases hS with ⟨s1, -⟩ | ⟨s1, s2, -⟩
    · rw [s1] at h; exact absurd (by decide) h
    · have : W.ρ t (m - (402 - 399)) 105376 = 15 := by omega
      rw [this] at s2; exact (s2.symm.trans_le c1 : cum N (15 + 1) ≤ _)
  · exfalso
    have hc := T.passed1 (i := m) (p := 415) (q := 402) (r := 297) (u := 416) hm.le h1 (by decide) (by rw [h415]; decide) (by decide) t2 t2' (by decide)
    rw [edge_far W hm h1 hpc rfl e3 (by decide)] at h
    simp only [Term.eval, op_add, op_gt] at hc h
    rw [ite_eq_left (by omega)] at hc; cases hc

/-- **Who leaves the pulls stands behind all rows.** -/
theorem all_scanned (TN : Lanes W N) {t : Thread k} {j : Nat} (hj : j < (W.runs t).length) (hp : W.Past t j) (hpc : W.pc t j = 575) : cum N 16 ≤ W.ρ t j 105121 := by
  have T := W.way t
  obtain ⟨d1, -, -, -, -, -, -, h417, -⟩ := pull_out
  obtain ⟨-, -, -, -, ⟨t3, t3'⟩, -⟩ := pull_tests
  obtain ⟨m, g1, g2, g3⟩ := T.since_dom d1 hj.le (show within _ (W.pc t j) = true by rw [hpc]; decide) (T.pc_lt hj)
  have g2 : W.pc t m = 417 := g2
  have g4 := g3 (m + 1) (by omega) (by omega)
  have hc := (took_br (by omega) g2 t3 t3').2 (fun h => by rw [show (W.st t (m + 1)).pc = 616 from h] at g4; revert g4; decide)
  obtain ⟨g5, g6⟩ := at_head W (show m ≤ _ by omega) g2 (by decide) h417 (by decide)
  have k1 : W.ρ t j 105121 = W.ρ t m 105121 := T.hold (H := 395) (fun q hq ho => by
    have := List.all_eq_true.1 (List.all_eq_true.1 own395 105121 (by simp)) q (List.mem_range.2 hq); rw [ho] at this; simpa using this) (by decide) g1.le hj.le fun q h1 h2 h3 => by
    have := g3 q h1 h2; rw [h3] at this; revert this; decide
  rw [k1, g6 105121 (.inl (by decide))]
  refine scan_past TN (by omega) (hp.mono (by omega)) g5 fun h => ?_
  rw [← g6 105632 (.inl (by decide))] at h
  simp only [Term.eval, op_lt] at hc
  rw [ite_eq_left (by omega)] at hc; cases hc

/-- **Behind each second turn of lanes 0 and 1 stands its add**, when the next turn begins. -/
theorem turn_add (TN : Lanes W N) {t : Thread k} {j T1 : Nat} (hl : ln t ≤ 1) (hj : j < (W.runs t).length) (hp : W.Past t j) (hpc : W.pc t j = 395) (hc : cnt (W.st t) 395 j = T1) (h0 : 0 < T1) (h2 : T1 % 2 = 0) : ∃ i < j, W.pc t i = 845 ∧ cnt (W.st t) 395 (i + 1) = T1 := by
  have T := W.way t
  obtain ⟨-, -, -, p846, p849, h851, h848, -⟩ := pull_out
  obtain ⟨-, -, ⟨t1, t1'⟩, -⟩ := add_tests
  have back : ∀ {i q}, i ≤ (W.runs t).length → W.pc t i = q → q ≠ 0 → ∃ m, i = m + 1 := fun {i q} _ h h0 => by
    cases i with
    | zero => exact absurd (T.pc0.symm.trans h).symm h0
    | succ m => exact ⟨m, rfl⟩
  have step : ∀ {m q}, W.pc t m = q → q ≠ 395 → cnt (W.st t) 395 (m + 1) = cnt (W.st t) 395 m := fun {m q} h h' => by
    simp only [cnt]; rw [ite_eq_right (show ¬(W.st t m).pc = 395 from fun e => h' (h.symm.trans e)), Nat.add_zero]
  obtain ⟨m, rfl⟩ := back hj.le hpc (by decide)
  have hm : m < (W.runs t).length := by omega
  have hpr := came_from W hm hpc (by decide) (by decide +kernel)
  rw [pull_heads.1] at hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
  rcases hpr with h | h
  · exfalso
    have := T.pot first395 hm.le (T.pc_lt hm) (a := 0) (by rw [show (W.st t m).pc = 394 from h]; decide)
    simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this
    have := step h (by decide); omega
  obtain ⟨s1, s2⟩ := T.stretch hm.le h (by decide)
  rw [h851] at s1 s2
  have a0 : W.pc t (m - 2) = 849 := s2 2 (by decide)
  have a1 : W.pc t (m - 1) = 850 := s2 1 (by decide)
  obtain ⟨m2, hm2⟩ := back (show m - 2 ≤ _ by omega) a0 (by decide)
  have b1 : cnt (W.st t) 395 (m2 + 1) = T1 := by
    have x1 := step a0 (by decide); have x2 := step a1 (by decide); have x3 := step h (by decide)
    rw [show m - 2 + 1 = m - 1 by omega] at x1; rw [show m - 1 + 1 = m by omega] at x2; rw [← hm2]; omega
  rw [hm2] at a0
  have hm2l : m2 < (W.runs t).length := by omega
  have hpr := came_from W hm2l a0 (by decide) (by decide +kernel)
  rw [p849] at hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
  rcases hpr with h' | h'
  · exfalso
    have hr := ((turns TN m2 hm2l (hp.mono (by omega))).p (by omega)).2.1
    have := (took_br hm2l h' turn_tests.1.1 turn_tests.1.2).1 (by rw [a0]; decide)
    simp only [Term.eval, op_ne] at this
    rw [hr, b1, show (T1 + 1) % 2 = 1 by omega] at this
    exact this (by decide)
  obtain ⟨r1, r2⟩ := T.stretch hm2l.le h' (by decide)
  rw [h848] at r1 r2
  have c0 : W.pc t (m2 - 2) = 846 := r2 2 (by decide)
  have c1 : W.pc t (m2 - 1) = 847 := r2 1 (by decide)
  obtain ⟨m4, hm4⟩ := back (show m2 - 2 ≤ _ by omega) c0 (by decide)
  have d1 : cnt (W.st t) 395 (m4 + 1) = T1 := by
    have x1 := step c0 (by decide); have x2 := step c1 (by decide); have x3 := step h' (by decide)
    rw [show m2 - 2 + 1 = m2 - 1 by omega] at x1; rw [show m2 - 1 + 1 = m2 by omega] at x2; rw [← hm4]; omega
  rw [hm4] at c0
  have hm4l : m4 < (W.runs t).length := by omega
  have hpr := came_from W hm4l c0 (by decide) (by decide +kernel)
  rw [p846] at hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
  rcases hpr with h3 | h3
  · exfalso
    have := (took_br hm4l h3 t1 t1').1 (by rw [c0]; decide)
    simp only [Term.eval, op_mov, op_gt, ln_num hm4l.le] at this
    exact this (ite_eq_right (by omega))
  · exact ⟨m4, by omega, h3, d1⟩

/-- And where the pulls end in such a turn, lane 0 has just made its last add. -/
theorem turn_end {t : Thread k} {j : Nat} (h0 : ln t = 0) (hj : j < (W.runs t).length) (hpc : W.pc t j = 575) (hr : W.ρ t j 105120 = 1) : ∃ i < j, W.pc t i = 573 ∧ cnt (W.st t) 395 (i + 1) = cnt (W.st t) 395 j := by
  have T := W.way t
  obtain ⟨-, p575, p574, -⟩ := pull_out
  obtain ⟨⟨t1, t1'⟩, ⟨t2, t2'⟩, -⟩ := add_tests
  have back : ∀ {i q}, W.pc t i = q → q ≠ 0 → ∃ m, i = m + 1 := fun {i q} h h0 => by
    cases i with
    | zero => exact absurd (T.pc0.symm.trans h).symm h0
    | succ m => exact ⟨m, rfl⟩
  have step : ∀ {m q}, W.pc t m = q → q ≠ 395 → cnt (W.st t) 395 (m + 1) = cnt (W.st t) 395 m := fun {m q} h h' => by
    simp only [cnt]; rw [ite_eq_right (show ¬(W.st t m).pc = 395 from fun e => h' (h.symm.trans e)), Nat.add_zero]
  obtain ⟨m, rfl⟩ := back hpc (by decide)
  have hm : m < (W.runs t).length := by omega
  have hpr := came_from W hm hpc (by decide) (by decide +kernel)
  rw [p575] at hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
  rcases hpr with h | h
  · exfalso
    rw [stays W hm (v := 105120) (H := 395) (by decide) (List.all_eq_true.1 turn_heads.1 _ (by simp)) (by rw [hpc]; decide)] at hr
    have := (took_br hm h t1 t1').1 (by rw [hpc]; decide)
    simp only [Term.eval, hr] at this
    exact this (by decide)
  obtain ⟨m2, rfl⟩ := back h (by decide)
  have hm2 : m2 < (W.runs t).length := by omega
  have hpr := came_from W hm2 h (by decide) (by decide +kernel)
  rw [p574] at hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
  rcases hpr with h' | h'
  · exfalso
    have := (took_br hm2 h' t2 t2').1 (by rw [h]; decide)
    simp only [Term.eval, op_mov, op_ne, ln_num hm2.le, h0] at this
    exact this (by decide)
  · exact ⟨m2, by omega, h', (step h (by decide)).symm⟩

/-- An add's record. -/
theorem add_rec (TN : Lanes W N) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 573 ∨ W.pc t i = 845) (hv : Valid (env k d t) (W.st t i) (W.runs t)[i] (W.st t (i + 1))) :
    ∃ x : Access Loc Empty .thread, (W.runs t)[i].own = [[.acc x]] := by
  have hr := List.getElem?_eq_getElem hi
  obtain ⟨R, f, A⟩ := add_at TN hi hp hpc
  have hlow := A.seat.low TN.each (sum_blk TN.small)
  obtain ⟨-, h64, h16⟩ := buf_room W
  have hb := buf hi.le hp (by omega) (by rcases hpc with h | h <;> rw [h] <;> decide)
  have Nx := W.nx hr
  rcases hpc with h | h
  · have hpl : W.ρ t i 105125 = place W t i := by rw [place, ite_eq_left h]
    have v1 := rd_ok Nx.win Nx.lt32 Nx.on.2 (a := .disp 432 64 0) (by rw [show (W.st t i).pc = 573 from h]; exact line573.2.2)
    have v2 := rd_ok Nx.win Nx.lt32 Nx.on.2 (a := .reg 435) (by rw [show (W.st t i).pc = 573 from h]; exact line573.2.1)
    rw [wordP_eval hpl hlow hb h64] at v1
    obtain ⟨u, h1, -⟩ := one_red W hr hv ((congrArg line h).trans line573.1) v1 v2 (by omega) (by omega) (by omega)
    exact ⟨_, h1⟩
  · have hpl : W.ρ t i 110241 = place W t i := by rw [place, ite_eq_right (by omega)]
    have v1 := rd_ok Nx.win Nx.lt32 Nx.on.2 (a := .disp 639 64 0) (by rw [show (W.st t i).pc = 845 from h]; exact line845.2.2)
    have v2 := rd_ok Nx.win Nx.lt32 Nx.on.2 (a := .reg 642) (by rw [show (W.st t i).pc = 845 from h]; exact line845.2.1)
    rw [wordP_eval hpl hlow hb h64] at v1
    obtain ⟨u, h1, -⟩ := one_red W hr hv ((congrArg line h).trans line845.1) v1 v2 (by omega) (by omega) (by omega)
    exact ⟨_, h1⟩

/-- **Every row of the experts' has been counted**, if all lanes are through with the pulls. -/
theorem all_added (TN : Totals W N) (F : ∀ t : Thread k, wp t < 4 → ∃ F ≤ (W.runs t).length, W.Past t F ∧ 1 ≤ cnt (W.st t) 575 F) {R p f : Nat} (hs : Seat N R p f) :
    ∃ a, Adds W (p / 240) a ∧ spot W a = p % 240 := by
  have hR : R < cum N 16 := by obtain ⟨e, h15, -, h, -⟩ := hs; exact h.trans_le (cum_mono N (by omega))
  have h16 := cum_le N TN.small 16 le_rfl
  -- its lane, and the turn of its add
  obtain ⟨u, u1, u2, u3⟩ := W.thread (R % 592 / 4) (R % 592 % 4) (R / 592 % 2) (by omega) (by omega) (by omega)
  obtain ⟨F, hF, hpF, h575⟩ := F u (by omega)
  have T := W.way u
  obtain ⟨j, j1, j2, -⟩ := T.nth h575
  have j2 : W.pc u j = 575 := j2
  have hj : j < (W.runs u).length := by omega
  have hpj := hpF.mono j1.le
  have hon : 0 < cnt (W.st u) 395 j := T.dom seat_doms.2.1 hj.le (show within _ (W.pc u j) = true by rw [j2]; decide) (T.pc_lt hj)
  have hc : cnt (W.st u) 395 (j + 1) = cnt (W.st u) 395 j := by rw [cnt_on, ite_eq_right (show ¬(W.st u j).pc = 395 from fun h => by have := h.symm.trans j2; cases this), Nat.add_zero]
  obtain ⟨p1, p2, -⟩ := (turns TN.toLanes j hj hpj).p (by omega)
  have hall := all_scanned TN.toLanes hj hpj j2
  rw [hc] at p1 p2
  have hT : ∃ T1, T1 % 2 = 0 ∧ T1 = R / 592 + 2 - ln u ∧ 0 < T1 ∧ T1 ≤ cnt (W.st u) 395 j := ⟨_, by omega, rfl, by omega, by omega⟩
  obtain ⟨T1, t1, t2, t3, t4⟩ := hT
  -- the add
  obtain ⟨i, i1, i2, i3⟩ : ∃ i < j, (W.pc u i = 573 ∨ W.pc u i = 845) ∧ cnt (W.st u) 395 (i + 1) = T1 := by
    rcases Nat.lt_or_eq_of_le t4 with h | h
    · obtain ⟨m, m1, m2, m3⟩ := T.nth h
      obtain ⟨i, i1, i2, i3⟩ := turn_add TN.toLanes (by omega) (by omega) (hpj.mono m1.le) m2 m3 t3 t1
      exact ⟨i, by omega, .inr i2, i3⟩
    · obtain ⟨i, i1, i2, i3⟩ := turn_end (t := u) (j := j) (by omega) hj j2 (by omega)
      exact ⟨i, i1, .inl i2, by omega⟩
  have hi : i < (W.runs u).length := by omega
  have hpi : W.Past u (i + 1) := hpj.mono i1
  have hpi' := hpi.mono (Nat.le_succ i)
  obtain ⟨R', g, A⟩ := add_at TN.toLanes hi hpi' i2
  have hRR : R' = R := by have := A.turn; rw [i3] at this; omega
  have hsA := A.seat
  rw [hRR] at hsA
  have hpp : place W u i = p := hsA.same (fun e e' _ h => cum_mono N h) hs
  -- its event
  have hr := List.getElem?_eq_getElem hi
  have hv : Valid (env k d u) (W.st u i) (W.runs u)[i] (W.st u (i + 1)) := by
    rcases (W.nx hr).next with hv | hf
    · exact hv
    · have := fine_all TN hr (hpi i (Nat.lt_succ_self i)); rw [hf.fail] at this; cases this
  obtain ⟨u0, k1⟩ := add_rec TN.toLanes hi hpi' i2 hv
  obtain ⟨e, he⟩ := hpi i (Nat.lt_succ_self i) ((own_of hr).2 (by rw [k1]; rfl) : ownAt W.runs u i 0 0 = some _)
  exact ⟨e, ⟨u, i, 0, _, he, i2, by rw [hpp]⟩, by unfold spot; rw [he]; simp only [hpp]⟩
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.all_added
