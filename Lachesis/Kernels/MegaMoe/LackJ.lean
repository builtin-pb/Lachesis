import Kernels.MegaMoe.JobsR
import Kernels.MegaMoe.LackJ3

/-! # Letters, posted and not -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

theorem bar_stays : onceOk 1270 [2692] [(1264, 1271), (2693, 2700)] = true := by decide +kernel
theorem slice_dom : domOk 1379 [(1380, 1534)] = true ∧ domOk 1473 [(1474, 1494)] = true ∧ (∃ c, line 1473 = (some (c, true), .bra 1494) ∧ look (bankAt 1473) c = some (.binary (.setp .ne 32 false) (.var 11132) (.lit 2))) ∧ ((List.range 16).all fun w => (List.range 2).all fun r => !(roleAt 1483).testBit (2 * w + r) || Nat.beq w 4) = true :=
  ⟨by decide +kernel, by decide +kernel, ⟨1127, by decide +kernel⟩, by decide +kernel⟩

namespace World
/-- Who has posted a round's task has posted all before. -/
theorem posted_down {c n r y : Nat} (h : Posted W c n 0 y) (hr : r ≤ n) : ∃ y', Posted W c r 0 y' := by
  rcases Nat.lt_or_eq_of_le hr with hr | rfl
  swap
  · exact ⟨y, h⟩
  obtain ⟨u, iu, h⟩ := h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := id h
  have T := W.way u
  have hpc : W.pc u iu = 2689 ∨ W.pc u iu = 2711 := h7.imp And.left And.left
  have ht := T.pot ends_tab h1.le (T.pc_lt h1) (a := 0) (by rcases hpc with h | h <;> rw [show (W.st u iu).pc = _ from h] <;> rfl)
  simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at ht
  obtain ⟨J, j1, j2, -, j4⟩ := end_visit (n := r) h1.le h2 (by omega)
  obtain ⟨F, f1, f2, f3⟩ := visit (st := W.st u) (K := 1270) (m := r + 1) (j := iu) (by omega)
  have hJF : J < F := by
    by_contra hn
    rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hn) with h | h
    · have := T.cnt_mono (K := 1270) (show F + 1 ≤ J from h)
      simp only [cnt] at this; rw [ite_eq_left f2] at this; omega
    · rw [← h, show W.pc u F = 1270 from f2] at j2; cases j2
  have hld : ld u.1 = u.1.val := by unfold ld at h4 ⊢; omega
  obtain ⟨iu', -, -, -, y', hT⟩ := goes_post W.told_lanes h5 (by unfold rk; unfold ld at h4; omega) (by unfold ld at h3 h4; omega) hJF (show F ≤ (W.runs u).length by omega) (h2.mono f1.le) j2 j4 (by rw [show W.pc u F = 1270 from f2]; decide)
  rw [← hld, h3] at hT
  exact ⟨y', u, iu', hT⟩
/-- There are 88 blocks of rows at most. -/
theorem job_low {c n kd b s : Nat} (h : Job W c n kd b s) (hk : kd ≠ 0) : b < 88 := by
  obtain ⟨_, _, s1, _, _, _, _, _, x, _, _, _, _, _, h1, _, rfl, _⟩ := job_tix W.told_lanes h hk
  have := sum_blk W.told_lanes.small
  rcases kd_cases s1 with ⟨-, h2⟩ | ⟨-, h2⟩ <;> rw [h2] at h1 ⊢ <;> omega

variable (S : W.Stopped)
include S

/-- A thread that is past a wait for a letter has the letter. -/
theorem real_heard {t : Thread k} {i n : Nat} (h : W.Real t i) (hc : Con t) (hn : n < rnd W t i) : ∃ y, Posted W (ld t.1) n 0 y := by
  obtain ⟨-, j, a, h, -⟩ := h
  obtain ⟨u, iu, h1, h2, h3, h4, h5, h6, h7, h8⟩ := heard_round hc (h := 0) h.lt.le h.past hn (by decide)
  have hpc : W.pc u iu = 2689 ∨ W.pc u iu = 2711 := by
    simp only [fillS, Bool.or_eq_true, Nat.beq_eq] at h7
    rcases h7 with ((h7 | h7) | h7) | h7
    · exact .inl h7
    · rw [h7] at h8; cases h8
    · exact .inr h7
    · rw [h7] at h8; cases h8
  obtain ⟨y, hT⟩ := fill_told h2 h1 h3 h4 h5 h6 hpc
  obtain ⟨J, j1, j2, j3, j4⟩ := told_end hT
  exact comes S ⟨h5, by unfold rk; unfold ld at h4; omega⟩ (j1.trans h2) j3 j2 j4 (by rw [h4]; unfold ld; omega)
/-- A scheduler that waits for a slot has posted all before. -/
theorem sched_posted {t : Thread k} {i n : Nat} (h : W.Real t i) (hs : Sched t) (hp : W.pc t i = 1270 ∨ W.pc t i = 2725) (hn : n < cnt (W.st t) 1270 i) : ∃ y, Posted W (ld t.1) n 0 y := by
  obtain ⟨-, j, a, h, -⟩ := h
  have T := W.way t
  have ht := T.pot ends_tab h.lt.le (T.pc_lt h.lt) (a := 0) (by rcases hp with h | h <;> rw [show (W.st t i).pc = _ from h] <;> rfl)
  simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at ht
  obtain ⟨J, j1, j2, j3, j4⟩ := end_visit (n := n) h.lt.le h.past (by omega)
  have h0 := hs.2
  exact comes S hs (j1.trans h.lt) j3 j2 j4 (by unfold rk at h0; unfold ld; omega)
/-- At its gate it has not posted the round's task. -/
theorem gate_unposted {t : Thread k} {i n y : Nat} (h : W.Real t i) (hg : W.AtGate t i n) : ¬Posted W (ld t.1) n 0 y := by
  rintro ⟨u, iu, hT⟩
  obtain ⟨-, j, a, h, -⟩ := h
  obtain ⟨hs, hpc, hn⟩ := hg
  have h0 := hs.2
  obtain ⟨J, j1, j2, j3, j4⟩ := told_end hT
  have h4 := hT.2.2.2.1
  exact gate_shut S ⟨Fin.ext (by unfold rk at h0; unfold ld at h4; omega), hs.1.trans hT.2.2.2.2.1.symm⟩ hs h hpc (j1.trans hT.1).le j3 j2 (hn.trans j4.symm)
omit S in
/-- A scheduler's lane that has begun a later round has been at its warp's barrier in each before. -/
theorem round_bar {t : Thread k} {i m : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (h : m + 1 < cnt (W.st t) 1270 i) : ∃ b < i, W.pc t b = 2692 ∧ cnt (W.st t) 1270 b = m + 1 := by
  obtain ⟨r, r1, r2, r3⟩ := visit h
  obtain ⟨h1, h2, h3, h4, -⟩ := heads_loop
  obtain ⟨a, a1, a2, a3, a4, a5, -⟩ := arrived W (show r ≤ _ by omega) (hp.mono r1.le) r2 (by decide) h1 (by decide) (by decide) (by decide)
  have hpr := came_from W a2 a4 (by decide) h3
  rw [h2] at hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
  rcases hpr with hpr | hpr
  · exfalso
    have := (W.way t).pot sched0 a2.le ((W.way t).pc_lt a2) (a := 0) (by rw [show (W.st t a).pc = 1263 from hpr]; rfl)
    simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this
    have h11 := cnt_step hpr (by decide)
    omega
  obtain ⟨b, b1, b2, b3, b4, b5, -⟩ := arrived W a2.le (a3.mono (Nat.le_succ a)) hpr (by decide) h4 (by decide) (by decide) (by decide)
  exact ⟨b + 1, by omega, b4, by rw [b5, cnt_step hpr (by decide), a5, r3]⟩
/-- And that round has no task of the second matrix before it but of lower blocks. -/
theorem first_low {c c' n n' m b b' s s' s1 : Nat} (_h2 : Job W c n 2 b s) (h1 : Job W c' n' 1 b s') (hm : m ≤ n') (h : Job W c' m 2 b' s1) (_hc : ld c = c) (_hc' : ld c' = c') : b' < b := by
  have TN := W.told_lanes
  obtain ⟨u, iu, hT, hg⟩ := posted_gate h
  obtain ⟨K, p, s2, v, b0, w, i, e, x, d1, X, d3, d4, d5, d6, d7, d8, -⟩ := job_tix TN h1 (by decide)
  have hs : s2 ≤ 1310 := by by_contra hn; unfold kd at d7; rw [ite_eq_right hn] at d7; cases d7
  have hlt : m < n' := by
    rcases Nat.lt_or_eq_of_le hm with h3 | rfl
    · exact h3
    · have := post_pair h.1 h1.1 rfl; cases this
  -- the scheduler's barrier after the earlier task
  obtain ⟨r, r1, r2, r3⟩ := round_bar X.lt.le X.past (m := m) (by omega)
  have hmw : Mate w u := ⟨Fin.ext (d3.trans hT.2.2.2.1.symm), d4.trans hT.2.2.2.2.1.symm⟩
  obtain ⟨⟨mm, l1⟩, -⟩ := line2692
  obtain ⟨i0, j1, j2, a, q, l, sm, sm', v1, v2, h3, h4, h5, h6, h7, h8, hTg⟩ := mate_there hmw (r1.trans X.lt) (X.past.mono r1) (by rw [r2, l1]; rfl)
  have hci := hTg.cnt 1270 join2678.2.2
  have hpcu : W.pc u iu = 2689 := by rcases hT.2.2.2.2.2.2 with ⟨h, -⟩ | ⟨-, h⟩ <;> [exact h; cases h]
  have hiu : iu < i0 := by
    by_contra hn
    rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hn) with h9 | h9
    · have := (W.way u).inside bar_stays h9 hT.1.le ((W.way u).pc_lt hT.1) (by rw [show (W.st u i0).pc = 2692 from h8.trans r2]; simp) (by rw [← hci, r3, hT.2.2.2.2.2.1])
      rw [show (W.st u iu).pc = 2689 from hpcu] at this; cases this
    · rw [← h9, h8, r2] at hpcu; cases hpcu
  have hctr : ctr w.1 p = 28 ∨ ctr w.1 p = 32 := by
    have h9 : ctr w.1 p = (if s2 ≤ 1310 then 28 else 36) + 4 * ((w.1.val / 2 + oth s2) % 2) := (draw_flat _ d1).2.2.2 _ (W.set.cta w)
    rw [ite_eq_left hs] at h9; omega
  obtain ⟨ip, ep, a', mm', cd, v', i', p', x', g1, g2, -, X', g4, g5, g6⟩ := hg _ hctr
  have hB : W.H.Before a' e := (g5.trans (holds_ g2 h5 (g1.trans hiu) (.inl ⟨rfl, _, _, _, _, _, rfl⟩))).trans (h7.trans (holds_ h6 X.ev r1 (.inl ⟨rfl, _, _, _, _, _, rfl⟩)))
  have := drawn_later TN X' X g4 hB
  have hwd : wd s2 = 8 := by unfold wd; rw [ite_eq_left hs]
  rw [d8, hwd]; omega
/-- A task that waits for a slice is of the second matrix. -/
theorem slice_job {t : Thread k} {i n : Nat} (h : W.Real t i) (hp : W.pc t i = 1483) (hn : rnd W t i = n + 1) : ∃ b s, Job W (ld t.1) n 2 b s := by
  have h' := h
  obtain ⟨-, j, a, h, -⟩ := h
  have T := W.way t
  obtain ⟨t1, t2, ⟨c, t3, t4⟩, t5⟩ := slice_dom
  have hw : wp t = 4 := by
    have h1 := role h.lt h.past (by rw [hp]; decide)
    have h2 := List.all_eq_true.1 (List.all_eq_true.1 t5 (wp t) (List.mem_range.2 (W.wp_lt t))) (rk t) (List.mem_range.2 (rk_lt t))
    rw [← hp, h1] at h2; simpa [Nat.beq_eq] using h2
  have hcon : Con t := ⟨hw.ge, by omega⟩
  have hK : (lp t).K = 1377 := by unfold lp lpOf; rw [hw]; rfl
  have hin : ∀ {l}, l = [(1380, 1534)] ∨ l = [(1474, 1494)] → within l (W.st t i).pc = true := fun {l} hl => by
    rw [show (W.st t i).pc = 1483 from hp]; rcases hl with rfl | rfl <;> rfl
  obtain ⟨r, r1, r2, r3⟩ := T.since_dom t1 h.lt.le (hin (.inl rfl)) (T.pc_lt h.lt)
  obtain ⟨q, q1, q2, q3⟩ := T.since_dom t2 h.lt.le (hin (.inr rfl)) (T.pc_lt h.lt)
  have hrl : r < (W.runs t).length := r1.trans h.lt
  -- the kind is 2 where the slice is asked for
  have k0 := (took_br (q1.trans h.lt) q2 t3 t4).2 (by
    intro h9
    have := q3 (q + 1) (Nat.lt_succ_self q) q1
    rw [show (W.st t (q + 1)).pc = 1494 from h9] at this; cases this)
  have hrq : r < q := by
    by_contra hn
    rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hn) with h9 | h9
    · have := q3 r h9 r1.le; rw [r2] at this; cases this
    · rw [h9, r2] at q2; cases q2
  have k1 : W.ρ t q (ans 1379 0) = W.ρ t (r + 1) (ans 1379 0) := T.hold_ans (by decide) (by decide) hrq (q1.trans h.lt).le fun m m1 m2 h9 => by
    have := r3 m m1 (m2.trans q1).le; rw [h9] at this; cases this
  obtain ⟨n', y, u, iu, e1, e2, e3⟩ := read_task (p := 1379) (x := 0) (m := 1) (a := 121248) (.head _) hrl (h.past r r1) (h.past.mono r1.le) r2 (j := 0) (by decide) (show _ = some 1055 by decide +kernel) (by decide)
  have g := T.gave hrl (k := 0) (r := 1055) (by rw [r2]; decide +kernel) (by decide)
  rw [r2, e2, Option.getD_some, ← k1] at g
  have hy : y = 2 := by
    have hy32 : y < 2 ^ 32 := by
      rcases e3.2.2.2.2.2.2 with ⟨-, tm, -, h9⟩ | ⟨-, h9⟩ <;> rw [h9]
      · exact Nat.mod_lt _ (by decide)
      · decide
    simp only [Term.eval, op_ne] at k0
    rw [show W.ρ t q 11132 = y from g, Nat.mod_eq_of_lt hy32] at k0
    by_contra h9
    rw [ite_eq_left (by simpa using h9)] at k0; cases k0
  have hr0 : n' = n := by
    have h9 : rnd W t i = rnd W t r := by
      unfold rnd; rw [hK]
      refine cnt_same r1.le fun m m1 m2 h10 => ?_
      rcases Nat.lt_or_eq_of_le m1 with h11 | h11
      · have := r3 m h11 m2.le; rw [h10] at this; cases this
      · rw [← h11, r2] at h10; cases h10
    omega
  subst hr0 hy
  -- the letter of the pair's first block
  obtain ⟨y, hy⟩ := real_heard S h' hcon (n := n') (by omega)
  obtain rfl := post_pair hy ⟨u, iu, by simpa using e3⟩ (by unfold ld; omega)
  obtain ⟨u', iu', h1⟩ := hy
  rcases id h1 with ⟨g1, g2, g3, g4, g5, g6, ⟨g7, -⟩ | ⟨-, g7⟩⟩
  swap
  · cases g7
  exact ⟨_, _, ⟨u', iu', h1⟩, ⟨u', iu', g1, g2, g3, g4, g5, g6, .inl ⟨g7, .var 138401, rfl, rfl⟩⟩, ⟨u', iu', g1, g2, g3, g4, g5, g6, .inl ⟨g7, .var 138400, rfl, rfl⟩⟩⟩
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.real_heard
#print axioms Lachesis.MegaMoe.World.first_low
#print axioms Lachesis.MegaMoe.World.slice_job
