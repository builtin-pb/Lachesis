import Kernels.MegaMoeEightGpus.Jobs15

/-!
# Every task is told, and over behind the farewell

A scheduler leaves when its home's counters are past all tasks, and each counter is some pair's home; so all tickets below are drawn, heard and told. The first products of the experts have no such last ticket: but the second ticket of the last tile was told behind both polls of their counters, so those are past all tiles too. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Arith Look Finset

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

theorem end_once : ∀ q < tlen, potOk (tab [(0, 286, 0), (1088, 1090, 0), (1102, 1106, 0), (1107, 1211, 0), (2626, 3230, 0)]) [(3229, 1)] q = true := tab_ok (by decide +kernel)

namespace World
/-- That every lane of warps 4 to 15 comes to its barrier. -/
abbrev AllIn (W : World k C) : Prop := ∀ v : Thread k, 4 ≤ wp v → ∃ I, I < (W.runs v).length ∧ W.Past v I ∧ W.pc v I ∈ barLs 9

/-- A scheduler's lane where it has left its loops, behind all its draws. -/
theorem AllIn.last (A : W.AllIn) {t : Thread k} (h7 : wp t = 7) (h0 : rk t = 0) : ∃ J, J < (W.runs t).length ∧ W.Past t J ∧ W.pc t J = 3244 ∧ ∀ i < (W.runs t).length, W.Past t i → (∃ d ∈ pulls, W.pc t i = d.p) → i + 1 < J := by
  obtain ⟨I, hI, hp, hb⟩ := A t (by omega)
  obtain ⟨J, J1, J2, J3⟩ := sched_end h7 h0 hI hp hb
  refine ⟨J, by omega, hp.mono J1.le, J2, fun i hi hpi ⟨d, hd, hpc⟩ => ?_⟩
  have hl := (pulls_low d hd).2
  have hF := (draw_early hi hpi (by omega))
  unfold Fore at hF
  rw [ite_eq_right (by omega), ite_eq_left (by omega)] at hF
  have h1 : i ≤ I := by
    by_contra h1
    have := cntL_mono (L := barLs 9) (st := W.st t) (show I + 1 ≤ i by omega)
    simp only [cntL] at this; rw [ite_eq_left (show (W.st t I).pc ∈ barLs 9 from hb)] at this; omega
  have h2 : i < J := by
    by_contra h2
    have := J3 i (by omega) h1; omega
  have h3 := pull_next hd hi hpc
  rcases Nat.lt_or_eq_of_le (show i + 1 ≤ J from h2) with h | h
  · exact h
  · rw [h, J2] at h3; omega

/-- **The home's counters are past all tasks**, but for the experts' first products. -/
theorem far_out (U : W.X.Each Uses) (S : Sums W) (O : Opened W) (A : W.AllIn) : ∀ q < 2, 12 * sharedBlks k < (W.drawsOf 0 false q).card ∧ 14 * expertBlks k C < (W.drawsOf 1 true q).card ∧ 14 * sharedBlks k < (W.drawsOf 2 true q).card := fun q hq => by
  obtain ⟨t, hc, hw, hl⟩ := W.thread (2 * q) 7 0 (by omega) (by decide) (by decide)
  have h0 : rk t = 0 := by unfold rk; omega
  have hh : home t = q := by unfold home; omega
  obtain ⟨J, hJ, hp, hpc, -⟩ := A.last hw h0
  obtain ⟨⟨a, a1, a2⟩, ⟨b, b1, b2⟩, c, c1, c2⟩ := past_last S hJ.le hp (by omega)
  rw [hh] at a2 b2 c2
  exact ⟨lt_of_le_of_lt a1 (heard_below U S O hJ.le hp a2), lt_of_le_of_lt b1 (heard_below U S O hJ.le hp b2), lt_of_le_of_lt c1 (heard_below U S O hJ.le hp c2)⟩

variable {m : Nat} {two : Bool} {q : Nat}
/-- Each number below a counter's count is one draw's. -/
theorem has_draw (U : W.X.Each Uses) (O : Opened W) (hm : m < 3) (hq : q < 2) (hx : ∃ d ∈ pulls, d.m = m ∧ d.two = two) {c : Nat} (hc : c < (W.drawsOf m two q).card) : ∃ e ∈ W.drawsOf m two q, W.rank_ m two q e = c := by
  classical
  have h1 : (W.drawsOf m two q).image (W.rank_ m two q) = range (W.drawsOf m two q).card := by
    refine eq_of_subset_of_card_le (fun x hx' => ?_) ?_
    · obtain ⟨e, he, rfl⟩ := mem_image.1 hx'; exact mem_range.2 (rank_lt he)
    · rw [card_range, card_image_of_injOn fun e he f hf h => rank_inj U O hm hq hx he hf h]
  have h2 := mem_range.2 hc
  rw [← h1] at h2
  obtain ⟨e, he, h⟩ := mem_image.1 h2
  exact ⟨e, he, h⟩
/-- What one record draws has one rank. -/
theorem one_rank (U : W.X.Each Uses) (S : Sums W) (O : Opened W) (hm : m < 3) (hq : q < 2) (hx : ∃ d ∈ pulls, d.m = m ∧ d.two = two) {e e1 : W.E} (he : e ∈ W.drawsOf m two q) (he1 : e1 ∈ W.drawsOf m two q) {t : Thread k} {i j j1 : Nat} {y y1 : Ev Loc}
    (h : W.H.ev e = .own t (t, i) j y) (h1 : W.H.ev e1 = .own t (t, i) j1 y1) : W.rank_ m two q e = W.rank_ m two q e1 := by
  obtain ⟨d, hd, t', i', v, a1, -, -, a2, a3, a4, a5⟩ := mem_draws.1 he
  obtain ⟨-, -, t2, i2, v1, b1, -⟩ := mem_draws.1 he1
  obtain ⟨rfl, rfl⟩ : t' = t ∧ i' = i := by rw [a1] at h; injection h with a b; simp at a b; exact ⟨a, b.2⟩
  obtain ⟨rfl, rfl⟩ : t2 = t' ∧ i2 = i' := by rw [b1] at h1; injection h1 with a b; simp at a b; exact ⟨a, b.2⟩
  obtain ⟨u, r, k1, -⟩ := pull_rec hd a4 a5 a3
  obtain ⟨-, k2⟩ := rec_one a1 (List.getElem?_eq_getElem a4) (by rw [k1])
  obtain ⟨-, k3⟩ := rec_one b1 (List.getElem?_eq_getElem a4) (by rw [k1])
  have k4 := k2.trans k3.symm
  have r1 := draw_reads U O hm hq hx he
  have r2 := draw_reads U O hm hq hx he1
  have few := few_draws U S O hm hx q hq
  have l1 := rank_lt he
  have l2 := rank_lt he1
  obtain rfl : v = _ := by simpa [Exec.rv, Exec.acc?, a1, Op.rv?, Op.mapR] using r1
  obtain rfl : v1 = _ := by simpa [Exec.rv, Exec.acc?, b1, Op.rv?, Op.mapR] using r2
  generalize W.rank_ m two q e = a at *
  generalize W.rank_ m two q e1 = b at *
  have k6 : a % 2 ^ 32 = b % 2 ^ 32 := by simpa [addOne] using k4
  omega
/-- **Every ticket drawn is heard** by the lane that drew it. -/
theorem has_lane (U : W.X.Each Uses) (S : Sums W) (O : Opened W) (A : W.AllIn) (hm : m < 3) (hq : q < 2) (hx : ∃ d ∈ pulls, d.m = m ∧ d.two = two) {c : Nat} (hc : c < (W.drawsOf m two q).card) :
    ∃ (t : Thread k) (J : Nat), wp t = 7 ∧ rk t = 0 ∧ J < (W.runs t).length ∧ W.Past t J ∧ W.pc t J = 3244 ∧ (two, q, c) ∈ W.tickets t m J := by
  obtain ⟨e, he, rfl⟩ := has_draw U O hm hq hx hc
  obtain ⟨d, hd, t, i, v, h1, rfl, rfl, h2, hpc, hi, hp⟩ := mem_draws.1 he
  have hl := (pulls_low d hd).2
  obtain ⟨h7, h0⟩ := draw_who hi hp (by omega)
  obtain ⟨J, hJ, hpJ, hJ4, hJa⟩ := A.last h7 h0
  have hiJ := hJa i hi hp ⟨d, hd, hpc⟩
  have hn := pull_next hd hi hpc
  refine ⟨t, J, h7, h0, hJ, hpJ, hJ4, ?_⟩
  -- it hears its own draw
  obtain ⟨w, j, e1, g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := heard_draw U O hd (t := t) (i := i + 1) (by omega) (hpJ.mono hiJ) hn
  obtain rfl : w = t := first_one W g1 g2 (pull_first hd hi hp hpc)
  have hjJ := hJa j (by omega) (g4.mono (Nat.le_succ j)) ⟨d, hd, g6⟩
  have hs := (shuffles_ok _ (hears_in (pulls_hear d hd 0))).2.2.1
  have hu := le_upTo hJ.le hpJ
  have hij := meet_once (t := w) (show j + 1 < _ by omega) (show i + 1 < _ by omega) (by rw [g7]; exact hs) (by rw [hn]; exact hs) g5
  obtain rfl : j = i := by omega
  rw [h2] at g8 g9
  -- the two events are one
  have he1 : e1 ∈ W.drawsOf d.m d.two q := by rw [← h2]; exact draw_ev hd g8 g6
  have k6 := one_rank U S O hm hq hx he he1 h1 g8
  have few := few_draws U S O hm hx q hq
  have h3 : (d.two, q, W.rank_ d.m d.two q e) ∈ W.heardT w d.m (j + 1) := by
    rw [heard_at hd hn, List.mem_singleton, g9, h2, Nat.mod_mod, ← k6, Nat.mod_eq_of_lt (hc.trans few)]
  have h4 : W.tickets w d.m (j + 1 + 1) <+: W.tickets w d.m J := tickets_pre (show j + 1 + 1 ≤ J from hiJ)
  exact h4.subset (List.mem_append_right _ h3)

theorem kind_two {kd kd' : Nat} (h : kd = 1 ∨ kd = 2 ∨ kd = 3 ∨ kd = 4) (h' : kd' = 1 ∨ kd' = 2 ∨ kd' = 3 ∨ kd' = 4) (h1 : loopOf kd = loopOf kd') (h2 : twoOf kd = twoOf kd') : kd = kd' := by
  rcases h with rfl | rfl | rfl | rfl <;> rcases h' with rfl | rfl | rfl | rfl <;> first | rfl | (exfalso; revert h1 h2; decide)
/-- **A ticket drawn below the last is told as its task**, to both blocks of a pair. -/
theorem was_told (U : W.X.Each Uses) (S : Sums W) (O : Opened W) (A : W.AllIn) {kd c : Nat} (hk : kd = 1 ∨ kd = 2 ∨ kd = 3 ∨ kd = 4) (hq : q < 2) (hc : c < (W.drawsOf (loopOf kd) (twoOf kd) q).card) (hl : c < Arith.lim (blksOf k C (loopOf kd)) (twoOf kd)) :
    ∃ b n, ld b = b ∧ ∀ c', ld c' = b → W.Tasked c' n kd (c / wide_ (twoOf kd)) (sliceOf (twoOf kd) q c) := by
  obtain ⟨hm, hx⟩ := task_loop hk
  obtain ⟨t, J, h7, h0, hJ, hp, hpc, hin⟩ := has_lane U S O A hm hq hx hc
  have hg : (twoOf kd, q, c) ∈ goods (blksOf k C (loopOf kd)) (W.tickets t (loopOf kd) J) := List.mem_filter.2 ⟨hin, decide_eq_true hl⟩
  obtain ⟨p, hp1, hp2⟩ := List.mem_iff_getElem.1 hg
  have hlen : (goods (blksOf k C (loopOf kd)) (W.tickets t (loopOf kd) J)).length = cnt (W.st t) (turnEnd (loopOf kd)) J := by
    have a0 := (after0 hJ.le hp (by omega)).2
    have a1 := (after1 S hJ.le hp (by omega)).2
    have a2 := (after2 hJ.le hp (by omega)).2
    interval_cases loopOf kd
    · exact a0
    · exact a1
    · exact a2
  obtain ⟨n, -, h⟩ := good_told S h7 h0 hJ.le hp hm (p := p) (by rw [← hlen]; exact hp1)
  refine ⟨t.1.val, n, by unfold ld; unfold rk at h0; omega, fun c' hc' => ?_⟩
  obtain ⟨kd', b, s, x, a, e1, e2, e3, e4, rfl, rfl⟩ := h c' hc'
  rw [List.getElem?_eq_getElem hp1, hp2] at e4
  simp only [Option.some.injEq, Prod.mk.injEq] at e4
  obtain ⟨f1, rfl, rfl⟩ := e4
  obtain rfl := kind_two hk (job_is S e2 e3).kinds e1.symm f1
  exact e2

/-- **The experts' first counters are past all tiles too**, if there is any. -/
theorem firsts_out (U : W.X.Each Uses) (S : Sums W) (O : Opened W) (A : W.AllIn) (hB : 0 < expertBlks k C) : ∀ q < 2, 12 * expertBlks k C ≤ (W.drawsOf 1 false q).card := by
  have h1 : 14 * (expertBlks k C - 1) < (W.drawsOf 1 true 0).card := by have := (far_out U S O A 0 (by decide)).2.1; omega
  obtain ⟨b, n, hld, h⟩ := was_told U S O A (kd := 2) (q := 0) (.inr (.inl rfl)) (by decide) h1 (by change _ < Arith.lim (expertBlks k C) true; rw [lim_wide]; change _ < 14 * _; omega)
  have h := h b hld
  rw [show 14 * (expertBlks k C - 1) / wide_ (twoOf 2) = expertBlks k C - 1 from Nat.mul_div_cancel_left _ (by decide)] at h
  -- where it was told
  obtain ⟨u, iu, h2⟩ : ∃ u iu, W.Told8 b n 0 2 u iu := h.1
  obtain ⟨u', iu', h3⟩ : ∃ u iu, W.Told8 b n 4 (expertBlks k C - 1) u iu := h.2.1
  obtain ⟨rfl, rfl⟩ := told_one h2 h3
  obtain ⟨a1, a2, -, -, -, -, T, tm, hT, ht0, hv0⟩ := h2
  obtain ⟨-, -, -, -, -, -, T', tm', hT', ht4, hv4⟩ := h3
  obtain ⟨g0, rfl⟩ : W.pc u iu = 3107 ∧ tm = .var 140707 := by
    simp only [taskT8, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hT
    rcases hT with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> cases ht0 <;> first | exact ⟨h, rfl⟩ | cases hv0
  obtain rfl : tm' = .var 140710 := by
    rw [g0] at hT'
    simp only [taskT8, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hT'
    rcases hT' with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> first | (cases ht4; rfl) | cases h
  have F := fitE S u
  obtain ⟨j, j1, j2, j3, -, j5⟩ := at07 F.one F.two a1.le a2 g0
  have hj : j < (W.runs u).length := by omega
  have hpj := a2.mono j1
  have hpr := came_from W hj j2 (by decide) (by decide) heads93.2.1
  rw [heads93.1] at hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
  simp only [Term.eval] at hv0 hv4
  rw [j3 _ (by decide)] at hv0 hv4
  have hp92 : W.pc u j = 3092 := by
    rcases hpr with h | h | h
    · rw [edge_far W hj h j2 rfl edges93.1.1 rfl] at hv0; cases hv0
    · exact absurd h j5
    · exact h
  have hr := spin_regs hj (hpj.mono (Nat.le_succ j)) hp92
  rw [edge_own W hj hp92 j2 edges93.2.2.2.2 (by decide) dsts92.2.2, hr (2302, W.ρ u j 139938) (by simp), Option.getD_some] at hv4
  obtain ⟨φ, x, a, l, -, -, -, -, -, -, -, b6, b7, -⟩ := holding F (fun y hy => began F y (by omega)) hj.le (hpj.mono (Nat.le_succ j)) (by rw [hp92]; decide)
  have hE := expert_few (C := C) W.set
  have hb : W.ρ u j 139938 < 559 := by omega
  rw [Nat.mod_eq_of_lt (by omega)] at hv4
  intro q hq
  have := two_polls U S O hp92 hj hpj hb q hq
  omega

/-- **All tickets of tasks are drawn**, once all schedulers have left. -/
theorem all_drawn (U : W.X.Each Uses) (S : Sums W) (O : Opened W) (A : W.AllIn) {kd b s : Nat} (h : Is k C kd b s) :
    s / wide_ (twoOf kd) < 2 ∧ wide_ (twoOf kd) * b + s % wide_ (twoOf kd) < (W.drawsOf (loopOf kd) (twoOf kd) (s / wide_ (twoOf kd))).card ∧ wide_ (twoOf kd) * b + s % wide_ (twoOf kd) < Arith.lim (blksOf k C (loopOf kd)) (twoOf kd) := by
  rcases h with ⟨rfl, hb, hs⟩ | ⟨rfl, hb, hs⟩ | ⟨rfl, hb, hs⟩ | ⟨rfl, hb, hs⟩
  · have hb : b < expertBlks k C := hb
    change s / 12 < 2 ∧ 12 * b + s % 12 < (W.drawsOf 1 false (s / 12)).card ∧ 12 * b + s % 12 < 12 * expertBlks k C
    have := firsts_out U S O A (by omega) (s / 12) (by omega); omega
  · have hb : b < expertBlks k C := hb
    change s / 14 < 2 ∧ 14 * b + s % 14 < (W.drawsOf 1 true (s / 14)).card ∧ 14 * b + s % 14 < 14 * expertBlks k C
    have := (far_out U S O A (s / 14) (by omega)).2.1; omega
  · have hb : b < sharedBlks k := hb
    change s / 12 < 2 ∧ 12 * b + s % 12 < (W.drawsOf 0 false (s / 12)).card ∧ 12 * b + s % 12 < 12 * sharedBlks k
    have := (far_out U S O A (s / 12) (by omega)).1; omega
  · have hb : b < sharedBlks k := hb
    change s / 14 < 2 ∧ 14 * b + s % 14 < (W.drawsOf 2 true (s / 14)).card ∧ 14 * b + s % 14 < 14 * sharedBlks k
    have := (far_out U S O A (s / 14) (by omega)).2.2; omega

/-- **The end's letter is told from one line.** -/
theorem end_at (S : Sums W) {c m : Nat} {u : Thread k} {iu : Nat} (h : W.Told8 c m 0 0 u iu) : W.pc u iu = 3229 := by
  obtain ⟨b1, b2, b3, b4, b5, b6, T', tm', b7, b8, b9⟩ := h
  simp only [taskT8, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at b7
  rcases b7 with ⟨h, rfl⟩ | ⟨h, -⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩
  · cases b8; cases b9
  · exact (dead b1.le b2 (by rw [h]; decide)).elim
  · rcases stands_at S b1 b2 (T := [.var 140707, .var 140712, .var 140713, .var 140709, .var 140710, .var 140714, .var 140706, .var 140705]) (by rw [h]; decide) with ⟨hE, -⟩ | ⟨kd', b', s', hK⟩
    · exact hE.at_
    · have h2 := hK.words.kind
      have h3 := hK.is_.kinds
      have h4 : W.wordsAt u iu [.var 140707, .var 140712, .var 140713, .var 140709, .var 140710, .var 140714, .var 140706, .var 140705] 0 = 0 := by
        unfold wordsAt; cases b8; exact b9.symm
      omega
  · cases b8; cases b9
  · exact h
/-- Up to that line a lane has not been there. -/
theorem no_end_yet {u : Thread k} {i : Nat} (hi : i ≤ (W.runs u).length) (h : 1107 ≤ W.pc u i ∧ W.pc u i < 1211 ∨ 2626 ≤ W.pc u i ∧ W.pc u i < 3230) : cnt (W.st u) 3229 i = 0 := by
  have h2 := (W.way u).pot end_once hi (a := 0) (by change W.pc u i < _; unfold tlen; omega) (by
    change tab _ (W.pc u i) = _
    rcases h with h | h
    · simp [tab, ble_dec, blt_dec, show ¬W.pc u i < 286 by omega, show ¬W.pc u i < 1090 by omega, show ¬W.pc u i < 1106 by omega, h.1, h.2]
    · simp [tab, ble_dec, blt_dec, show ¬W.pc u i < 286 by omega, show ¬W.pc u i < 1090 by omega, show ¬W.pc u i < 1106 by omega, show ¬W.pc u i < 1211 by omega, h.1, h.2])
  simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h2
  omega
/-- **No turn of a block's scheduler comes after the end's letter.** -/
theorem end_turns (S : Sums W) {c m : Nat} {u : Thread k} {iu i : Nat} (h : W.Told8 c m 0 0 u iu) (hi : i ≤ (W.runs u).length) : W.tn u i ≤ m := by
  have hE := end_at S h
  obtain ⟨b1, -, -, -, -, b6, -⟩ := h
  rw [← b6]
  rcases Nat.lt_or_ge iu i with h1 | h1
  swap
  · exact turns_mono h1
  refine (turns_same (st := W.st u) (fl := schedTurns) h1.le fun y y1 y2 => ?_).le
  by_contra hc
  obtain ⟨p, h2, h3⟩ := List.any_eq_true.1 (Bool.eq_true_of_not_eq_false hc)
  have h3 : W.pc u y = p := Nat.eq_of_beq_eq_true h3
  have h4 := (by decide : ∀ p ∈ schedTurns, 1107 ≤ p ∧ p < 1211 ∨ 2626 ≤ p ∧ p < 3229) p h2
  have h5 := no_end_yet (W := W) (u := u) (i := y) (by omega) (by omega)
  have h6 : iu < y := lt_of_le_of_ne y1 (by rintro rfl; omega)
  have h7 := (W.way u).cnt_mono (K := 3229) (show iu + 1 ≤ y from h6)
  simp only [cnt] at h7
  rw [ite_eq_left (show (W.st u iu).pc = 3229 from hE)] at h7
  omega
/-- **A block's tasks all come before its end's letter.** -/
theorem before_end (S : Sums W) {c n m kd b s : Nat} {u : Thread k} {iu : Nat} (h : W.Tasked c n kd b s) (hk : kd ≠ 0) (h' : W.Told8 c m 0 0 u iu) : n < m := by
  obtain ⟨⟨u', iu', h1⟩, -, -⟩ := h
  have ne : ¬n = m := by
    rintro rfl
    obtain ⟨rfl, rfl⟩ := told_one h1 h'
    exact hk (told_same h1 h')
  have e0 : u'.1.val = u.1.val := h1.2.2.2.1.trans h'.2.2.2.1.symm
  obtain rfl : u' = u := by
    have a3 := h1.2.2.1; have b3 := h'.2.2.1; have a5 := h1.2.2.2.2.1; have b5 := h'.2.2.2.2.1
    refine Prod.ext (Fin.ext e0) (Fin.ext ?_)
    rw [e0] at a3
    unfold wp at a5 b5; unfold ln at a3 b3; omega
  have h2 := end_turns S h' h1.1.le
  rw [h1.2.2.2.2.2.1] at h2
  omega

/-- **When a thread is behind the farewell every task is over**: told to a pair, whose consumers have all waited for a later one before the farewell. -/
theorem over_all (U : W.X.Each Uses) (S : Sums W) (O : Opened W) {e2 : W.E} {t : Thread k} {i2 j2 : Nat} {y2 : Ev Loc} (h2 : W.H.ev e2 = .own t (t, i2) j2 y2) (ht : W.Aft t i2) {kd b s : Nat} (hk : Is k C kd b s) :
    ∃ c n, ld c = c ∧ (∀ c', ld c' = c → W.Tasked c' n kd b s) ∧ ∀ v : Thread k, Con v → ld v.1 = ld c → ∃ (e1 : W.E) (i j : Nat) (y : Ev Loc), W.H.ev e1 = .own v (v, i) j y ∧ W.Fore v i ∧ n + 2 ≤ W.rnd v i := by
  have A : W.AllIn := all_gone U O.begins h2 ht
  obtain ⟨h1, h3, h4⟩ := all_drawn U S O A hk
  obtain ⟨c, n, hc, hT⟩ := was_told U S O A hk.kinds h1 h3 h4
  have hw : 0 < wide_ (twoOf kd) := by rcases wide_is (twoOf kd) with h | h <;> omega
  rw [Nat.mul_add_div hw, Nat.div_eq_of_lt (Nat.mod_lt _ hw), Nat.add_zero, show sliceOf (twoOf kd) (s / wide_ (twoOf kd)) (wide_ (twoOf kd) * b + s % wide_ (twoOf kd)) = s by
    unfold sliceOf; rw [Nat.mul_add_mod, Nat.mod_mod]; exact Nat.div_add_mod s _] at hT
  refine ⟨c, n, hc, hT, fun v hv hld => ?_⟩
  obtain ⟨I, hI, hp, hb⟩ := A v hv.1
  obtain ⟨r, m, u, iu, e, j, y, he, hF, hr, hE⟩ := read_end hv hI hp hb
  have := before_end S (hT v.1 (hld.trans hc)) (by have := hk.kinds; omega) hE
  exact ⟨e, r, j, y, he, hF, by omega⟩
end World
end Lachesis.MegaMoeEightGpus
