import Kernels.MegaMoeEightGpus.LackL

/-! # Whom the waits of the ring of tasks lack: a letter's the scheduler, a free slot's a warp that hears tasks -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Exec.Ring

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t u v w : Thread k} {i j n iv iw : Nat}

namespace World
/-- **The lines that fill a slot, done, have filled it.** -/
theorem fill_arr (S : W.Stopped) {c : Nat} (hi : i < (W.runs u).length) (hp : W.Past u (i + 1)) (hc : ld u.1 + ln u = c) (hn : W.tn u i = n) :
    (fillA (W.pc u i) = true → ∃ a, (taskP W).arr ⟨true, c, n % 2⟩ (n / 2) 0 a) ∧ (fillS (W.pc u i) = true → ∃ a, (taskP W).arr ⟨true, c, n % 2⟩ (n / 2) (1 + MegaMoeEightGpus.half (W.pc u i)) a) := by
  have hd : W.Done u i := hp i (Nat.lt_succ_self i)
  have hpi := hp.mono (Nat.le_succ i)
  have hr := List.getElem?_eq_getElem hi
  have hv := done_step S hi hd
  subst hn
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨v, h2⟩ := sc_arr hi h hpi hr hv
    rw [hc] at h2
    obtain ⟨a, ha⟩ := hit_own hr hd h2 ⟨_, rfl⟩
    exact ⟨a, arr_fill.2 ⟨Nat.mod_lt _ (by decide), u, i, a, hpi, hi, hc, low_lane hi hpi (.inl h), by omega, .inl ⟨rfl, h, rfl⟩, ha⟩⟩
  · obtain ⟨ls, ys, v, -, -, h2⟩ := sc_sig hi h hpi hr hv
    rw [hc] at h2
    obtain ⟨a, i0, g1, g2⟩ := signal_there (n := 0) (m := (ls.zip ys).length) (x := .issue .elem) (l := mb k c (229728 + 8 * (W.tn u i % 2))) (u := .mb 0 (-16)) (v := v) hr hd (by rw [h2]; rfl) (by
      rw [h2]
      simp only [List.getElem?_cons_zero, Option.bind_some]
      rw [List.getElem?_append_right (by rw [List.length_map]), List.length_map, Nat.sub_self]; rfl)
    exact ⟨a, arr_fill.2 ⟨Nat.mod_lt _ (by decide), u, i, i0, hpi, hi, hc, low_lane hi hpi (.inr h), by omega, .inr ⟨rfl, h, g1⟩, ⟨0, _, g1⟩, .inr ⟨v, by rw [ite_eq_right (by omega)]; exact g2⟩⟩⟩

theorem low_brs : (∀ x ∈ [(1186, 1204), (3095, 3110), (3190, 3208), (3216, 3232)], brOk x.1 x.2 (.binary (.setp .gt 32 false) (.unary .mov (.var 2)) (.lit 1)) = true ∧ x.2 ≠ x.1 + 1) := by decide +kernel
theorem shun_dead (h7 : wp u = 7) (h0 : rk u = 0) : W.Shuns u [(2627, 2628)] := fun x hx i hi hp h1 h2 => by
  rw [List.mem_singleton.1 hx] at h1 h2
  obtain ⟨r, l1, l2⟩ := brOk_is last_text.1
  have h3 := (took_br hi h1 l1 l2).2 (by rw [h2]; decide)
  simp only [Term.eval, op_add, op_lt, sched_rows hi.le hp (by rw [h1]; decide) (by rw [h1]; decide)] at h3
  have h4 := (Arith.shared_last W.set.host.rows).1
  rw [Nat.mod_mod] at h3
  exact ite01 h3 h4
/-- A lane that tells does not jump past the telling. -/
theorem shun_tell (h7 : wp u = 7) (h0 : rk u = 0) (hl : ln u < 2) : W.Shuns u [(2627, 2628), (1186, 1204), (3095, 3110), (3190, 3208), (3216, 3232)] := fun x hx => by
  rcases List.mem_cons.1 hx with rfl | hx
  · exact shun_dead h7 h0 _ (List.mem_singleton.2 rfl)
  · obtain ⟨h1, h2⟩ := low_brs x hx
    obtain ⟨r, l1, l2⟩ := brOk_is h1
    exact shun_br l1 l2 (fun i hi hp hpc => by
      simp only [Term.eval, op_mov, op_gt, ln_num hi.le]; exact ite_eq_right (by omega)) h2
theorem bit14 (h7 : wp u = 7) (h0 : rk u = 0) : (16384 : Nat).testBit (2 * wp u + rk u) = true := by rw [h7, h0]; decide

/-- How many turns a lane has told, by the meetings behind its tellings. -/
theorem tells_tn (h7 : wp v = 7) (h0 : rk v = 0) (hi : i < (W.runs v).length) (hp : W.Past v i) {x : Int} (h : tab schedT (W.pc v i) = some x) (hl : W.pc v i < 6503) : (cntL [1204, 3110, 3208, 3232] (W.st v) i : Int) - W.tn v i = x := by
  have h1 := vs_at schedT_ok (by decide) (by decide) (bit14 h7 h0) (shun_dead h7 h0) hi.le hp h hl
  rw [tn_is hi.le hp]
  rw [Epi.cntL_cons (K := 1210) (by decide), Epi.cntL_cons (K := 3117) (by decide), cntL_one] at h1
  push_cast; omega
/-- **A lane behind the loops has met behind one telling more than the turns that it has ended.** -/
theorem past_loops (S : W.Stuck) (h7 : wp v = 7) (h0 : rk v = 0) (hs : W.Stands v iv) (h : W.pc v iv = 3247 ∨ W.pc v iv = 6486) :
    ∃ J, J < iv ∧ W.pc v J = 3244 ∧ W.tn v J + 1 ≤ cntL [1204, 3110, 3208, 3232] (W.st v) iv ∧ W.won v iv = W.won v J ∧ ∀ m < 3, W.tickets v m iv = W.tickets v m J := by
  obtain ⟨J0, k1, k2⟩ : ∃ J0 ≤ iv, W.pc v J0 = 3247 := by
    rcases h with h | h
    · exact ⟨iv, le_rfl, h⟩
    · have h1 := (stand_ahead (K := 3247) (X := []) (m := 49152) a4567.2.2.2 (by rw [h7, h0]; decide) shuns_nil hs fun hr => by rw [h]; decide).resolve_right fun h1 => by rw [h] at h1; cases h1.1
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 h1)
      obtain ⟨m, m1, m2, -⟩ := (W.way v).last_visit hn
      exact ⟨m, m1.le, m2⟩
  obtain ⟨J, j1, j2, j3⟩ := sched_end h7 h0 (I := J0) (by have := hs.lt; omega) (hs.past.mono k1) (by rw [k2]; decide)
  have hJ : J < (W.runs v).length := by have := hs.lt; omega
  -- behind the barrier only the lines up to the exit
  have late : ∀ x, J ≤ x → x ≤ iv → 3244 ≤ W.pc v x := fun x a b => by
    by_cases hx : x ≤ J0
    · exact j3 x a hx
    · have key : ∀ d, J0 + 1 + d ≤ iv → W.pc v (J0 + 1 + d) = 3248 ∨ W.pc v (J0 + 1 + d) = 6486 := fun d => by
        obtain ⟨g1, g2, g3⟩ := end_goes
        have step : ∀ {y}, y + 1 ≤ iv → W.pc v (y + 1) ∈ Warp.succs (W.pc v y) (line (W.pc v y)).1 (line (W.pc v y)).2 := fun {y} hy => by
          have := hs.lt
          rcases (W.way v).goes (i := y) (by omega) with h | ⟨h, -⟩
          · exact ((W.way v).goes_len (i := y + 1) (by omega) h).elim
          · exact h
        induction d with
        | zero => intro hn; have := step hn; rw [k2, g1] at this; exact .inl (List.mem_singleton.1 this)
        | succ d ih =>
          intro hn
          have h5 := step (y := J0 + 1 + d) (by omega)
          rcases ih (by omega) with h6 | h6
          · rw [h6] at h5; exact .inr (g2 _ h5)
          · rw [h6, g3] at h5; cases h5
      have := key (x - (J0 + 1)) (by omega)
      rw [show J0 + 1 + (x - (J0 + 1)) = x by omega] at this; omega
  have h1 := tells_tn h7 h0 hJ (hs.past.mono (by omega)) (x := 1) (by rw [j2]; decide) (by omega)
  have h2 := cntL_mono (L := [1204, 3110, 3208, 3232]) (st := W.st v) (show J ≤ iv by omega)
  have q : ∀ m, m < 3 → W.tickets v m iv = W.tickets v m J := fun m hm => tickets_same (by omega) fun x a b => quiet_else fun hq => by
    have := late x a b.le
    have : ∀ p ∈ shuffles, p < 3244 := by decide
    have := this _ hq; omega
  exact ⟨J, by omega, j2, by omega, by unfold won; rw [q 0 (by decide), q 1 (by decide), q 2 (by decide)], q⟩

/-- **A warp waits for a letter**: the scheduler waits for a slot for that round or an earlier one, or stands at the round's gate. -/
theorem lack_letter (S : W.Stuck) (h : W.Rests t i) (hc : Con t) (hp : W.pc t i = (lp t).K) (hn : rnd W t i = n) :
    ∃ v iv, W.Rests v iv ∧ wp v = 7 ∧ rk v = 0 ∧ v.1.val = ld t.1 ∧ ((∃ m ≤ n, W.Awaits v iv m) ∨ (W.pc v iv = 3089 ∨ W.pc v iv = 3092) ∧ W.tn v iv = n) := by
  have TN := S.tot.toSums
  have hc148 := W.set.cta t
  obtain ⟨j, a, hh, hno⟩ := id h
  obtain ⟨-, -, rc, hr, hv, -⟩ := hh.wait hno
  obtain ⟨u0, u1, h2⟩ := cons_wait hh.lt hp hh.past hr hv
  rw [hn] at h2
  obtain ⟨rfl, e, y, he⟩ := hh.second hr h2
  rw [show (n / 2 % 2 == 1) = ((n / 2 + 1) % 2 == 0) by rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; omega] at hh
  have h279 : 279 ≤ W.pc t i ∧ W.pc t i < 6503 := by rw [hp]; exact of_cons (P := fun w r => 279 ≤ (lpOf w r).K ∧ (lpOf w r).K < 6503) (by decide +kernel) hc (W.wp_lt t)
  rcases halt_task S.toStopped (f := true) (n := n) (m := n / 2 + 1) (fun h => by cases h) h279 he hh with ⟨m, h3, h4⟩ | h3
  · obtain rfl : m = n / 2 := by omega
    by_contra hcon
    -- the lane that tells this block
    obtain ⟨u, u1', u2, u3⟩ := W.thread (ld t.1) 7 (t.1.val % 2) (by unfold ld; omega) (by decide) (by omega)
    have hu0 : rk u = 0 := by unfold rk; rw [u1']; unfold ld; omega
    have huc : ld u.1 + ln u = t.1.val := by rw [u3, u1']; unfold ld; omega
    have go : ∀ {Ls : List Nat} {l : List (Nat × Nat × Int)}, tabX 16384 [(2627, 2628), (1186, 1204), (3095, 3110), (3190, 3208), (3216, 3232)] l (vs Ls [1204, 3110, 3208, 3232]) = true ∧ overOk 16384 0 l = true → Ls.Nodup → (∀ p ∈ Ls, tab l p = some 0 ∧ tab schedT p = some 0 ∧ p < 6503) →
        ∃ iu < (W.runs u).length, W.Past u (iu + 1) ∧ W.pc u iu ∈ Ls ∧ W.tn u iu = n := fun {Ls l} ok nL hL => by
      rcases lacks S.toStopped ok nL (by decide) (by decide +kernel) (bit14 u2 hu0) (shun_tell u2 hu0 (by omega)) n with ⟨iu, g1, g2, g3, g4⟩ | ⟨v, iv, g1, g2, g3⟩
      · have hpi := g2.mono (Nat.le_succ iu)
        obtain ⟨q1, q2, q3⟩ := hL _ g3
        have g5 := vs_at ok.1 nL (by decide) (bit14 u2 hu0) (shun_tell u2 hu0 (by omega)) g1.le hpi q1 q3
        have g6 := tells_tn u2 hu0 g1 hpi q2 q3
        exact ⟨iu, g1, g2, g3, by omega⟩
      · exfalso
        have v7 : wp v = 7 := g1.2 ▸ u2
        have v0 : rk v = 0 := by unfold rk at hu0 ⊢; rw [← g1.1]; exact hu0
        have vc : v.1.val = ld t.1 := g1.1 ▸ u1'
        have hw := sched_where S v7 v0 g2
        -- a turn before was told as a task, by a mate
        have told : ∀ m < n, ∃ w iw kd, Mate w v ∧ W.Told8 t.1 m 0 kd w iw ∧ kd ≠ 0 ∧ (W.won w iw).length = m + 1 ∧ (W.won w iw).length ≤ (W.won v iv).length := fun m hm => by
          obtain ⟨kd, q1, w, iw, q2⟩ := heard_tasks S.toStopped TN hc hh.lt hh.past hp (n := m) (by omega)
          obtain ⟨-, l, b, s, q3, q4, -⟩ := told_won TN q2 q1
          have hmw : Mate w v := ⟨Fin.ext (q2.2.2.2.1.trans vc.symm), q2.2.2.2.2.1.trans v7.symm⟩
          exact ⟨w, iw, kd, hmw, q2, q1, by rw [q3, List.length_append, q4]; rfl, won_most S v7 v0 g2 hmw q2.1.le q2.2.1⟩
        rcases hw with ⟨h5, h6⟩ | ⟨h5, h6⟩ | h5
        · have h7 : W.pc v iv < 6503 := (stand_lt g2).2
          rcases h5 with h5 | h5
          · have g6 := tells_tn v7 v0 g2.lt g2.past (x := 0) ((by decide +kernel : ∀ p ∈ schedWaits, tab schedT p = some 0) _ h5) h7
            exact hcon ⟨v, iv, h6, v7, v0, vc, .inl ⟨W.tn v iv, by omega, .inl ⟨h5, rfl⟩⟩⟩
          · have g6 := tells_tn v7 v0 g2.lt g2.past (x := 1) (by rw [h5]; decide +kernel) h7
            exact hcon ⟨v, iv, h6, v7, v0, vc, .inl ⟨W.tn v iv + 1, by omega, .inr ⟨h5, rfl⟩⟩⟩
        · have g6 := tells_tn v7 v0 g2.lt g2.past (x := 0) (by rcases h5 with h | h <;> rw [h] <;> decide +kernel) (by omega)
          rcases Nat.lt_or_eq_of_le (show W.tn v iv ≤ n by omega) with h7 | h7
          · obtain ⟨w, iw, kd, q1, q2, q3, -⟩ := told _ h7
            exact gate_shut S h6 v7 v0 h5 q1 q2 q3 rfl
          · exact hcon ⟨v, iv, h6, v7, v0, vc, .inr ⟨h5, h7⟩⟩
        · obtain ⟨J, q1, q2, q3, q4, -⟩ := past_loops S v7 v0 g2 h5
          obtain ⟨w, iw, kd, -, -, -, q5, q6⟩ := told (W.tn v J) (by omega)
          have q7 := won_wait TN (i := J) (q1.trans g2.lt) (g2.past.mono q1.le) (.inr (by rw [q2]; decide))
          rw [q4] at q6; omega
    refine h4 fun p hp' => ?_
    have hp' : p < 3 := by simpa [taskP, Mode.slots] using hp'
    rcases (show p = 0 ∨ p = 1 ∨ p = 2 by omega) with rfl | rfl | rfl
    · obtain ⟨iu, g1, g2, g3, g4⟩ := go schedA_ok (by decide) (by decide +kernel)
      exact (fill_arr S.toStopped g1 g2 huc g4).1 ((by decide : ∀ p ∈ [1192, 3102, 3196, 3223], fillA p = true) _ g3)
    · obtain ⟨iu, g1, g2, g3, g4⟩ := go schedF_ok (by decide) (by decide +kernel)
      obtain ⟨h5, h6⟩ := (by decide : ∀ p ∈ [1199, 3107, 3203, 3229], fillS p = true ∧ MegaMoeEightGpus.half p = 0) _ g3
      have := (fill_arr S.toStopped g1 g2 huc g4).2 h5
      rwa [h6] at this
    · obtain ⟨iu, g1, g2, g3, g4⟩ := go schedH_ok (by decide) (by decide +kernel)
      obtain ⟨h5, h6⟩ := (by decide : ∀ p ∈ [1203, 3109, 3207, 3231], fillS p = true ∧ MegaMoeEightGpus.half p = 1) _ g3
      have := (fill_arr S.toStopped g1 g2 huc g4).2 h5
      rwa [h6] at this
  · -- the lap itself: its last wait for a free slot has heard this lane
    exfalso
    obtain ⟨a1, ha1⟩ := h3 0 (by simp [taskP, Mode.slots])
    obtain ⟨-, w, iw, i0, b1, b2, b3, b4, b5, b6, b7⟩ := arr_fill.1 ha1
    have b6 : fillA (W.pc w iw) = true ∨ fillS (W.pc w iw) = true := b6.imp (·.2.1) (·.2.1)
    obtain ⟨jr, yr, hroot⟩ := b7.root
    obtain ⟨hw7, hw0⟩ := at_sched b2 b1 (fills_sched b6)
    obtain ⟨jq, q, x, c1, c2, c3, c4⟩ := sc_there hroot (n := n + 2) (.inr ⟨by omega, behind_fill b6⟩)
    have hvl : ld w.1 = w.1.val := by unfold rk at hw0; unfold ld; omega
    have hvt : ld t.1 = w.1.val := by rw [← b3, hvl]; unfold rk at hw0; unfold ld; omega
    have hq : (taskP W).wait ⟨false, w.1, n % 2⟩ (n / 2 + 1) q := wait_free.2 ⟨Nat.mod_lt _ (by decide), w, jq, n + 2, x, by omega, rfl, by omega, .inl ⟨c2, c3⟩, by omega, by
      rw [c4, show (n + 2) % 2 = n % 2 by omega, show (n + 2) / 2 = n / 2 + 1 by omega]⟩
    obtain ⟨i', a', v', d1, d2, d3, d4, -⟩ := heard_free hq (Nat.lt_succ_self (n / 2)) hc hvt
    -- this lane has freed the round's slot, though it waits for the round's letter
    have d5 := Stands.upto (.inl h) d4
    have hne := (lp2 t).pA.2.1
    have d6 : i' < i := Nat.lt_of_le_of_ne d5 fun h => by rw [h, hp] at d2; exact absurd d2 (Nat.ne_of_lt hne)
    have e1 := (W.way t).pot (lp1 t).hK d1.le (by rw [show (W.st t i').pc = (lp t).A from d2]; exact (lp2 t).pA.2.2.1) (by rw [show (W.st t i').pc = (lp t).A from d2]; exact (lp2 t).pA.2.2.2.1)
    have e2 := (W.way t).pot (lp2 t).hA d1.le (by rw [show (W.st t i').pc = (lp t).A from d2]; exact (lp2 t).pA.2.2.1) (by rw [show (W.st t i').pc = (lp t).A from d2]; exact (lp2 t).pA.2.2.2.2)
    simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at e1 e2
    have e3 : rnd W t i' ≤ rnd W t i := (W.way t).cnt_mono d5
    unfold rnd at e3 hn
    omega

/-- That the counts of letters and of slots freed agree where a lane rests (`freed_tab`). -/
def _root_.Lachesis.MegaMoeEightGpus.freedOk (w r : Nat) : Bool := (((lpOf w r).K :: taskLs).all fun q => !(Nat.beq q (lpOf w r).K || within (byeOf w r).D q && !Nat.beq q 3458 && (roleAt q).testBit (2 * w + r)) || match tab (lpOf w r).lK q, tab (lpOf w r).lA q with | some x, some y => decide (y = x) | _, _ => false) &&
  (match tab (lpOf w r).lK (byeOf w r).b, tab (lpOf w r).lA (byeOf w r).b with | some x, some y => decide (y = x - 1) | _, _ => false) &&
  (!(within (byeOf w r).D 3458 && (roleAt 3458).testBit (2 * w + r)) || match tab (lpOf w r).lK 3458, tab (lpOf w r).lA 3458 with | some x, some y => decide (y = x - 1) | _, _ => false)
/-- How many slots a lane has freed: at the wait for a letter as many as it has had letters; at the branch behind it one less; at a task's wait as many, but for the wait for the products, before which it frees none. -/
theorem _root_.Lachesis.MegaMoeEightGpus.freed_tab (hc : Con v) (hw : wp v < 16) : (fun w r => (∀ q, q = (lpOf w r).K ∨ within (byeOf w r).D q = true ∧ q ∈ taskLs ∧ q ≠ 3458 ∧ (roleAt q).testBit (2 * w + r) = true → ∃ x, tab (lpOf w r).lK q = some x ∧ tab (lpOf w r).lA q = some x) ∧
    (∃ x, tab (lpOf w r).lK (byeOf w r).b = some x ∧ tab (lpOf w r).lA (byeOf w r).b = some (x - 1)) ∧ (within (byeOf w r).D 3458 = true ∧ (roleAt 3458).testBit (2 * w + r) = true → ∃ x, tab (lpOf w r).lK 3458 = some x ∧ tab (lpOf w r).lA 3458 = some (x - 1))) (wp v) (rk v) := by
  have key : ∀ {w r : Nat}, freedOk w r = true →
      (∀ q, q = (lpOf w r).K ∨ within (byeOf w r).D q = true ∧ q ∈ taskLs ∧ q ≠ 3458 ∧ (roleAt q).testBit (2 * w + r) = true → ∃ x, tab (lpOf w r).lK q = some x ∧ tab (lpOf w r).lA q = some x) ∧
    (∃ x, tab (lpOf w r).lK (byeOf w r).b = some x ∧ tab (lpOf w r).lA (byeOf w r).b = some (x - 1)) ∧ (within (byeOf w r).D 3458 = true ∧ (roleAt 3458).testBit (2 * w + r) = true → ∃ x, tab (lpOf w r).lK 3458 = some x ∧ tab (lpOf w r).lA 3458 = some (x - 1)) := fun {w r} h => by
    unfold freedOk at h
    have two : ∀ {a b : Option Int} {d : Int}, (match a, b with | some x, some y => decide (y = x - d) | _, _ => false) = true → ∃ x, a = some x ∧ b = some (x - d) := fun {a b d} h => by
      cases a with
      | none => cases h
      | some x => cases b with
        | none => cases h
        | some y => exact ⟨x, rfl, congrArg some (of_decide_eq_true h)⟩
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    refine ⟨fun q hq => ?_, two h2, fun ⟨h4, h5⟩ => two (d := 1) (by rw [h4, h5] at h3; simpa using h3)⟩
    have h4 := List.all_eq_true.1 h1 q (by rcases hq with rfl | hq; exacts [.head _, .tail _ hq.2.1])
    have h5 : (Nat.beq q (lpOf w r).K || within (byeOf w r).D q && !Nat.beq q 3458 && (roleAt q).testBit (2 * w + r)) = true := by
      rcases hq with rfl | ⟨a, -, b, c⟩
      · rw [Nat.beq_refl]; rfl
      · rw [a, c, show Nat.beq q 3458 = false by rw [beq_dec]; exact decide_eq_false b]; simp
    rw [h5] at h4
    obtain ⟨x, h6, h7⟩ := two (d := 0) (by simpa using h4)
    exact ⟨x, h6, by simpa using h7⟩
  exact of_cons (P := fun w r => (∀ q, q = (lpOf w r).K ∨ within (byeOf w r).D q = true ∧ q ∈ taskLs ∧ q ≠ 3458 ∧ (roleAt q).testBit (2 * w + r) = true → ∃ x, tab (lpOf w r).lK q = some x ∧ tab (lpOf w r).lA q = some x) ∧
    (∃ x, tab (lpOf w r).lK (byeOf w r).b = some x ∧ tab (lpOf w r).lA (byeOf w r).b = some (x - 1)) ∧ (within (byeOf w r).D 3458 = true ∧ (roleAt 3458).testBit (2 * w + r) = true → ∃ x, tab (lpOf w r).lK 3458 = some x ∧ tab (lpOf w r).lA 3458 = some (x - 1)))
    ⟨⟨key (by decide +kernel), key (by decide +kernel)⟩, ⟨key (by decide +kernel), key (by decide +kernel)⟩, ⟨key (by decide +kernel), key (by decide +kernel)⟩, fun w hw r hr h8 => key ((by decide +kernel : ∀ w < 16, ∀ r < 2, 8 ≤ w → freedOk w r = true) w hw r hr h8)⟩ hc hw
theorem slot_freed_by {d : Int} (hi : iv < (W.runs v).length) (hl : W.pc v iv < tlen) (h : ∃ x, tab (lp v).lK (W.pc v iv) = some x ∧ tab (lp v).lA (W.pc v iv) = some (x - d)) : (cnt (W.st v) (lp v).A iv : Int) = rnd W v iv - d := by
  obtain ⟨x, h1, h2⟩ := h
  have e1 := (W.way v).pot (lp1 v).hK hi.le hl h1
  have e2 := (W.way v).pot (lp2 v).hA hi.le hl h2
  simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at e1 e2
  unfold rnd; omega
theorem slot_freed (hc : Con v) (hi : iv < (W.runs v).length) (hp : W.Past v iv) (h : W.pc v iv = (lp v).K ∨ within (byeOf (wp v) (rk v)).D (W.pc v iv) = true ∧ W.pc v iv ∈ taskLs ∧ W.pc v iv ≠ 3458) : cnt (W.st v) (lp v).A iv = rnd W v iv := by
  have hl : 24 ≤ W.pc v iv ∧ W.pc v iv < 6503 := by
    rcases h with h | ⟨-, h, -⟩
    · rw [h]; exact of_cons (P := fun w r => 24 ≤ (lpOf w r).K ∧ (lpOf w r).K < 6503) (by decide +kernel) hc (W.wp_lt v)
    · exact (by decide : ∀ p ∈ taskLs, 24 ≤ p ∧ p < 6503) _ h
  obtain ⟨x, h1, h2⟩ := (freed_tab hc (W.wp_lt v)).1 _ (h.imp id fun ⟨a, b, c⟩ => ⟨a, b, c, role hi hp hl⟩)
  have := slot_freed_by (d := 0) hi hl.2 ⟨x, h1, by simpa using h2⟩
  omega
theorem freed_bye (hc : Con v) (hi : iv < (W.runs v).length) (_hp : W.Past v iv) (h : W.pc v iv = (byeOf (wp v) (rk v)).b) : (cnt (W.st v) (lp v).A iv : Int) = rnd W v iv - 1 :=
  slot_freed_by hi (by rw [h]; exact of_cons (P := fun w r => (byeOf w r).b < 6503) (by decide +kernel) hc (W.wp_lt v)) (by rw [h]; exact (freed_tab hc (W.wp_lt v)).2.1)
theorem freed_ep (hc : Con v) (hi : iv < (W.runs v).length) (hp : W.Past v iv) (h : W.pc v iv = 3458) : 8 ≤ wp v ∧ (cnt (W.st v) (lp v).A iv : Int) = rnd W v iv - 1 := by
  have hr := role hi hp (by omega)
  rw [h] at hr
  have h8 := role3458.1 _ (W.wp_lt v) _ (rk_lt v) hr
  exact ⟨h8, slot_freed_by hi (by unfold tlen; omega) (by rw [h]; exact (freed_tab hc (W.wp_lt v)).2.2 ⟨(by decide : ∀ w < 16, ∀ r < 2, 8 ≤ w → within (byeOf w r).D 3458 = true) _ (W.wp_lt v) _ (rk_lt v) h8, hr⟩)⟩

/-- **The scheduler waits for a free slot**: a warp of its pair has not freed it, two rounds ago. -/
theorem lack_free (S : W.Stuck) (h : W.Rests t i) (hA : W.Awaits t i n) :
    ∃ v iv, W.Real v iv ∧ W.InLoop v iv ∧ Con v ∧ ld v.1 = ld t.1 ∧ (rnd W v iv + 2 ≤ n ∨ 8 ≤ wp v ∧ W.pc v iv = 3458 ∧ rnd W v iv + 1 ≤ n) := by
  have TN := S.tot.toSums
  have hc148 := W.set.cta t
  obtain ⟨j, a, hh, hno⟩ := id h
  obtain ⟨h7, h0⟩ := at_sched hh.lt hh.past hA.sched
  have hld : ld t.1 = t.1.val := by unfold rk at h0; unfold ld; omega
  obtain ⟨-, -, rc, hr, hv, -⟩ := hh.wait hno
  obtain ⟨u0, u1, h2⟩ := sc_wait hh.lt hA hh.past hr hv
  obtain ⟨rfl, e, y, he⟩ := hh.second hr h2
  have h279 : 279 ≤ W.pc t i ∧ W.pc t i < 6503 := (by decide : ∀ p ∈ schedL, 279 ≤ p ∧ p < 6503) _ hA.sched
  have htn : n ≤ W.tn t i + 1 ∧ (W.won t i).length ≤ n := by
    rcases hA with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := won_wait TN hh.lt hh.past (.inl h1); omega
    · have := won_wait TN hh.lt hh.past (.inr (by rw [h1]; decide)); omega
  rcases halt_task S.toStopped (f := false) (n := n) (m := n / 2) (fun _ => h0) h279 he hh with ⟨m, h3, h4⟩ | h3
  · -- the round before the last had a task
    have task : ∀ c, ld c = t.1.val → ∃ kd, kd ≠ 0 ∧ W.Posted c (n - 2) 0 kd := fun c hc => by
      obtain ⟨kd, _, _, h5, h6⟩ := turn_was_told TN h7 h0 hh.lt.le hh.past (n := n - 2) (by omega) hc
      exact ⟨kd, h5, h6.1⟩
    by_contra hcon
    push Not at hcon
    refine h4 fun p hp' => ?_
    have hp' : p < 704 := by simpa [taskP, Mode.slots] using hp'
    obtain ⟨u, g1, g2, g3⟩ := W.thread (t.1.val + p / 352) (if p % 352 / 32 < 3 then p % 352 / 32 + 4 else p % 352 / 32 + 5) (p % 32) (by unfold rk at h0; omega) (by split <;> omega) (by omega)
    have hcu : Con u := ⟨by rw [g2]; split <;> omega, by rw [g2]; split <;> omega⟩
    have hlu : ld u.1 = t.1.val := by rw [g1]; unfold rk at h0; unfold ld; omega
    have hAl : (lp u).A < 6503 := of_cons (P := fun w r => (lpOf w r).A < 6503) (by decide +kernel) hcu (W.wp_lt u)
    rcases lacks_all S.toStopped (L := [(lp u).A]) (by simp) (fun K hK => by rw [List.mem_singleton.1 hK]; exact of_cons (P := fun w r => together (lpOf w r).A = true) (by decide +kernel) hcu (W.wp_lt u)) u (n - 2) with ⟨iu, i1, i2, i3, i4⟩ | ⟨v, iv, i1, i2, i3⟩
    · have i3 := List.mem_singleton.1 i3
      rw [cntL_one] at i4
      have hd : W.Done u iu := i2 iu (Nat.lt_succ_self iu)
      have hpi := i2.mono (Nat.le_succ iu)
      have hr' := List.getElem?_eq_getElem i1
      obtain ⟨n1, v1, k1, k2, k3⟩ := cons_arr i1 i3 hpi hr' (done_step S.toStopped i1 hd)
      obtain rfl : n1 = n - 2 := k2.symm.trans i4
      rw [hlu, show (n - 2) % 2 = n % 2 by omega] at k3
      obtain ⟨b, hb⟩ := hit_own hr' hd k3 ⟨_, rfl⟩
      refine ⟨b, arr_free.2 ⟨Nat.mod_lt _ (by decide), u, iu, b, hpi, i1, hcu, hlu, i3, by omega, ?_, rfl, hb⟩⟩
      unfold seat rk; rw [g1, g2, g3]; unfold rk at h0; split <;> split <;> omega
    · have e1 : wp v = wp u := i1.2.symm
      have e2 : rk v = rk u := by unfold rk; rw [i1.1]
      have hcv : Con v := ⟨by rw [e1]; exact hcu.1, by rw [e1]; exact hcu.2⟩
      have hlv : ld v.1 = ld t.1 := by rw [← i1.1, hlu, hld]
      have eL : lp v = lp u := by unfold lp; rw [e1, e2]
      rw [cntL_one, ← eL] at i3
      obtain ⟨kd, hk1, hk2⟩ := task v.1 (hlv.trans hld)
      rcases con_where S hcv i2 with ⟨h5, h6⟩ | h5 | ⟨h5, h6, h7'⟩
      · -- at its next letter it has freed all slots before
        have k := slot_freed hcv i2.lt i2.past (.inl h5)
        have := hcon v iv ⟨by rw [h5]; exact of_cons (P := fun w r => (lpOf w r).K ∈ taskLs) ⟨by decide, by decide, by decide, fun w hw r hr h => by rw [(by decide : ∀ w < 16, ∀ r < 2, 8 ≤ w → (lpOf w r).K = 3436) w hw r hr h]; decide⟩ hcv (W.wp_lt v), h6⟩ (.inl h5) hcv hlv
        omega
      · obtain ⟨j, m, j1, j2, j3, j4⟩ := gone_far S hcv i2 h5 rfl hk2 hk1
        have k := freed_bye hcv (show j < _ by have := i2.lt; omega) (i2.past.mono j1.le) j2
        have := (W.way v).cnt_mono (K := (lp v).A) j1.le
        omega
      · have hcon := hcon v iv ⟨h6, h7'⟩ (.inr h5) hcv hlv
        by_cases h8 : W.pc v iv = 3458
        · have k := freed_ep hcv i2.lt i2.past h8
          have := hcon.2 k.1 h8; omega
        · have k := slot_freed hcv i2.lt i2.past (.inr ⟨h5, h6, h8⟩)
          omega
  · -- the lap itself: a lane that has freed this round's slot has been told the round's task, which a mate has got
    exfalso
    obtain ⟨a1, ha1⟩ := h3 0 (by simp [taskP, Mode.slots])
    obtain ⟨-, u, iu, i0, b1, b2, b3, b4, b5, b6, -, -, b7⟩ := arr_free.1 ha1
    have hrn : rnd W u iu = n + 1 := by
      have h1 := (W.way u).pot (lp1 u).hK b2.le (by rw [show (W.st u iu).pc = (lp u).A from b5]; exact (lp2 u).pA.2.2.1) (by rw [show (W.st u iu).pc = (lp u).A from b5]; exact (lp2 u).pA.2.2.2.1)
      have h2 := (W.way u).pot (lp2 u).hA b2.le (by rw [show (W.st u iu).pc = (lp u).A from b5]; exact (lp2 u).pA.2.2.1) (by rw [show (W.st u iu).pc = (lp u).A from b5]; exact (lp2 u).pA.2.2.2.2)
      simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h1 h2
      unfold rnd; omega
    obtain ⟨m, y, c1, c2, w, iw, c3⟩ := heard_task b3 b2 b1 (by rw [b5]; exact of_cons (P := fun w r => within (byeOf w r).D (lpOf w r).A = true) (by decide +kernel) b3 (W.wp_lt u))
    obtain rfl : m = n := by omega
    obtain ⟨-, l, b, s, q3, q4, -⟩ := told_won TN c3 c2
    have hmw : Mate w t := ⟨Fin.ext (by rw [c3.2.2.2.1, b4]), c3.2.2.2.2.1.trans h7.symm⟩
    have := won_most S h7 h0 (.inl h) hmw c3.1.le c3.2.1
    rw [q3, List.length_append, q4] at this
    have : m + 1 ≤ (W.won t i).length := this
    omega
end World
end Lachesis.MegaMoeEightGpus
