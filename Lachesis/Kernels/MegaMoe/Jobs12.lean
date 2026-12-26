import Kernels.MegaMoe.Jobs11

/-! # A drawn task is told -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

theorem leave_text : onceOk 2692 [2679] [(2680, 2693)] = true ∧ flatOn 2678 0 = true ∧ headOf 2729 = 2727 ∧ predT 2727 = [1190, 2726] ∧ (cutOf 2727).isSome ∧ headOf 2726 = 2714 ∧ predT 2714 = [2701, 2713] ∧ (cutOf 2714).isSome ∧ headOf 2701 = 2700 ∧ headOf 2713 = 2700 ∧ predT 2700 = [2678] ∧ (cutOf 2700).isSome := by decide +kernel
theorem line1190 : line 1190 = (some (881, true), .bra 2727) ∧ look (bankAt 1190) 881 = some (.binary (.setp .ne 32 false) (.unary .mov (.var 0)) (.lit 0)) := by decide +kernel
theorem poll_role : [2674, 2677].all (fun p => (List.range 32).all fun j => !(roleAt p).testBit j || Nat.beq j 14) = true := by decide +kernel

namespace World
variable {N : Nat → Nat}

theorem poll_who {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : W.pc t i = 2674 ∨ W.pc t i = 2677) : wp t = 7 ∧ rk t = 0 := by
  have h1 := List.all_eq_true.1 poll_role (W.pc t i) (by rcases h with h | h <;> rw [h] <;> simp)
  have h2 := W.role hi hp (by omega)
  have h3 := List.all_eq_true.1 h1 (2 * wp t + rk t) (List.mem_range.2 (by have := W.wp_lt t; have := rk_lt t; omega))
  rw [h2] at h3
  simp only [Bool.not_true, Bool.false_or, Nat.beq_eq] at h3
  have := rk_lt t; omega

/-- **A poll's number is an addition's**, of the last that it saw. -/
theorem poll_from {t : Thread k} {i o n : Nat} {e : W.E} {c : Cond} (ho : o ∈ ctrL) (hpc : W.pc t i = 2674 ∨ W.pc t i = 2677) (he : W.H.ev e = .own t (t, i) 1 (.acc ⟨gl k (bufA k + o) 4, .read (.strong .relaxed .sys) (.wait c) (.num n)⟩)) (hn : 0 < n % 2 ^ 32) :
    ∃ (v : Thread k) (i' p x : Nat) (a : W.E), W.Tix v i' p a x ∧ ctr v.1 p = o ∧ (∀ l, W.H.In e l → W.H.rf a l e) ∧ W.H.Before a e ∧ n % 2 ^ 32 = (x % 2 ^ 32 + 1) % 2 ^ 32 := by
  have hp := past_of he
  obtain ⟨i1, n1, rc, h1, h2, -⟩ := own_pos he
  obtain rfl : i = i1 := (Prod.mk.inj h1).2
  have hi := (List.getElem?_eq_some_iff.1 h2).1
  have hF := fore_sched (poll_who hi hp hpc).1 hi hp (by rcases hpc with h | h <;> rw [h] <;> decide)
  have ho' : o ≤ 40 ∧ 28 ≤ o := by simp only [ctrL, List.mem_cons, List.not_mem_nil, or_false] at ho; omega
  have hR : W.H.Reads e := by simp [Exec.Reads, Exec.acc?, he, Op.reads, Op.mapR]
  have hrv : W.H.rv e = .num n := by simp [Exec.rv, Exec.acc?, he, Op.rv?, Op.mapR]
  have hin : ∀ l, W.H.In e l ↔ l ∈ gl k (bufA k + o) 4 := fun l => by simp only [Exec.In, Exec.fp, he]; exact Iff.rfl
  have src : ∀ {w l}, W.H.rf w l e → W.H.IsInit w ∨ W.Draws o w := fun {w l} hrf => by
    obtain ⟨hw, -, hl, hl'⟩ := W.ha.wf.rf_wf _ _ _ hrf
    by_cases h0 : W.H.IsInit w
    · exact .inl h0
    rcases ctr_write ho hl h0 hw ((hin l).1 hl') with h | ⟨u, i2, j2, b, g1, g2, g3, -, -⟩
    · exact .inr h
    · obtain ⟨z1, z2⟩ := zero_ev g1 g2
      exact (W.ha.not_cause_rf hrf (W.ha.base_cause (grid_cross he g1 hF g3 (by simp [Exec.tcgen05, he]) z1) (proxy_own he (by simp)) z2)).elim
  have strong : ∀ {w}, W.Draws o w → W.H.MorallyStrong e w := fun {w} h => by
    obtain ⟨v, i', p, x, X, hc⟩ := h
    have h1 := X.ev
    rw [hc] at h1
    refine .of_acc he h1 (.inr ⟨?_, ?_⟩) (by simp) (by simp)
    · simp [ScopeIncludes, scope?, acc?, he, Op.scope?, Op.mapR]
    · simp [ScopeIncludes, scope?, acc?, h1, Op.scope?, Op.mapR]
  rcases one_source W.ha hR (fun {w l} hrf => (src hrf).imp_right fun h => ⟨.inl (strong h), fun l' hl' => by
      obtain ⟨v, i', p, x, X, hc⟩ := h
      have h1 := X.ev; rw [hc] at h1
      simp only [Exec.In, Exec.fp, h1]; exact (hin l').1 hl'⟩) with h0 | ⟨w, hwi, hw⟩
  · exfalso
    have z : ∀ i < 4, n / 256 ^ i % 256 = 0 := fun i hi => by
      obtain ⟨e0, l, hrf, hal, h1 | ⟨t', j2, j', x, rc, g1, -⟩⟩ := byte_from W (v := bufA k + o) (w := 4) (by simp only [Exec.fp, he, Ev.fp]) hR hrv (by omega) (by omega) hi
      · have hz := KLaunch.Holds.init W.set.admits (W.set.host.words.2 (o + i) (by omega) (by omega)) (j := 0) (l := l) (by decide) (by
          rw [show inBuffer k (o + i) + 0 = bufA k + o + i by unfold inBuffer; change bufA k + _ + 0 = _; omega]; exact hal)
        rw [h1.2 _ hz]; simp
      · exact absurd (h0 _ _ hrf) (not_init_own g1)
    have := zero_word (z 0 (by decide)) (z 1 (by decide)) (z 2 (by decide)) (z 3 (by decide))
    omega
  · obtain ⟨l0, hl0⟩ : ∃ l, l ∈ gl k (bufA k + o) 4 := by
      obtain ⟨-, h2⟩ := gl_at W (v := bufA k + o) (w := 4) (by omega) (by omega)
      obtain ⟨l, h3, -⟩ := h2 0 (by decide); exact ⟨l, List.mem_of_getElem? h3⟩
    have hrf := hw l0 ((hin l0).2 hl0)
    have hD := (src hrf).resolve_left hwi
    obtain ⟨v, i', p, x, X, hc⟩ := id hD
    refine ⟨v, i', p, x, w, X, hc, hw, .single (.inr (.inr ⟨l0, hrf⟩)), ?_⟩
    have h4 := X.ev
    rw [hc] at h4
    have hwv : W.H.wv w = .num ((x % 2 ^ 32 + 1) % 2 ^ 32) := by
      simp only [Exec.wv, h4, Exec.acc?, Op.mapR, Upd.eval, AtomOp.apply, op_add]; simp
    have hC := counted (W := W) ho
    have : W.H.rv e = W.H.wv w := W.ha.rv_eq hR hw (by simp only [Exec.fp, he, h4, Ev.fp]) (.inr ⟨_, 8, hwv, fun l hl => ?_, ?_⟩)
    · rw [hrv, hwv] at this; rw [Val.num.inj this, Nat.mod_mod]
    · obtain ⟨j, -, h5⟩ := (ctr_gl W ho).2 l ((hin l).1 hl)
      obtain ⟨_, _, _, _, _, _, _, hsp, -⟩ := id W.he
      obtain ⟨_, _, _, _, _, rfl⟩ := allocLoc_byte h5
      rw [hsp]; rfl
    · simp only [Exec.fp, he, Ev.fp, (ctr_gl W ho).1]; exact Nat.mod_lt _ (by decide)

/-- **The scheduler comes to its barrier from the end's letter.** -/
theorem left_end (TN : Lanes W N) {t : Thread k} (h0 : rk t = 0) {I : Nat} (hI : I < (W.runs t).length) (hp : W.Past t I) (hpc : W.pc t I = 2729) : ∃ J < I, W.pc t J = 2678 ∧ W.Past t J ∧ cnt (W.st t) 1270 J = cnt (W.st t) 1270 I ∧ W.Lost N t J := by
  obtain ⟨-, -, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := leave_text
  obtain ⟨m, m1, m2, m3, m4, m5, -⟩ := arrived W hI.le hp hpc (by decide) a1 (by decide) (by decide) (by decide)
  have hpr := came_from W m2 m4 (by decide) a3
  rw [a2] at hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
  rcases hpr with h | h
  · exfalso
    have h1 := (took_br m2 h line1190.1 line1190.2).1 (by rw [m4]; decide)
    have h2 := (fit m2.le (m3.mono (Nat.le_succ m)) (by rw [h]; decide)).1
    have h3 : W.ρ t m 0 = 0 := by
      obtain ⟨-, h1, h2⟩ := (W.way t).inv m2.le
      rw [h2 _ (by decide)]
      change ((env k d t).start.regs _).getD 0 = _; rw [W.set.initial t]; exact h0
    simp only [Term.eval, op_mov, op_ne, h3] at h1
    exact h1 rfl
  obtain ⟨n, n1, n2, n3, n4, n5, -⟩ := arrived W m2.le (m3.mono (Nat.le_succ m)) h (by decide) a4 (by decide) (by decide) (by decide)
  have hpr := came_from W n2 n4 (by decide) a6
  rw [a5] at hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
  obtain ⟨p, p1, p2, p3⟩ : ∃ p, W.pc t n = p ∧ headOf p = 2700 ∧ p < len ∧ 2700 < p ∧ (List.range (p - 2700)).all (fun j => !Nat.beq (2700 + j) 1270) = true := by
    rcases hpr with h | h
    · exact ⟨_, h, a7, by decide, by decide, by decide⟩
    · exact ⟨_, h, a8, by decide, by decide, by decide⟩
  obtain ⟨p3, p4, p5⟩ := p3
  obtain ⟨q, q1, q2, q3, q4, q5, -⟩ := arrived W n2.le (n3.mono (Nat.le_succ n)) p1 p3 p2 (by omega) (by decide) p5
  have hpr := came_from W q2 q4 (by decide) a10
  rw [a9, List.mem_singleton] at hpr
  obtain ⟨-, -, -, -, -, -, -, -, h9, h10⟩ := heads_loop
  have hz : W.ρ t q 138405 ≠ 0 := (took_br q2 hpr h9 h10).1 (by rw [q4]; decide)
  obtain ⟨j, rfl⟩ : ∃ j, q = j + 1 := by
    cases q with
    | zero => have := (W.way t).pc0.symm.trans hpr; omega
    | succ j => exact ⟨j, rfl⟩
  refine ⟨j + 1, by omega, hpr, q3.mono (Nat.le_succ _), by rw [cnt_step hpr (by decide), q5, cnt_step p1 (by omega), n5, cnt_step h (by decide), m5], ?_⟩
  rcases out TN (show j < (W.runs t).length by omega) (q3.mono (Nat.le_succ _)) hpr with ⟨s, g, T, hW, -⟩ | ⟨hL, -⟩
  · exact absurd hW.2.2.2.2.1 hz
  · exact hL

/-- **A lane that has drawn comes to its round's end**, if it comes to its barrier. -/
theorem drawn_end (TN : Lanes W N) {t : Thread k} {i p x I : Nat} {e : W.E} (X : W.Tix t i p e x) (hI : I < (W.runs t).length) (hp : W.Past t I) (hpc : W.pc t I = 2729) : ∃ J, i ≤ J ∧ J < I ∧ W.pc t J = 2678 ∧ W.Past t J ∧ cnt (W.st t) 1270 i = cnt (W.st t) 1270 J := by
  have T := W.way t
  obtain ⟨w7, r0⟩ := draw_who X.lt X.past (by rw [X.pc]; exact X.low)
  have hiI : i < I := by
    by_contra hn
    have h1 := X.fore
    unfold Fore at h1
    rw [ite_eq_right (by omega), ite_eq_left (by omega)] at h1
    rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hn) with h | h
    · have h2 := cntL_mono (L := barLs 9) (st := W.st t) (show I + 1 ≤ i by omega)
      simp only [cntL] at h2
      rw [ite_eq_left (by rw [show (W.st t I).pc = 2729 from hpc]; decide)] at h2
      omega
    · exact h1.2 (by rw [← h, hpc]; decide)
  obtain ⟨J, J1, J2, J3, J4⟩ : ∃ J, J < I ∧ W.pc t J = 2678 ∧ W.Past t J ∧ cnt (W.st t) 1270 i = cnt (W.st t) 1270 J := by
    rcases Nat.lt_or_eq_of_le (T.cnt_mono (K := 1270) hiI.le) with h | h
    · obtain ⟨J, _, _, _, a, b, c, d, -⟩ := closed_round TN hI.le hp (first_round X) h
      exact ⟨J, a, b, c, d.symm⟩
    · obtain ⟨J, a, b, c, d, -⟩ := left_end TN r0 hI hp hpc
      exact ⟨J, a, b, c, h.trans d.symm⟩
  refine ⟨J, ?_, J1, J2, J3, J4⟩
  by_contra hn
  have h1 := T.inside once_ends.2.2.2 (show J < i by omega) X.lt.le (T.pc_lt X.lt) (by rw [show (W.st t J).pc = 2678 from J2]; simp) J4.symm
  rw [show (W.st t i).pc = p from X.pc] at h1
  have := X.low
  simp only [drawL, List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl <;> cases h1

/-- **When a lane has passed the warp's barrier after a task, both blocks were told it.** -/
theorem all_told (TN : Lanes W N) {t : Thread k} (hw : wp t = 7) (h0 : rk t = 0) {J s g T r n : Nat} (hW : W.Won N t J s g T) (hJ : J < r) (hJp : W.pc t J = 2678) (hr : r < (W.runs t).length) (hp : W.Past t (r + 1)) (hpc : W.pc t r = 2692) (hc : cnt (W.st t) 1270 J = cnt (W.st t) 1270 r) (hn : cnt (W.st t) 1270 J = n + 1) {c : Nat} (hcc : ld c = t.1.val) :
    ∀ x tm, taskV[x]? = some tm → Posted W c n x (tm.eval (W.ρ t J) % 2 ^ 32) := by
  obtain ⟨⟨mm, l1⟩, l2, l3, l4, l5, l6⟩ := line2692
  have hrr := List.getElem?_eq_getElem hr
  have N' := W.nx hrr
  have hln : line (W.st t r).pc = _ := (congrArg line hpc).trans l1
  have hf := W.all_good hrr (by rw [show line (W.pc t r) = _ from hln]; rfl) (hp r (Nat.lt_succ_self r)) (hp.mono (Nat.le_succ r))
  obtain ⟨told, pick, hs⟩ := N'.took hln hf
  replace hs := barWarp_step hs
  obtain ⟨u0, h1, h2, h3⟩ := meet_gives (by fullmask) hs hf
  obtain ⟨sm, v, hwt⟩ := meet_wait (by fullmask) hs hf
  have hq32 : c % 2 < 32 := by omega
  obtain ⟨f, hq⟩ := heard_all hrr (hp r (Nat.lt_succ_self r)) ⟨1, sm, v, hwt⟩ h3 ⟨c % 2, hq32⟩
  have hsite := meet_site hs hf hq
  obtain ⟨u, i', r', g1, g2, g3, g4, g5, g6, g7, -⟩ := offer_of hrr (hp r (Nat.lt_succ_self r)) ⟨1, sm, v, hwt⟩ h3 hq
  have hpu : W.pc u i' = 2692 := (g7.trans hsite).trans hpc
  have hiu := (List.getElem?_eq_some_iff.1 g4).1
  have hm : Mate t u := ⟨g1.symm, g2.symm⟩
  obtain ⟨⟨hT, -⟩, -⟩ := (prem W).meet hm hr hiu (hp.mono (Nat.le_succ r)) g5 (W.clean (hp.mono (Nat.le_succ r))) (W.clean g5) (by rw [show line (W.pc t r) = _ from hln]; rfl) (by rw [hpu, l1]; rfl) trivial g6.symm
  have hcu := hT.cnt 1270 join2678.2.2
  -- the mate's own store
  obtain ⟨a, rfl⟩ : ∃ a, i' = a + 1 := by
    cases i' with
    | zero => have := (W.way u).pc0.symm.trans hpu; omega
    | succ a => exact ⟨a, rfl⟩
  have hpr := came_from W (show a < (W.runs u).length by omega) hpu (by decide) (by decide +kernel)
  rw [heads_loop.2.2.2.2.1] at hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
  have hln2 : ln u < 2 := by rw [g3]; exact Nat.mod_lt _ (by decide)
  have hpa : W.pc u a = 2691 := by
    refine hpr.resolve_left fun h => ?_
    have h1 := (took_br (show a < (W.runs u).length by omega) h l2 l3).1 (by rw [hpu]; decide)
    simp only [Term.eval, op_mov, op_gt, ln_num (show a ≤ (W.runs u).length by omega)] at h1
    rw [ite_eq_right (by omega)] at h1; exact h1 rfl
  obtain ⟨m1, m2, m3, m4⟩ := (W.way u).at_ (q := 2689) (show a ≤ _ by omega) hpa (by decide) (by rw [l4]; decide) (by decide)
  obtain ⟨b, b1, b2, b3, b4, b5, b6⟩ := arrived W m3.le (g5.mono (by omega)) m2 (by decide) heads_out.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) (by decide)
  have b7 : cnt (W.st u) 1270 (a - (2691 - 2689)) = cnt (W.st u) 1270 (a + 1) := by
    refine (cnt_same (by omega) fun m h1 h2 => ?_).symm
    have := ((W.way u).stretch (show a ≤ _ by omega) hpa (by decide)).2 (a - m) (by rw [l4]; omega)
    rw [show a - (a - m) = m by omega] at this
    rw [this]; omega
  obtain ⟨g', hW'⟩ := mates_won TN hm hW (hJ.trans hr).le (hp.mono (by omega)) hJp (show b + 1 ≤ (W.runs u).length by omega) b3 b4 (by rw [hc, hcu, b5, b7])
  have hsame := same_words hm.1 hW hW'
  have hld : ld t.1 = t.1.val := by unfold ld; unfold rk at h0; omega
  intro x tm hx
  refine ⟨u, a - (2691 - 2689), m3, g5.mono (by omega), ?_, by rw [g1]; exact hcc.symm, g2.trans hw, by rw [b7, ← hcu, ← hc, hn], .inl ⟨m2, tm, hx, ?_⟩⟩
  · rw [g1, hld, g3, ← hcc]; unfold ld; simp only; omega
  · have := List.all_eq_true.1 task_vars _ (List.mem_of_getElem? hx)
    rw [hsame tm (List.mem_of_getElem? hx)]
    split at this
    · rename_i v
      simp only [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at this
      simp only [Term.eval, b6 v (.inl this.1.1)]
    · cases this

/-- **A low ticket's task is told to both blocks**, if its lane comes to its barrier. -/
theorem low_told (TN : Lanes W N) {K p s v b : Nat} (hx : (K, p, s, v, b) ∈ draws) {t : Thread k} {i x I : Nat} {e : W.E} (X : W.Tix t i p e x) (hl : x % 2 ^ 32 < wd s * sumTo N 32) (hI : I < (W.runs t).length) (hp : W.Past t I) (hpc : W.pc t I = 2729) :
    ∃ n, (∀ c, ld c = t.1.val → Job W c n (kd s) (x % 2 ^ 32 / wd s) (slice s t.1 (x % 2 ^ 32))) ∧ (1310 < s → ∃ j, j < (W.runs t).length ∧ W.Past t (j + 1) ∧ W.pc t j = 2677 ∧ W.ρ t j 137890 = x % 2 ^ 32 / wd s) := by
  have T := W.way t
  obtain ⟨w7, r0⟩ := draw_who X.lt X.past (by rw [X.pc]; exact X.low)
  obtain ⟨J, J0, J1, J2, J3, J4⟩ := drawn_end TN X hI hp hpc
  have hG := tix_got hx X J0 (J1.trans hI).le J3 J2 J4
  obtain ⟨hW, j, rfl, hj⟩ := win_out TN (draw_flat _ hx).2.1 hG hl (J1.trans hI).le J3 J2
  obtain ⟨-, -, -, -, -, -, -, -, h9, h10⟩ := heads_loop
  -- on to the warp's barrier
  have h1 : W.pc t (j + 1 + 1) = 2679 := by
    have h3 := (T.goes (i := j + 1) (by omega)).resolve_left fun h => T.goes_len (by omega) h
    by_contra hne
    have h4 := (took_br (show j + 1 < (W.runs t).length by omega) J2 h9 h10).1 hne
    exact h4 hW.2.2.2.2.1
  have h2 : j + 1 + 1 < I := by
    rcases Nat.lt_or_eq_of_le (show j + 1 + 1 ≤ I by omega) with h | h
    · exact h
    · rw [h, hpc] at h1; cases h1
  have h3 : cnt (W.st t) 2692 (j + 1 + 1) < cnt (W.st t) 2692 I := by
    refine lt_of_le_of_ne (T.cnt_mono h2.le) fun h => ?_
    have := T.inside leave_text.1 h2 hI.le (T.pc_lt hI) (by rw [show (W.st t (j + 1 + 1)).pc = 2679 from h1]; simp) h
    rw [show (W.st t I).pc = 2729 from hpc] at this; cases this
  obtain ⟨r, r1, r2, r3, r4⟩ := first_after h3 h2.le
  have h5 : cnt (W.st t) 1270 (j + 1) = cnt (W.st t) 1270 r := by
    rw [cnt_step J2 (by decide)]
    refine (cnt_same r1 fun m m1 m2 => ?_).symm
    rcases Nat.lt_or_eq_of_le m1 with h | h
    · have := T.inside leave_text.1 h (show m ≤ _ by omega) (T.pc_lt (by omega)) (by rw [show (W.st t (j + 1 + 1)).pc = 2679 from h1]; simp) (le_antisymm (T.cnt_mono h.le) (by rw [← r4]; exact T.cnt_mono m2.le))
      intro h6; rw [h6] at this; cases this
    · subst h; rw [show (W.st t (j + 1 + 1)).pc = 2679 from h1]; decide
  obtain ⟨n, hn⟩ : ∃ n, cnt (W.st t) 1270 (j + 1) = n + 1 := ⟨cnt (W.st t) 1270 (j + 1) - 1, by have := first_round X; omega⟩
  have hA := fun {c : Nat} (hc : ld c = t.1.val) => all_told TN w7 r0 hW (show j + 1 < r by omega) J2 (r2.trans hI) (hp.mono (by omega)) r3 h5 hn hc
  obtain ⟨l1, l2⟩ := won_low TN hW
  refine ⟨n, fun c hc => ⟨?_, ?_, ?_⟩, fun h => ⟨j, by omega, J3, hj h⟩⟩
  · have := hA hc 0 _ rfl
    simp only [Term.eval, hW.2.2.2.1] at this
    rwa [Nat.mod_eq_of_lt (by rcases kd_cases s with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> decide)] at this
  · have := hA hc 4 _ rfl
    simp only [Term.eval, hW.2.2.2.2.2.1] at this
    rwa [Nat.mod_eq_of_lt (l1.trans (by decide))] at this
  · have := hA hc 3 _ rfl
    simp only [Term.eval, hW.2.2.2.2.2.2.1] at this
    rwa [Nat.mod_eq_of_lt (l2.trans (by decide))] at this
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.low_told
