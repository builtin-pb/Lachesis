import Kernels.MegaMoe.LackR1
import Kernels.MegaMoe.JobsG
import Kernels.MegaMoe.LackJ
import Kernels.MegaMoe.OwnCross

/-! # A drawn task of the first matrix is told

Between a draw for the first matrix and the telling of its task the scheduler's lanes wait for nobody but each other. -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat}

theorem first_draws : ∀ x ∈ draws, x.2.2.1 ≤ 1310 → headOf x.2.1 ≤ x.1 ∧ x.1 < x.2.1 ∧ x.2.1 < x.2.2.1 ∧ onceOk x.2.2.1 [x.1] [(x.1 + 1, x.2.2.1 + 1)] = true ∧ together x.1 = true ∧ (line x.1).2.mask.isSome ∧ waitK (line x.1).2 = false ∧ x.2.1 ≤ 1309 ∧ 1281 ≤ x.1 := by decide +kernel

namespace World
/-- **A lane that heard a low ticket for the first matrix does not go on to draw for the second.** -/
theorem first_only (TN : Lanes W N) {t : Thread k} {g s T J : Nat} (hs : s = 1289 ∨ s = 1310) (hG : W.Got t g s T J) (hT : T < 8 * sumTo N 32) (hJ : J ≤ (W.runs t).length) (hp : W.Past t J) (hpc : 2580 ≤ W.pc t J ∧ W.pc t J < 2678) : False := by
  obtain ⟨⟨f1, f2, f3, f4, f5, -, -, -, -⟩, f10, f11⟩ := flats
  obtain ⟨-, -, o3, -⟩ := once_ends
  have T' := W.way t
  have hB := sum_blk TN.small
  obtain ⟨g1, g2, g3, g4⟩ := hG
  have hJl : W.pc t J < len := by unfold len; omega
  have low : ∀ s g, s = 1289 ∨ s = 1310 → g < (W.runs t).length → W.Past t (g + 1) → W.pc t g = s → W.ρ t (g + 1) (ans s 0) < 2 ^ 32 := fun s g hs hg hpg hpc => ticket_low (by rcases hs with rfl | rfl <;> simp [shufL]) hg hpg hpc
  have cs : ∀ m, g ≤ m → m ≤ J → cnt (W.st t) 1270 m = cnt (W.st t) 1270 J := fun m h1 h2 => by
    have h3 := T'.cnt_mono (K := 1270) h1
    have h4 := T'.cnt_mono (K := 1270) h2
    omega
  have uniq : ∀ {s' g' T0}, W.Got t g' s' T0 (g + gap s + 1) → s' = s → g + gap s + 1 ≤ J → T0 = T := fun {s' g' T0} h h0 h1 => by
    obtain ⟨a1, a2, a3, a4⟩ := h
    subst h0
    have h2 : cnt (W.st t) 1270 g' = cnt (W.st t) 1270 g := by rw [a3, cs _ (by omega) (by omega), g3]
    have : g' = g := by
      have h3 : ∃ K p v b, (K, p, s', v, b) ∈ draws := by
        rcases hs with rfl | rfl
        exacts [⟨_, _, _, _, .head _⟩, ⟨_, _, _, _, .tail _ (.head _)⟩]
      obtain ⟨_, _, _, _, h3⟩ := h3
      rcases (draw_text h3).on with on | on <;> exact T'.once_eq on (by omega) (by omega) (by rw [show (W.st t g').pc = s' from a2]; simp) (by rw [show (W.st t g).pc = s' from g2]; simp) h2
    subst this
    rw [← a4, g4]
  have settle : g + gap s + 1 ≤ J ∧ W.pc t (g + gap s + 1) = 1317 ∧ W.ρ t (g + gap s + 1) 120482 = 0 := by
    rcases hs with rfl | rfl
    · obtain ⟨h1, h2⟩ := ahead hJ f1 g2 g1.le fun q hq => by omega
      have h1' : g + 9 < J := lt_of_le_of_ne h1 fun h => by rw [h] at h2; omega
      have h3 : W.pc t (g + 9 + 1) = 1317 := by
        by_contra hne
        have h4 := (took_br (show g + 9 < (W.runs t).length by omega) h2 f10 f11).2 hne
        have h5 := sum_is TN (show g + 9 ≤ (W.runs t).length by omega) (hp.mono (by omega)) (by rw [h2]; decide) (by rw [h2]; decide)
        have h6 := T'.still' (q := 1290) (show g + 9 ≤ (W.runs t).length by omega) h2 (by decide) (by decide +kernel) (by decide) (t := .var 10412) (by decide)
        change W.ρ t (g + 9) 10412 = W.ρ t (g + 9 - (1298 - 1290)) (ans 1289 0) at h6
        rw [show g + 9 - (1298 - 1290) = g + 1 by omega, g4] at h6
        simp only [limE, Term.eval, op_or, op_lt] at h4
        have hT32 := low 1289 g (.inl rfl) (g1.trans_le hJ) (hp.mono (by omega)) g2
        rw [g4] at hT32
        rw [h5, op_shl _ _ _ (by decide) (by decide), (claim_nums (e := 3) (a := 0) hB (by decide) (by decide)).1, h6, Nat.mod_eq_of_lt hT32] at h4
        exact yes_or hT h4
      obtain ⟨s', g', T0, h5, h6, h7⟩ := claimed_by TN claim1 (show g + 9 < (W.runs t).length by omega) (hp.mono (by omega)) h3 low
      rcases h5 with ⟨rfl, -, -⟩ | ⟨-, h5, -⟩
      · refine ⟨h1', h3, ?_⟩
        obtain rfl := uniq h6 rfl h1'
        exact (h7.resolve_right fun h => absurd hT (Nat.not_lt.2 h.1)).2.1
      · rw [h2] at h5; cases h5
    · obtain ⟨h1, h2⟩ := ahead hJ f2 g2 g1.le fun q hq => by omega
      obtain ⟨-, h3⟩ := ahead (n := 6) hJ (by exact List.all_eq_true.2 fun q hq => List.all_eq_true.1 f2 q (List.mem_range.2 (by have := List.mem_range.1 hq; omega))) g2 g1.le fun q hq => by omega
      obtain ⟨s', g', T0, h5, h6, h7⟩ := claimed_by TN claim1 (show g + 6 < (W.runs t).length by omega) (hp.mono (by omega)) h2 low
      rcases h5 with ⟨-, h5, -⟩ | ⟨rfl, -, -⟩
      · rw [h3] at h5; cases h5
      · refine ⟨h1, h2, ?_⟩
        obtain rfl := uniq h6 rfl h1
        exact (h7.resolve_right fun h => absurd hT (Nat.not_lt.2 h.1)).2.1
  obtain ⟨a1, a3, a4⟩ := settle
  obtain ⟨b1, b2⟩ := ahead hJ f5 a3 a1 fun q hq => by omega
  have b2 : W.pc t (g + gap s + 1 + 1) = 1318 := b2
  have b3 : g + gap s + 1 + 1 < J := lt_of_le_of_ne b1 fun h => by rw [h] at b2; omega
  obtain ⟨-, -, -, -, -, -, q1, q2⟩ := edges1360
  have b4 : W.pc t (g + gap s + 1 + 1 + 1) = 1319 := by
    by_contra hne
    have h4 := (took_br (show g + gap s + 1 + 1 < (W.runs t).length by omega) b2 q1 q2).1 hne
    have h5 : W.ρ t (g + gap s + 1 + 1) 120482 = W.ρ t (g + gap s + 1) 120482 := by
      by_contra hc
      have := head_change W (q := 1317) (show g + gap s + 1 < (W.runs t).length by omega) (by decide) (by decide +kernel) hc
      rw [b2] at this; cases this
    exact h4 (by change W.ρ t _ 120482 = 0; rw [h5, a4])
  have b5 : g + gap s + 1 + 1 + 1 < J := lt_of_le_of_ne b3 fun h => by rw [h] at b4; omega
  have := T'.inside o3 b5 hJ hJl (by rw [show (W.st t (g + gap s + 1 + 1 + 1)).pc = 1319 from b4]; simp) (cs _ (by omega) (by omega))
  simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at this
  change 2580 ≤ (W.st t J).pc ∧ (W.st t J).pc < 2678 at hpc
  omega

/-- What the round's end says: a round won by a lane is told as its ticket says. -/
theorem won_told (S : W.Stopped) {t : Thread k} {J s g T n : Nat} (hw : wp t = 7 ∧ rk t = 0) (hJ : J < (W.runs t).length) (hp : W.Past t (J + 1)) (hpc : W.pc t J = 2678) (hn : cnt (W.st t) 1270 J = n + 1) (h : W.Won (rowsOf C (rows k)) t J s g T) {c : Nat} (hc : ld c = t.1.val) :
    Job W c n (kd s) (T / wd s) (slice s t.1 T) := by
  have TN := W.told_lanes
  obtain ⟨-, -, -, -, -, -, -, -, h9, h10⟩ := heads_loop
  have hpJ := hp.mono (Nat.le_succ J)
  obtain ⟨y, u, iu, hy⟩ := comes S hw hJ hpJ hpc hn hc
  have hld : ld t.1 = t.1.val := by have := hw.2; unfold rk at this; unfold ld; omega
  have words : ∀ {x tm}, taskV[x]? = some tm → x < 8 → Posted W c n x (tm.eval (W.ρ t J) % 2 ^ 32) := fun {x tm} hx h8 => by
    obtain ⟨y', hy'⟩ := hy.word (x' := x) h8
    have hm : Mate t u := ⟨Fin.ext (by rw [hy.2.2.2.1, hc]), hw.1.trans hy.2.2.2.2.1.symm⟩
    rcases stand TN hy' with ⟨h1, -⟩ | ⟨-, J', s', g', T', k0, k1, k2, k3, k4, tm', k5, k6⟩
    · exfalso
      have h0 : y = 0 := by
        rcases hy.2.2.2.2.2.2 with ⟨h, -⟩ | ⟨-, h⟩
        · rw [h1] at h; cases h
        · exact h
      subst h0
      have h2 := (sched_ways TN (show Sched t from hw) hJ hp hpc hn (hc.trans hld.symm) ⟨u, iu, hy⟩).2 rfl
      exact (took_br hJ hpc h9 h10).1 (by rw [h2]; decide) h.2.2.2.2.1
    · obtain ⟨g2, hW⟩ := mates_won TN hm h hJ.le hpJ hpc (k0.trans hy.1.le) k2 k1 (hn.trans k3.symm)
      rw [hx] at k5; cases k5
      have := same_words (congrArg id hm.1) h hW tm (List.mem_of_getElem? hx)
      rw [this, ← k6]; exact ⟨u, iu, hy'⟩
  obtain ⟨l1, l2⟩ := won_low TN h
  refine (⟨?_, ?_, ?_⟩ : Posted W c n 0 (kd s) ∧ Posted W c n 4 (T / wd s) ∧ Posted W c n 3 (slice s t.1 T))
  · have := words (x := 0) rfl (by decide)
    simp only [Term.eval, h.2.2.2.1] at this
    rwa [Nat.mod_eq_of_lt (by rcases kd_cases s with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> decide)] at this
  · have := words (x := 4) rfl (by decide)
    simp only [Term.eval, h.2.2.2.2.2.1] at this
    rwa [Nat.mod_eq_of_lt (l1.trans (by decide))] at this
  · have := words (x := 3) rfl (by decide)
    simp only [Term.eval, h.2.2.2.2.2.2.1] at this
    rwa [Nat.mod_eq_of_lt (l2.trans (by decide))] at this

/-- A mate that halts at a wait for others has come to the round's end, if the round's draw for the first matrix was low. -/
theorem past_draw {t u : Thread k} (hm : Mate t u) {K p s v b x i n iu ju : Nat} {e : W.E} {au : Access Loc Empty .thread} (hx : (K, p, s, v, b) ∈ draws) (hs : s ≤ 1310) (X : W.Tix t i p e x) (hl : x % 2 ^ 32 < 8 * sumTo (rowsOf C (rows k)) 32) (hn : cnt (W.st t) 1270 i = n + 1)
    (h : W.Halts u iu ju au) (hno : ¬W.AtMeet u iu au) : n < cnt (W.st u) 2678 iu := by
  have TN := W.told_lanes
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := first_draws _ hx hs
  simp only at c1 c2 c3 c4 c5 c6 c7 c8 c9
  have D := draw_text hx
  have hw := draw_who X.lt X.past (by rw [X.pc]; exact X.low)
  have hu : wp u = 7 ∧ rk u = 0 := ⟨hm.2.symm.trans hw.1, by have := hw.2; unfold rk at this ⊢; rw [← hm.1]; exact this⟩
  have T := W.way t
  have U := W.way u
  have hil := X.lt
  have hpl : p < len := by unfold len; omega
  obtain ⟨d1, d2, d3, -, d5, d6⟩ := sole X.lt X.pc (W.clean X.past) D.so
  obtain ⟨-, s2⟩ := T.stretch X.lt.le X.pc hpl
  have hk : cnt (W.st t) 1270 (i - (p - K)) = n + 1 := by
    rw [← hn]
    refine (cnt_same (by omega) fun q h1 h2 => ?_).symm
    have := s2 (i - q) (by omega)
    rw [show i - (i - q) = q by omega] at this; rw [this]; omega
  -- the meeting before the draw
  obtain ⟨i0, j1, _, e1, _, _, _, _, _, _, a1, a2, a3, -, -, a4, hT⟩ := mate_there hm (b := i - (p - K)) (by omega) (X.past.mono (by omega)) (by rw [d3]; exact c6)
  rw [d3] at a4
  have hcu : cnt (W.st u) 1270 i0 = n + 1 := by rw [← hT.cnt 1270 join2678.2.2, hk]
  have hwt := (h.wait hno).1
  have hi0 : i0 < iu := by
    rcases h.last a3 with h5 | ⟨rfl, -⟩
    · exact h5
    · rw [a4, c7] at hwt; cases hwt
  have hge := U.cnt_mono (K := 1270) hi0.le
  rw [hcu] at hge
  -- where it halts
  have h24 := role h.lt h.past (by
    by_contra hlt
    have := U.pot sched0 h.lt.le (U.pc_lt h.lt) (a := 0) (by
      have : ∀ p < 24, tab [(0, 248, 0), (1170, 1172, 0), (1184, 1188, 0), (1189, 1264, 0)] p = some 0 := by decide
      exact this _ (Nat.lt_of_not_le hlt))
    simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this; omega)
  rw [hu.1, hu.2] at h24
  have h5 := List.all_eq_true.1 sched_waits _ (List.mem_range.2 (U.pc_lt h.lt))
  rw [show (W.st u iu).pc = W.pc u iu from rfl, hwt, show (roleAt (W.pc u iu)).testBit 14 = true from h24] at h5
  simp only [Bool.and_self, Bool.not_true, Bool.false_or, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Nat.beq_eq] at h5
  have zero : ∀ p, W.pc u iu = p → tab [(0, 248, 0), (1170, 1172, 0), (1184, 1188, 0), (1189, 1264, 0)] p = some 0 → False := fun p h6 h7 => by
    have := U.pot sched0 h.lt.le (U.pc_lt h.lt) (a := 0) (by rw [show (W.st u iu).pc = p from h6]; exact h7)
    simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this; omega
  have tabv : ∀ {p : Nat} {a : Int}, W.pc u iu = p → tab [(0, 248, 0), (1170, 1172, 0), (1184, 1188, 0), (1189, 1271, 0), (1271, 1367, 1), (2580, 2679, 1), (2679, 2731, 0)] p = some a → (cnt (W.st u) 1270 iu : Int) - cnt (W.st u) 2678 iu = a := fun {p a} h6 h7 => by
    have := U.pot ends_tab h.lt.le (U.pc_lt h.lt) (a := a) (by rw [show (W.st u iu).pc = p from h6]; exact h7)
    simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this; omega
  -- not at the round's gate
  have atGate : W.pc u iu = 2674 ∨ W.pc u iu = 2677 → n < cnt (W.st u) 2678 iu := fun hg => by
    have h6 : (cnt (W.st u) 1270 iu : Int) - cnt (W.st u) 2678 iu = 1 := by rcases hg with h | h <;> exact tabv h rfl
    rcases Nat.lt_or_eq_of_le hge with h7 | h7
    · omega
    exfalso
    have hpi : i0 < (W.runs u).length := a1
    have hlt : cnt (W.st u) s i0 < cnt (W.st u) s iu := lt_of_le_of_ne (U.cnt_mono hi0.le) fun h8 => by
      have := U.inside c4 hi0 h.lt.le (U.pc_lt h.lt) (by rw [show (W.st u i0).pc = K from a4]; simp) h8
      rw [show (W.st u iu).pc = W.pc u iu from rfl] at this
      simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at this; omega
    obtain ⟨r, r1, r2, r3, r4⟩ := first_after hlt hi0.le
    have r3 : W.pc u r = s := r3
    have hrl := r2.trans h.lt
    have r5 : i0 < r := lt_of_le_of_ne r1 fun h => by rw [← h, a4] at r3; omega
    have hpr : W.Past u (r + 1) := h.past.mono r2
    have q1 : cnt (W.st u) 1270 r = n + 1 := by
      have := U.cnt_mono (K := 1270) r1; have := U.cnt_mono (K := 1270) r2.le; omega
    obtain ⟨w, i2, e2, x2, Y, y1, y2, y3, y4, y5, -⟩ := heard_draw hx hrl hpr r3
    -- the lane that drew
    have g1 : W.ρ u r (ans K 0) = W.ρ u (i0 + 1) (ans K 0) := U.hold_ans (by decide) (by unfold len; omega) r5 hrl.le fun m m1 m2 m3 => by
      have := U.inside c4 (i := i0) (j := m) m1 (by omega) (U.pc_lt (by omega)) (by rw [show (W.st u i0).pc = K from a4]; simp) (le_antisymm (U.cnt_mono (by omega)) (by rw [← r4]; exact U.cnt_mono m2.le))
      rw [m3] at this
      simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at this; omega
    have g2 : W.ρ u (i0 + 1) (ans K 0) = ln t := by
      obtain ⟨x0, c, a, m', t0, hK, -⟩ := sole_lines D.so
      have hkl : i - (p - K) < (W.runs t).length := by omega
      have hc1 : W.Clean t (i - (p - K) + 1) := W.clean (X.past.mono (by omega))
      have hc2 : W.Clean u (i0 + 1) := W.clean (h.past.mono hi0)
      have hme := same_visit hm c5 c6 hkl hpi (X.past.mono (by omega)) (h.past.mono hi0) d3 a4 (hT.cnt K c5)
      obtain ⟨-, -, h6⟩ := (prem W).alike hm hkl hpi (X.past.mono (by omega)) a2 hc1 hc2 (by rw [d3]; exact c6) (by rw [a4]; exact c6) trivial hme
      rw [d3] at h6
      have h7 := h6 0 x0 (by rw [hK]; rfl) D.un.1
      have h8 := T.gave (i := i - (p - K)) hkl (k := 0) (r := x0) (by rw [show (W.st t _).pc = K from d3, hK]; rfl) (by decide)
      have h9 := U.gave hpi (k := 0) (r := x0) (by rw [show (W.st u i0).pc = K from a4, hK]; rfl) (by decide)
      rw [show (W.st t (i - (p - K))).pc = K from d3, h7] at h8
      rw [show (W.st u i0).pc = K from a4] at h9
      rw [h9, ← h8, d5]
    obtain rfl : w = t := thr_ext (by rw [y1, hm.1]) (y2.trans hm.2.symm) (by rw [y5, g1, g2])
    obtain ⟨-, rfl⟩ := draw_one X Y (by rw [hn, y3, q1])
    obtain ⟨-, rfl⟩ := tix_inj X Y
    have hs' : s = 1289 ∨ s = 1310 := by
      simp only [draws, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx; omega
    exact first_only TN hs' ⟨r2, r3, by rw [q1, h7], y4⟩ hl h.lt.le h.past (by omega)
  rcases h5 with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
  · exact (zero _ h5 rfl).elim
  · exact (zero _ h5 rfl).elim
  · exact (zero _ h5 rfl).elim
  · have := tabv h5 (a := 0) rfl; omega
  · exact atGate (.inl h5)
  · exact atGate (.inr h5)
  · have := tabv h5 (a := 0) rfl; omega
  · have := tabv h5 (a := 0) rfl; omega

/-- **Each low ticket for the first matrix has its task told**, in a run that has stopped for good. -/
theorem drawn_told (S : W.Stopped) {t : Thread k} {K p s v b x i : Nat} {e : W.E} (hx : (K, p, s, v, b) ∈ draws) (hs : s ≤ 1310) (X : W.Tix t i p e x) (hl : x % 2 ^ 32 < 8 * sumTo (rowsOf C (rows k)) 32) {c : Nat} (hc : ld c = t.1.val) :
    ∃ n, Job W c n 1 (x % 2 ^ 32 / 8) (slice s t.1 (x % 2 ^ 32)) := by
  have TN := W.told_lanes
  have T := W.way t
  have hw := draw_who X.lt X.past (by rw [X.pc]; exact X.low)
  have hp9 := (first_draws _ hx hs).2.2.2.2.2.2.2.1
  simp only at hp9
  obtain ⟨n, hn⟩ : ∃ n, cnt (W.st t) 1270 i = n + 1 := ⟨cnt (W.st t) 1270 i - 1, by have := first_round X; omega⟩
  obtain ⟨F, f1, f2, f3⟩ : ∃ F ≤ (W.runs t).length, W.Past t F ∧ n < cnt (W.st t) 2678 F := by
    rcases S.stands t with ⟨h1, h2⟩ | ⟨i1, j1, a1, h⟩
    · -- a lane that has left
      obtain ⟨m, m1, m2, -⟩ := T.nth (left_by told_all_right h1 h2)
      have m2 : W.pc t m = 5923 := m2
      obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := by
        cases m with
        | zero => have := T.pc0.symm.trans m2; omega
        | succ m => exact ⟨m, rfl⟩
      have h3 := came_role (t := t) (i := m) (by omega) (h1.mono m1.le) (by rw [m2]; decide)
      rw [hw.1, hw.2, m2, ends_dom.2.1, List.mem_singleton] at h3
      obtain ⟨m0, m3, m4, -⟩ := T.at_ (q := 2729) (i := m) (by omega) h3 (by decide) (by rw [ends_dom.2.2.1]; decide) (by decide)
      have m3 : W.pc t (m - 1) = 2729 := m3
      have hend : (W.runs t).length ≤ m + 1 + 1 := by
        rcases T.goes (i := m + 1) m1 with h | ⟨h, -⟩
        · by_contra hlt
          exact absurd h (Nat.ne_of_lt (T.pc_lt (by omega)))
        · rw [show (W.st t (m + 1)).pc = 5923 from m2, show Warp.succs 5923 (line 5923).1 (line 5923).2 = [] by decide +kernel] at h; cases h
      have hX := X.lt; have hXp := X.pc
      have ne : ∀ {q r}, W.pc t q = r → 1309 < r → i ≠ q := fun h h' h'' => by rw [← h'', hXp] at h; omega
      have h4 := ne m2 (by decide); have h5 := ne h3 (by decide); have h6 := ne m3 (by decide)
      refine ⟨m - 1, by omega, h1.mono (by omega), ?_⟩
      have h7 := T.pot ends_tab (show m - 1 ≤ _ by omega) (T.pc_lt (by omega)) (a := 0) (by rw [show (W.st t (m - 1)).pc = 2729 from m3]; rfl)
      simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h7
      have h8 := T.cnt_mono (K := 1270) (show i ≤ m - 1 by omega)
      omega
    · refine ⟨i1, h.lt.le, h.past, ?_⟩
      by_cases hat : W.AtMeet t i1 a1
      · obtain ⟨u, iu, ju, au, g1, g2, g3, g4⟩ := mate_halts S told_all_right _ h hat rfl
        exact (past_draw g1 hx hs X hl hn g2 g3).trans_le (g4 2678 join2678.2.1)
      · exact past_draw ⟨rfl, rfl⟩ hx hs X hl hn h hat
  obtain ⟨J, j1, j2, j3, j4⟩ := end_visit f1 f2 f3
  have hJl : J < (W.runs t).length := j1.trans_le f1
  have hiJ : i ≤ J := by
    by_contra hlt
    have := T.inside once_ends.2.2.2 (show J < i by omega) X.lt.le (T.pc_lt X.lt) (by rw [show (W.st t J).pc = 2678 from j2]; simp) (j4.trans hn.symm)
    rw [show (W.st t i).pc = p from X.pc] at this
    have hx' := hx
    simp only [draws, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx'
    simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at this; omega
  have hk1 : kd s = 1 ∧ wd s = 8 := by unfold kd wd; rw [ite_eq_left hs, ite_eq_left hs]; exact ⟨rfl, rfl⟩
  have hG := tix_got hx X hiJ hJl.le j3 j2 (hn.trans j4.symm)
  obtain ⟨hW, -⟩ := win_out TN (draw_flat _ hx).2.1 hG (by rw [hk1.2]; exact hl) hJl.le j3 j2
  have := won_told S hw hJl (f2.mono j1) j2 j4 hW hc
  rw [hk1.1, hk1.2] at this
  exact ⟨n, this⟩

/-- **Every task of the first matrix whose block a second task has is told.** -/
theorem first_told (S : W.Stopped) {c n b s j : Nat} (h : Job W c n 2 b s) (hj : j < 16) : ∃ c' n', c' < 148 ∧ Job W c' n' 1 b j ∧ ∀ c2, ld c2 = ld c' → Job W c2 n' 1 b j := by
  have TN := W.told_lanes
  have h88 := job_low h (by decide)
  obtain ⟨K0, p0, s0, v0, b0, w0, i0, e0, x0, y1, y2, y3, y4, y5, y6, y7, y8, y9⟩ := job_tix TN h (by decide)
  have hbs : b < sumTo (rowsOf C (rows k)) 32 := by
    rw [y8]; exact Nat.div_lt_of_lt_mul y6
  obtain ⟨u, iu, -, hg⟩ := posted_gate h
  -- the counter of the slice's half, and the slice's ticket
  have ho : 28 + 4 * (j / 8) = 28 ∨ 28 + 4 * (j / 8) = 32 := by omega
  obtain ⟨_, _, a, _, _, v, i', p, x, -, -, -, X, hc, -, hx⟩ := hg _ ho
  have hin : 28 + 4 * (j / 8) ∈ ctrL := by rcases ho with h | h <;> rw [h] <;> decide
  have hE : a ∈ W.drawn (28 + 4 * (j / 8)) := mem_drawn.2 ⟨_, _, _, _, X, hc⟩
  have hr : W.rank (28 + 4 * (j / 8)) a = x % 2 ^ 32 := by rw [tix_num TN X, hc]
  obtain ⟨a', k1, k2⟩ : ∃ a' ∈ W.drawn (28 + 4 * (j / 8)), W.rank (28 + 4 * (j / 8)) a' = 8 * b + j % 8 := by
    classical
    obtain ⟨a', k1, k2⟩ := (counted (W := W) hin).card_surj W.ha (k := 8 * b + j % 8) (by have := rank_lt hE; omega)
    exact ⟨a', k1, by unfold rank; convert k2⟩
  obtain ⟨t, i, q, x', Y, hq⟩ := mem_drawn.1 k1
  have hx' : x' % 2 ^ 32 = 8 * b + j % 8 := by rw [tix_num TN Y, hq, k2]
  have hq9 : ∃ K s v b, (K, q, s, v, b) ∈ draws ∧ s ≤ 1310 ∧ (s = 1310 ↔ q = 1309) := by
    have hl := Y.low
    simp only [drawL, List.mem_cons, List.not_mem_nil, or_false] at hl
    have hf := (draw_flat _ (.head _)).2.2.2 _ (W.set.cta t)
    rcases hl with rfl | rfl | rfl | rfl
    · exact ⟨_, _, _, _, .head _, by decide, by decide⟩
    · exact ⟨_, _, _, _, .tail _ (.head _), by decide, by decide⟩
    · exfalso; unfold ctr at hq; simp at hq; omega
    · exfalso; unfold ctr at hq; simp at hq; omega
  obtain ⟨K, s1, v1, b1, z1, z2, z3⟩ := hq9
  have hct := W.set.cta t
  have hw := draw_who Y.lt Y.past (by rw [Y.pc]; exact Y.low)
  have hld : ld t.1 = t.1.val := by have := hw.2; unfold rk at this; unfold ld; omega
  have hsl : slice s1 t.1 (8 * b + j % 8) = j := by
    have h8 : wd s1 = 8 := by unfold wd; rw [ite_eq_left z2]
    have h9 : ctr t.1 q = 28 + 4 * ((t.1.val / 2 + oth s1) % 2) := by
      have := (draw_flat _ z1).2.2.2 _ hct
      rw [this, ite_eq_left z2]
    rw [hq] at h9
    unfold slice; rw [h8]; omega
  have all : ∀ c2, ld c2 = t.1.val → ∃ n, Job W c2 n 1 b j := fun c2 h2 => by
    obtain ⟨n, h3⟩ := drawn_told S z1 z2 Y (by rw [hx']; omega) h2
    rw [hx', hsl, show (8 * b + j % 8) / 8 = b by omega] at h3
    exact ⟨n, h3⟩
  obtain ⟨n', h1⟩ := all t.1 hld
  refine ⟨t.1, n', hct, h1, fun c2 h2 => ?_⟩
  obtain ⟨n2, h3⟩ := all c2 (h2.trans hld)
  obtain ⟨-, rfl⟩ := job_once h1 h3 (by decide)
  exact h3
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.won_told
#print axioms Lachesis.MegaMoe.World.drawn_told
#print axioms Lachesis.MegaMoe.World.first_told
