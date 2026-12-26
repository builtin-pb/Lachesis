import Kernels.MegaMoe.LackR10
import Kernels.MegaMoe.LackJ

/-! # Whom a wait for a letter lacks -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Exec.Ring

set_option maxRecDepth 100000

theorem leaves_ok : domOk 2700 [(2701, 2727)] = true ∧ ((cutOf 2700).isSome ∧ predT 2700 = [2678]) ∧ together 2678 = true ∧ predR 14 2727 = [2726] ∧ headOf 2729 ≤ 2727 ∧ headOf 2730 ≤ 2729 := by decide +kernel
theorem tells_ok : flatOn 2689 2 = true ∧ flatOn 2711 2 = true ∧ headOf 2689 ≤ 2684 ∧ headOf 2711 ≤ 2705 ∧ ([2712, 2713].all fun p => !(waitK (line p).2 || (line p).2.mask.isSome)) = true := by decide +kernel

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

namespace World
/-- As `all_pass`, with where the lane is then. -/
theorem all_passW (S : W.Stopped) {P : Thread k → Prop} (hP : ∀ {t u}, Mate t u → P t → P u) {K n : Nat} (hK : together K = true)
    (H : ∀ {t i}, P t → W.Stands t i → n ≤ cnt (W.st t) K i) (t : Thread k) (ht : P t) : ∃ F ≤ (W.runs t).length, W.Past t F ∧ n ≤ cnt (W.st t) K F ∧ (W.pc t F = len ∨ W.pc t F < len ∧ (waitK (line (W.pc t F)).2 || (line (W.pc t F)).2.mask.isSome) = true) := by
  rcases S.stands t with ⟨h1, h2⟩ | ⟨i, j, a, h⟩
  · obtain ⟨j, g1, g2, -⟩ := (W.way t).nth (left_by told_all_right h1 h2)
    exact ⟨_, le_rfl, h1, (H ht (.inr ⟨g1, h1.mono g1.le, g2⟩)).trans ((W.way t).cnt_mono g1.le), .inl h2⟩
  · by_cases hat : W.AtMeet t i a
    · obtain ⟨u, iu, ju, au, g1, g2, g3, g4⟩ := mate_halts S told_all_right _ h hat rfl
      exact ⟨i, h.lt.le, h.past, (H (hP g1 ht) (.inl ⟨_, _, g2, g3⟩)).trans (g4 K hK), .inr ⟨(W.way t).pc_lt h.lt, by rw [(h.met hat).1, Bool.or_true]⟩⟩
    · exact ⟨i, h.lt.le, h.past, H ht (.inl ⟨_, _, h, hat⟩), .inr ⟨(W.way t).pc_lt h.lt, by rw [(h.wait hat).1, Bool.true_or]⟩⟩

/-- **A lane of the scheduler behind the loop** has left it at the end of its last round. -/
theorem sched_left {v : Thread k} (hs : Sched v) {i : Nat} (hi : i < (W.runs v).length) (hp : W.Past v i) (h : W.pc v i = 2725 ∨ W.pc v i = 2729 ∨ W.pc v i = 5923) :
    ∃ J < i, W.pc v J = 2678 ∧ W.pc v (J + 1) = 2700 ∧ cnt (W.st v) 1270 J = cnt (W.st v) 1270 i := by
  have T := W.way v
  obtain ⟨l1, ⟨l2, l3⟩, -, l4, l5, l6⟩ := leaves_ok
  have key : ∀ i < (W.runs v).length, 2701 ≤ W.pc v i ∧ W.pc v i < 2727 → ∃ J < i, W.pc v J = 2678 ∧ W.pc v (J + 1) = 2700 ∧ cnt (W.st v) 1270 J = cnt (W.st v) 1270 i := fun i hi h => by
    obtain ⟨j, j1, j2, j3⟩ := T.since_dom l1 hi.le (within_one.2 h) (T.pc_lt hi)
    have j2 : W.pc v j = 2700 := j2
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := by
      cases j with
      | zero => exact absurd (T.pc0.symm.trans j2) (by decide)
      | succ j => exact ⟨j, rfl⟩
    have h1 := came_from W (show j < _ by omega) j2 (by decide) l2
    rw [l3, List.mem_singleton] at h1
    refine ⟨j, by omega, h1, j2, (cnt_same (by omega) fun m m1 m2 => ?_).symm⟩
    rcases Nat.lt_or_ge m (j + 2) with h2 | h2
    · rcases (show m = j ∨ m = j + 1 by omega) with rfl | rfl
      · rw [show (W.st v m).pc = 2678 from h1]; decide
      · rw [show (W.st v (j + 1)).pc = 2700 from j2]; decide
    · have := within_one.1 (j3 m (by omega) m2.le)
      omega
  have k29 : ∀ i < (W.runs v).length, W.Past v i → W.pc v i = 2729 → ∃ J < i, W.pc v J = 2678 ∧ W.pc v (J + 1) = 2700 ∧ cnt (W.st v) 1270 J = cnt (W.st v) 1270 i := fun i hi hp h => by
    obtain ⟨g1, g2⟩ := T.stretch hi.le h (by decide)
    have g3 : W.pc v (i - 2) = 2727 := g2 2 (by omega)
    have g4 : W.pc v (i - 1) = 2728 := g2 1 (by omega)
    obtain ⟨m, rfl⟩ : ∃ m, i = m + 3 := ⟨i - 3, by
      by_contra hn
      have : i - 2 = 0 := by omega
      rw [this] at g3; exact absurd (T.pc0.symm.trans g3) (by decide)⟩
    have g3 : W.pc v (m + 1) = 2727 := g3
    have g4 : W.pc v (m + 2) = 2728 := g4
    have h1 := from_role (t := v) (i := m) (by omega) (hp.mono (by omega)) (by rw [g3]; decide)
    rw [hs.1, hs.2, g3, l4, List.mem_singleton] at h1
    obtain ⟨J, j1, j2, j3, j4⟩ := key m (by omega) (by omega)
    refine ⟨J, by omega, j2, j3, j4.trans (cnt_same (by omega) fun q q1 q2 => ?_).symm⟩
    rcases (show q = m ∨ q = m + 1 ∨ q = m + 2 by omega) with rfl | rfl | rfl
    · rw [show (W.st v q).pc = 2726 from h1]; decide
    · rw [show (W.st v (m + 1)).pc = 2727 from g3]; decide
    · rw [show (W.st v (m + 2)).pc = 2728 from g4]; decide
  rcases h with h | h | h
  · exact key i hi (by omega)
  · exact k29 i hi hp h
  · obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := by
      cases i with
      | zero => exact absurd (T.pc0.symm.trans h) (by decide)
      | succ j => exact ⟨j, rfl⟩
    have h1 := from_role (t := v) (i := i) (by omega) hp (by rw [h]; decide)
    rw [hs.1, hs.2, h, ends_dom.2.1, List.mem_singleton] at h1
    obtain ⟨g1, g2⟩ := T.stretch (show i ≤ _ by omega) h1 (by decide)
    have g3 : W.pc v (i - 1) = 2729 := g2 1 (by omega)
    obtain ⟨J, j1, j2, j3, j4⟩ := k29 (i - 1) (by omega) (hp.mono (by omega)) g3
    refine ⟨J, by omega, j2, j3, j4.trans (cnt_same (by omega) fun q q1 q2 => ?_).symm⟩
    rcases (show q = i - 1 ∨ q = i by omega) with rfl | rfl
    · rw [show (W.st v (i - 1)).pc = 2729 from g3]; decide
    · rw [show (W.st v q).pc = 2730 from h1]; decide

/-- **The lines that fill a slot, done, have filled it.** -/
theorem fill_arr {u : Thread k} {i n c : Nat} (hi : i < (W.runs u).length) (hp : W.Past u (i + 1)) (hc : ld u.1 + ln u = c) (hn : cnt (W.st u) 1270 i = n + 1) :
    (fillA (W.pc u i) = true → ∃ a, (taskP W).arr ⟨true, c, n % 2⟩ (n / 2) 0 a) ∧ (fillS (W.pc u i) = true → ∃ a, (taskP W).arr ⟨true, c, n % 2⟩ (n / 2) (1 + half (W.pc u i)) a) := by
  have hd : W.Done u i := hp i (Nat.lt_succ_self i)
  have hpi := hp.mono (Nat.le_succ i)
  have hr := List.getElem?_eq_getElem hi
  have hv := valid_done (told_all_right W) hi hd
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨n', v, h1, h2⟩ := sc_arr hi h hpi hr hv
    obtain rfl : n' = n := by omega
    rw [hc] at h2
    obtain ⟨a, ha⟩ := hd ((own_of hr).2 (by rw [h2]; rfl) : ownAt W.runs u i 0 0 = some _)
    exact ⟨a, arr_fill.2 ⟨Nat.mod_lt _ (by decide), u, i, a, hpi, hi, hc, low_lane hi hpi (.inl h), by omega, .inl ⟨rfl, h, rfl⟩, ⟨0, _, ha⟩, .inl ⟨rfl, _, _, _, ha, ⟨_, _, rfl⟩, .inr rfl⟩⟩⟩
  · obtain ⟨n', ls, ys, v, h1, -, -, h2⟩ := sc_sig hi h hpi hr hv
    obtain rfl : n' = n := by omega
    rw [hc] at h2
    obtain ⟨a, i0, g1, g2⟩ := signal_there (n := 0) (m := (ls.zip ys).length) (x := .issue .elem) (l := mb c (205904 + 8 * (n' % 2))) (u := .mb 0 (-16)) (v := v) hr hd (by rw [h2]; rfl) (by
      rw [h2]
      simp only [List.getElem?_cons_zero, Option.bind_some]
      rw [List.getElem?_append_right (by rw [List.length_map]), List.length_map, Nat.sub_self]; rfl)
    exact ⟨a, arr_fill.2 ⟨Nat.mod_lt _ (by decide), u, i, i0, hpi, hi, hc, low_lane hi hpi (.inr h), by omega, .inr ⟨rfl, h, g1⟩, ⟨0, _, g1⟩, .inr ⟨v, by rw [ite_eq_right (by omega)]; exact g2⟩⟩⟩

variable (S : W.Stopped) (O : Past0 W)
include S O

/-- A warp waits for a letter: the scheduler has not posted it. -/
theorem no_letter {t : Thread k} {i n : Nat} (h : W.Real t i) (hc : Con t) (hp : W.pc t i = (lp t).K) (hn : rnd W t i = n) :
    ∃ u iu, W.Real u iu ∧ Sched u ∧ ld u.1 = ld t.1 ∧ (W.pc u iu = 1270 ∧ cnt (W.st u) 1270 iu ≤ n ∨ W.AtGate u iu n) := by
  by_contra hcon
  push Not at hcon
  have TN := W.told_lanes
  have h' := h
  obtain ⟨-, j, a, h, hno⟩ := h
  have hc148 := W.set.cta t
  have T := W.way t
  obtain ⟨-, -, rc, hr, hv, -⟩ := h.wait hno
  obtain ⟨u0, u1, h2⟩ := cons_wait h.lt hp h.past hr hv
  rw [hn] at h2
  obtain ⟨rfl, e, y, he⟩ := h.second hr h2
  rw [show (n / 2 % 2 == 1) = ((n / 2 + 1) % 2 == 0) by rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; omega] at h
  have h242 : 242 ≤ W.pc t i := (O (.inl ⟨_, _, h, by
    rw [show (n / 2 % 2 == 1) = ((n / 2 + 1) % 2 == 0) by rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; omega] at hno; exact hno⟩)).1
  -- it has freed the slots before
  have hA : cnt (W.st t) (lp t).A i = n := by
    have h1 := T.pot (lp1 t).hK h.lt.le (T.pc_lt h.lt) (by rw [show (W.st t i).pc = (lp t).K from hp]; exact (lp2 t).pK.2.2.2)
    have h2 := slot_freed (W := W) (x := 0) h.lt (by rw [hp]; exact con_all (P := fun w r => freedAt w r (lpOf w r).K 0) (by decide +kernel) W hc)
    omega
  rcases halt_task S (f := true) (n := n) (m := n / 2 + 1) (fun h => by cases h) h242 he h with ⟨m, h3, h4⟩ | h3
  · obtain rfl : m = n / 2 := by omega
    -- each lane of the scheduler has been at the end of round n
    have key : ∀ {v : Thread k} {iv : Nat}, (Sched v ∧ ld v.1 = ld t.1) → W.Stands v iv → n + 1 ≤ cnt (W.st v) 2678 iv := fun {v iv} hs hst => by
      obtain ⟨hs, hl⟩ := hs
      obtain ⟨o1, -, o3⟩ := O hst
      have V := W.way v
      have hpc : W.pc v iv = 1270 ∨ (W.pc v iv = 2674 ∨ W.pc v iv = 2677) ∨ W.pc v iv = 2725 ∨ W.pc v iv = 2729 ∨ W.pc v iv = 5923 := by
        rcases hst with ⟨j', a', g1, g2⟩ | ⟨-, -, g⟩
        · have h5 := List.all_eq_true.1 sched_waits _ (List.mem_range.2 (V.pc_lt g1.lt))
          have h6 := role g1.lt g1.past (by omega)
          rw [hs.1, hs.2] at h6
          rw [show (W.st v iv).pc = W.pc v iv from rfl, (g1.wait g2).1, show (roleAt (W.pc v iv)).testBit 14 = true from h6] at h5
          simp only [Bool.and_self, Bool.not_true, Bool.false_or, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Nat.beq_eq] at h5
          omega
        · omega
      have tb : ∀ {a : Int}, tab [(0, 248, 0), (1170, 1172, 0), (1184, 1188, 0), (1189, 1271, 0), (1271, 1367, 1), (2580, 2679, 1), (2679, 2731, 0)] (W.pc v iv) = some a → (cnt (W.st v) 1270 iv : Int) - cnt (W.st v) 2678 iv = a := fun {a} h7 => by
        have := V.pot ends_tab hst.lt.le (V.pc_lt hst.lt) h7
        simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this; omega
      rcases hpc with g | g | g
      · have hR : W.Real v iv := ⟨by rw [g]; decide, hst.resolve_right fun h => by rw [h.2.2] at g; cases g⟩
        have := (hcon v iv hR hs hl).1 g
        have := tb (a := 0) (by rw [g]; rfl)
        omega
      · have hR : W.Real v iv := ⟨by rcases g with g | g <;> rw [g] <;> decide, hst.resolve_right fun h => by rw [h.2.2] at g; omega⟩
        have h7 := tb (a := 1) (by rcases g with g | g <;> rw [g] <;> rfl)
        obtain ⟨m, hm⟩ : ∃ m, cnt (W.st v) 1270 iv = m + 1 := ⟨cnt (W.st v) 1270 iv - 1, by omega⟩
        have hg : W.AtGate v iv m := ⟨hs, g, hm⟩
        have h8 : m ≠ n := fun h => (hcon v iv hR hs hl).2 (h ▸ hg)
        have h9 : ¬m < n := fun hlt => by
          obtain ⟨y, hy⟩ := real_heard S h' hc (n := m) (by omega)
          rw [← hl] at hy
          exact gate_unposted S hR hg hy
        omega
      · obtain ⟨J, j1, j2, j3, j4⟩ := sched_left hs hst.lt hst.past g
        have h7 := V.pot ends_tab (show J ≤ _ by have := hst.lt; omega) (V.pc_lt (by have := hst.lt; omega)) (a := 1) (by rw [show (W.st v J).pc = 2678 from j2]; rfl)
        simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h7
        obtain ⟨m, hm⟩ : ∃ m, cnt (W.st v) 1270 J = m + 1 := ⟨cnt (W.st v) 1270 J - 1, by omega⟩
        have hJ : J < (W.runs v).length := j1.trans hst.lt
        have hv0 : ld v.1 = v.1.val := by have := hs.2; unfold rk at this; unfold ld; omega
        obtain ⟨y, hy⟩ := comes S hs hJ (hst.past.mono j1.le) j2 hm (c := ld v.1) (by rw [hv0]; exact hv0)
        have hy0 : y = 0 := by
          by_contra h0
          exact (sched_ways TN hs hJ (hst.past.mono j1) j2 hm (by unfold ld; omega) hy).1 h0 j3
        subst hy0
        have h9 : ¬m < n := fun hlt => by
          obtain ⟨y, h0, hy'⟩ := heard_task hc h.lt.le h.past (r := m) (by omega)
          exact h0 (post_pair hy' hy (by rw [hl]; unfold ld; omega))
        have := visit_end j1 hst.lt.le j2 hm
        omega
    -- the lane that tells this block
    obtain ⟨u, u1, u2, u3⟩ := W.thread (ld t.1) 7 (t.1.val % 2) (by unfold ld; omega) (by decide) (by omega)
    have hsu : Sched u := ⟨u2, by unfold rk; rw [u1]; unfold ld; omega⟩
    have hlu : ld u.1 = ld t.1 := by rw [u1]; unfold ld; omega
    obtain ⟨F, f1, f2, f3, f4⟩ := all_passW S (P := fun v => Sched v ∧ ld v.1 = ld t.1) (fun h h' => ⟨⟨h.2.symm.trans h'.1.1, by have := h'.1.2; unfold rk at *; rwa [← h.1]⟩, by rw [← h.1]; exact h'.2⟩) leaves_ok.2.2.1 key u ⟨hsu, hlu⟩
    obtain ⟨J, j1, j2, -, j4⟩ := end_visit f1 f2 f3
    obtain ⟨t1, t2, t3, t4, t5⟩ := tells_ok
    have hF : ¬(2679 ≤ W.pc u F ∧ W.pc u F < 2692 ∨ 2700 ≤ W.pc u F ∧ W.pc u F < 2714) := by
      rcases f4 with h1 | ⟨h0, h1⟩
      · rw [h1]; decide
      · have h2 := List.all_eq_true.1 ends_wait.1 _ (List.mem_range.2 h0)
        rw [h1] at h2
        simp only [Bool.not_true, Bool.false_or, Bool.not_eq_true', Bool.or_eq_false_iff, Bool.and_eq_false_iff, ble_dec, blt_dec, decide_eq_false_iff_not] at h2
        have h3 : ∀ p ∈ [2712, 2713], W.pc u F ≠ p := fun p hp' h3 => by
          have := List.all_eq_true.1 t5 p hp'
          rw [← h3, h1] at this; cases this
        have := h3 2712 (by simp); have := h3 2713 (by simp)
        omega
    obtain ⟨iu, i1, i2, i3, -⟩ := goes_post TN u2 hsu.2 (by omega) j1 f1 f2 j2 j4 (by omega)
    have huc : ld u.1 + ln u = t.1.val := by rw [hlu, u3]; unfold ld; omega
    have hiul : iu < (W.runs u).length := by omega
    have U := W.way u
    -- its three lines
    obtain ⟨ia, ib, a1, a2, a3, b1, b2, b3⟩ : ∃ ia ib, ia < iu ∧ fillA (W.pc u ia) = true ∧ cnt (W.st u) 1270 ia = n + 1 ∧ ib < F ∧ (fillS (W.pc u ib) = true ∧ half (W.pc u ib) = 1) ∧ cnt (W.st u) 1270 ib = n + 1 := by
      have go : ∀ {p q : Nat}, W.pc u iu = p → headOf p ≤ q → q < p → p < len → 1270 < q → flatOn p 2 = true → (∀ x < 2, W.pc u F ≠ p + x) → W.pc u F ≠ p + 2 → fillA q = true → fillS (p + 2) = true → half (p + 2) = 1 → ∃ ia ib, ia < iu ∧ fillA (W.pc u ia) = true ∧ cnt (W.st u) 1270 ia = n + 1 ∧ ib < F ∧ (fillS (W.pc u ib) = true ∧ half (W.pc u ib) = 1) ∧ cnt (W.st u) 1270 ib = n + 1 := fun {p q} e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 => by
        obtain ⟨g1, g2⟩ := U.stretch hiul.le e1 e4
        have g3 := g2 (p - q) (by omega)
        obtain ⟨g4, g5⟩ := ahead (J := F) f1 e6 e1 i1.le e7
        have g6 := ahead (J := F) f1 (flat_le e6 (show 1 ≤ 2 by decide)) e1 i1.le fun x hx => e7 x (by omega)
        refine ⟨iu - (p - q), iu + 2, by omega, ?_, ?_, ?_, ?_, ?_⟩
        · rw [show W.pc u (iu - (p - q)) = q by rw [show W.pc u (iu - (p - q)) = p - (p - q) from g3]; omega]; exact e9
        · rw [← i3]
          refine (cnt_same (by omega) fun m m1 m2 => ?_).symm
          have := g2 (iu - m) (by omega)
          rw [show iu - (iu - m) = m by omega] at this
          rw [this]; omega
        · rcases Nat.lt_or_eq_of_le g4 with h | h
          · exact h
          · rw [h] at g5; exact absurd g5 e8
        · rw [g5]; exact ⟨e10, e11⟩
        · rw [← i3]
          refine cnt_same (by omega) fun m m1 m2 => ?_
          rcases (show m = iu ∨ m = iu + 1 by omega) with rfl | rfl
          · rw [show (W.st u m).pc = p from e1]; omega
          · rw [show (W.st u (iu + 1)).pc = p + 1 from g6.2]; omega
      rcases i2 with e1 | e1
      · exact go e1 t3 (by decide) (by decide) (by decide) t1 (fun x hx => by omega) (by omega) rfl rfl rfl
      · exact go e1 t4 (by decide) (by decide) (by decide) t2 (fun x hx => by omega) (by omega) rfl rfl rfl
    refine h4 fun p hp' => ?_
    have hp' : p < 3 := by simpa [taskP, Mode.slots] using hp'
    rcases (show p = 0 ∨ p = 1 ∨ p = 2 by omega) with rfl | rfl | rfl
    · exact (fill_arr (by omega) (f2.mono (by omega)) huc a3).1 a2
    · have h5 : fillS (W.pc u iu) = true ∧ half (W.pc u iu) = 0 := by rcases i2 with h | h <;> rw [h] <;> exact ⟨rfl, rfl⟩
      have := (fill_arr hiul (f2.mono i1) huc i3).2 h5.1
      rwa [h5.2] at this
    · have := (fill_arr (by omega) (f2.mono b1) huc b3).2 b2.1
      rwa [b2.2] at this
  · -- the lap itself: its last wait for a free slot has heard this lane
    obtain ⟨a1, ha1⟩ := h3 0 (by simp [taskP, Mode.slots])
    obtain ⟨-, v, iv, i0, b1, b2, b3, b4, b5, -, b7⟩ := arr_fill.1 ha1
    obtain ⟨jr, yr, hroot⟩ := b7.root
    obtain ⟨jq, q, x, c1, c2, c3, c4⟩ := sc_there hroot (n := n + 2) (by omega)
    have hw7 : wp v = 7 ∧ rk v = 0 := by
      have h1 := role (W := W) (i := jq) (by omega) (b1.mono c1.le) (by rw [c2]; decide)
      rw [c2] at h1
      exact (by decide +kernel : ∀ w < 16, ∀ r < 2, (roleAt 1270).testBit (2 * w + r) = true → w = 7 ∧ r = 0) _ (W.wp_lt v) _ (rk_lt v) h1
    have hvl : ld v.1 = v.1.val := by have := hw7.2; unfold rk at this; unfold ld; omega
    have hvt : ld t.1 = v.1.val := by rw [← b3, hvl]; have := hw7.2; unfold rk at this; unfold ld; omega
    have hq : (taskP W).wait ⟨false, v.1, n % 2⟩ (n / 2 + 1) q := wait_free.2 ⟨Nat.mod_lt _ (by decide), v, jq, n + 2, x, by omega, rfl, by omega, .inl c2, c3, by omega, by
      rw [c4, show (n + 2) % 2 = n % 2 by omega, show (n + 2) / 2 = n / 2 + 1 by omega]⟩
    obtain ⟨i', a', v', d1, d2, d3, d4, -⟩ := heard_free hq (Nat.lt_succ_self (n / 2)) hc hvt
    have d5 : i' ≤ i := by rcases h.last d4 with h | h <;> omega
    have d6 : i' < i := Nat.lt_of_le_of_ne d5 fun h => by
      rw [h, hp] at d2; exact absurd d2 (Nat.ne_of_lt (lp2 t).pA.2.1)
    have := T.cnt_mono (K := (lp t).A) (show i' + 1 ≤ i from d6)
    simp only [cnt] at this
    rw [ite_eq_left (show (W.st t i').pc = (lp t).A from d2)] at this
    omega
end World
end Lachesis.MegaMoe
