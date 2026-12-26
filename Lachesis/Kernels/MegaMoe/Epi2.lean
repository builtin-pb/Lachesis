import Kernels.MegaMoe.Epi

/-! # What the lanes of the epilogue do in one task

All were told one kind of task; whoever is behind a barrier has heard of what each lane of the half did before it. -/

namespace Lachesis.MegaMoe.Epi
open Lachesis.MegaMoe
open Front Flow Warp Exec World Exec.Ring

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

theorem cntL_cons {K : Nat} {L : List Nat} {st : Nat → State} (h : K ∉ L) : ∀ i, cntL (K :: L) st i = cnt st K i + cntL L st i
  | 0 => rfl
  | i + 1 => by
    rw [cntL_step, cntL_step, cntL_cons h i, cnt]
    by_cases h1 : (st i).pc = K
    · rw [ite_eq_left (show (st i).pc ∈ K :: L by rw [h1]; exact .head _), ite_eq_left h1, ite_eq_right (h1 ▸ h)]; omega
    · by_cases h2 : (st i).pc ∈ L
      · rw [ite_eq_left (List.mem_cons_of_mem _ h2), ite_eq_right h1, ite_eq_left h2]; omega
      · rw [ite_eq_right (by rw [List.mem_cons]; exact fun h => h.elim h1 h2), ite_eq_right h1, ite_eq_right h2]; omega
theorem cntL_nil {st : Nat → State} (i : Nat) : cntL [] st i = 0 := cntL_zero fun _ _ h => by cases h

/-- The lines of the epilogue's two kinds of task, and the first. -/
def path1 : List (Nat × Nat) := [(2960, 2980), (2985, 4899)]
def path2 : List (Nat × Nat) := [(4924, 4947), (4952, 5391)]
theorem ways : domOk 2959 path1 = true ∧ domOk 2959 path2 = true ∧ domOk 4924 [(4925, 4947), (4952, 5391)] = true ∧ predT 4924 = [2959] ∧ (cutOf 4924).isSome ∧ headOf 2959 ≤ 2920 := by decide +kernel
/-- The waits for a task count the tasks, and barrier 2 those behind. -/
theorem tasksT : ∀ q < len, potOk (tab [(0, 248, 0), (1170, 1177, 0), (1184, 1189, 0), (2731, 2738, 0), (2739, 2919, 0), (2919, 4904, 1), (4904, 4924, 0), (4924, 5394, 1), (5394, 5395, 0)]) [(2918, 1), (4903, -1), (5393, -1), (5406, -1), (5419, -1)] q = true := tab_ok (by decide +kernel)
/-- The lines that a lane of the epilogue may have come through before it stands at one of a task. -/
def ere : List (Nat × Nat) := early ++ [(2910, 5430)]
theorem ere_ok : (ere.all fun (a, b) => (List.range (b - a)).all fun j => Nat.beq (a + j) 0 || (match cutOf (a + j) with | some _ => predT (a + j) | none => [a + j - 1]).all (within ere)) = true := by decide +kernel
theorem closed_all {R : List (Nat × Nat)} (ok : (R.all fun (a, b) => (List.range (b - a)).all fun j => Nat.beq (a + j) 0 || (match cutOf (a + j) with | some _ => predT (a + j) | none => [a + j - 1]).all (within R)) = true) (hR : R.all (fun x => Nat.ble x.2 len) = true) {t : Thread k} :
    ∀ {i : Nat}, i ≤ (W.runs t).length → within R (W.pc t i) = true → ∀ m ≤ i, within R (W.pc t m) = true := by
  intro i
  induction i with
  | zero => intro _ h m hm; obtain rfl : m = 0 := by omega
            exact h
  | succ i ih =>
    intro hi h m hm
    rcases Nat.lt_or_eq_of_le hm with hm | rfl
    · refine ih (by omega) ?_ m (by omega)
      obtain ⟨⟨a, b⟩, h1, h2⟩ := List.any_eq_true.1 h
      simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h2
      have h3 := List.all_eq_true.1 (List.all_eq_true.1 ok _ h1) (W.pc t (i + 1) - a) (List.mem_range.2 (by omega))
      rw [show a + (W.pc t (i + 1) - a) = W.pc t (i + 1) by omega, Bool.or_eq_true, beq_dec, decide_eq_true_eq] at h3
      have hl : W.pc t (i + 1) < len := by
        have := List.all_eq_true.1 hR _ h1
        rw [ble_dec, decide_eq_true_eq] at this; omega
      have hc := (W.way t).came (by omega) hl
      rcases h3 with h3 | h3
      · have := hc.1; change 0 < W.pc t (i + 1) at this; omega
      · exact List.all_eq_true.1 h3 _ hc.2
    · exact h
theorem seg_ere {q : Nat} {a : Int} (h : tab segT q = some a) : within ere q = true := by
  have := seg_in h
  exact List.any_eq_true.2 ⟨(2910, 5430), by decide, by
    have h1 : tab segT q = some a := h
    have : 2910 ≤ q := by
      by_contra hc
      have : ((List.range 10).all fun j => (tab segT (2900 + j)).isNone) = true := by decide
      have := List.all_eq_true.1 this (q - 2900) (List.mem_range.2 (by omega))
      rw [show 2900 + (q - 2900) = q by omega, h] at this; cases this
    simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; omega⟩

/-- Barrier 1 of a lane of the epilogue: once before its first task, once after its last. -/
theorem lastT1 : ∀ q < len, potOk (tab [(0, 248, 0), (1170, 1177, 0), (1184, 1189, 0), (2731, 2738, 0), (2739, 2759, 0), (2759, 5431, 1)]) [(364, 1), (577, 1), (2758, 1), (5430, 1)] q = true := tab_ok (by decide +kernel)

/-- At a line of a task the farewell is ahead. -/
theorem not_last {t : Thread k} {i : Nat} {a : Int} (hi : i ≤ (W.runs t).length) (h : tab segT (W.pc t i) = some a) : cnt (W.st t) 5430 i = 0 ∧ cntL (barLs 1) (W.st t) i = 1 := by
  have h1 := closed_all ere_ok (by decide) hi (seg_ere h)
  have e0 : cnt (W.st t) 5430 i = 0 := by
    have : cntL [5430] (W.st t) i = 0 := cntL_zero fun m hm hx => by
      have := h1 m hm.le; rw [show W.pc t m = 5430 from List.mem_singleton.1 hx] at this; revert this; decide
    rwa [cntL_cons (by simp), cntL_nil] at this
  refine ⟨e0, ?_⟩
  have hr := seg_in h
  have h2 := (W.way t).pot lastT1 hi (a := 1) (seg_len h) (by
    have h3 := seg_ere h
    change tab _ (W.pc t i) = _
    have : 2910 ≤ W.pc t i := by
      by_contra hc
      have : ((List.range 10).all fun j => (tab segT (2900 + j)).isNone) = true := by decide
      have := List.all_eq_true.1 this (W.pc t i - 2900) (List.mem_range.2 (by omega))
      rw [show 2900 + (W.pc t i - 2900) = W.pc t i by omega, h] at this; cases this
    simp only [tab, ble_dec, blt_dec, show ¬ W.pc t i < 248 by omega, show ¬ W.pc t i < 1177 by omega, show ¬ W.pc t i < 1189 by omega, show ¬ W.pc t i < 2738 by omega, show ¬ W.pc t i < 2759 by omega, show 2759 ≤ W.pc t i by omega, show W.pc t i < 5431 by omega, decide_true, decide_false, Bool.and_false, Bool.and_true, Bool.cond_false, Bool.cond_true])
  simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h2
  change cntL [364, 577, 2758, 5430] _ _ = 1
  rw [cntL_cons (by decide), cntL_cons (by decide), cntL_cons (by decide), cntL_cons (by decide), cntL_nil]
  omega

/-- **Whoever is behind the last barrier but one has all that the epilogue did in its tasks behind it.** -/
theorem all_over {t u : Thread k} {e1 e2 : W.E} {i1 j1 i2 j2 : Nat} {y1 y2 : Ev Loc} {a1 : Int} (e1h : W.H.ev e1 = .own u (u, i1) j1 y1) (e2h : W.H.ev e2 = .own t (t, i2) j2 y2) (hc : u.1.val = t.1.val) (h1 : 8 ≤ wp t ∧ wp t < 16) (h2 : 8 ≤ wp u ∧ wp u < 16)
    (ha1 : tab segT (W.pc u i1) = some a1) (hn : cnt (W.st t) 5430 i2 = 1) (c1 : W.H.tcgen05 e1 = false) (c2 : W.H.tcgen05 e2 = false) : W.H.BasePath e1 e2 := by
  have il : ∀ {t : Thread k} {e : W.E} {i j y}, W.H.ev e = .own t (t, i) j y → i < (W.runs t).length := fun h => by
    obtain ⟨i', n, rc, g1, g2, -⟩ := own_pos h; cases g1; exact (List.getElem?_eq_some_iff.1 g2).1
  have hw : ∀ {w : Nat}, 8 ≤ w ∧ w < 16 → w ∈ barW (1 : Fin 16).val := fun h => by
    change _ ∈ [0, 1, 2, 3, 8, 9, 10, 11, 12, 13, 14, 15]; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  obtain ⟨j, g1, g2, g3, -⟩ := (W.way t).last_visit hn
  have g2 : W.pc t j = 5430 := g2
  refine bar_cross (b := 1) e1h e2h hc (hw h2) (hw h1) (fun hx => ?_) ?_ c1 c2
  · have h3 : ∀ p ∈ barLs 1, tab segT p = none := by decide
    rw [h3 _ hx] at ha1; cases ha1
  · change cntL (barLs 1) _ _ < cntL (barLs 1) _ _
    rw [(not_last (il e1h).le ha1).2]
    have h2 := (W.way t).pot lastT1 (i := j) (by have := il e2h; omega) (a := 1) (by change W.pc t j < len; rw [g2]; decide) (by change tab _ (W.pc t j) = _; rw [g2]; decide)
    simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h2
    have h3 : cntL (barLs 1) (W.st t) j = 1 := by
      change cntL [364, 577, 2758, 5430] _ _ = 1
      rw [cntL_cons (by decide), cntL_cons (by decide), cntL_cons (by decide), cntL_cons (by decide), cntL_nil]; omega
    have h4 := cntL_mono (L := barLs 1) (st := W.st t) (show j + 1 ≤ i2 from g1)
    rw [cntL_step, h3, ite_eq_left (show (W.st t j).pc ∈ barLs 1 by rw [show (W.st t j).pc = 5430 from g2]; decide)] at h4; omega

/-- A lane of the epilogue in a task has waited for one task more than its block's warps have put behind them. -/
theorem task_no {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (h : 2919 ≤ W.pc t i ∧ W.pc t i < 4904 ∨ 4924 ≤ W.pc t i ∧ W.pc t i < 5394) : cnt (W.st t) 2918 i = cntL (barLs 2) (W.st t) i + 1 := by
  have h2 := (W.way t).pot tasksT hi (a := 1) (by change W.pc t i < len; unfold len; omega) (by
    change tab _ (W.pc t i) = _
    rcases h with h | h
    · simp only [tab, ble_dec, blt_dec, show ¬ W.pc t i < 248 by omega, show ¬ W.pc t i < 1177 by omega, show ¬ W.pc t i < 1189 by omega, show ¬ W.pc t i < 2738 by omega, show ¬ W.pc t i < 2919 by omega, show 2919 ≤ W.pc t i by omega, show W.pc t i < 4904 by omega, decide_true, decide_false, Bool.and_false, Bool.and_true, Bool.cond_false, Bool.cond_true]
    · simp only [tab, ble_dec, blt_dec, show ¬ W.pc t i < 248 by omega, show ¬ W.pc t i < 1177 by omega, show ¬ W.pc t i < 1189 by omega, show ¬ W.pc t i < 2738 by omega, show ¬ W.pc t i < 2919 by omega, show ¬ W.pc t i < 4904 by omega, show ¬ W.pc t i < 4924 by omega, show 4924 ≤ W.pc t i by omega, show W.pc t i < 5394 by omega, decide_true, decide_false, Bool.and_false, Bool.and_true, Bool.cond_false, Bool.cond_true])
  simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h2
  change _ = cntL [4903, 5393, 5406, 5419] _ _ + 1
  rw [cntL_cons (by decide), cntL_cons (by decide), cntL_cons (by decide), cntL_cons (by decide), cntL_nil]
  omega

/-- The number that says a task's kind to a lane, and what path it has taken by it. -/
theorem kind_of {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hw : 8 ≤ wp t ∧ wp t < 16) (h : within path1 (W.pc t i) = true ∨ within path2 (W.pc t i) = true) :
    ∃ (w : W.E), W.SlotW t.1 (cntL (barLs 2) (W.st t) i) 0 w ∧ W.H.wv w = .num (W.ρ t i 23460) ∧ (within path1 (W.pc t i) = true → (W.ρ t i 23460) &&& 4294967293 = 1) ∧ (within path2 (W.pc t i) = true → (W.ρ t i 23460) &&& 4294967293 ≠ 1) := by
  have T := W.way t
  obtain ⟨o1, o2, -, o4, o5, o6⟩ := ways
  obtain ⟨-, -, -, b1, b2, -⟩ := stops
  -- the branch by the kind
  obtain ⟨j, hj, hK, hs, hz⟩ : ∃ j < i, W.pc t j = 2959 ∧ (∀ m, j < m → m ≤ i → within [(2960, 4899), (4924, 5391)] (W.pc t m) = true) ∧ ((within path1 (W.pc t i) = true → W.pc t (j + 1) ≠ 4924) ∧ (within path2 (W.pc t i) = true → W.pc t (j + 1) ≠ 2960)) := by
    have sub : ∀ q, (within path1 q = true → within [(2960, 4899), (4924, 5391)] q = true ∧ q ≠ 4924) ∧ (within path2 q = true → within [(2960, 4899), (4924, 5391)] q = true ∧ q ≠ 2960 ∧ within path1 q = false) := fun q => by
      simp only [path1, path2, within, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    rcases h with h | h
    · obtain ⟨j, h1, h2, h3⟩ := T.since_dom o1 hi.le h (T.pc_lt hi)
      exact ⟨j, h1, h2, fun m a b => ((sub _).1 (h3 m a b)).1, fun _ => ((sub _).1 (h3 (j + 1) (by omega) h1)).2, fun h' => by rw [((sub _).2 h').2.2] at h; cases h⟩
    · obtain ⟨j, h1, h2, h3⟩ := T.since_dom o2 hi.le h (T.pc_lt hi)
      exact ⟨j, h1, h2, fun m a b => ((sub _).2 (h3 m a b)).1, fun h' => (by rw [((sub _).2 h).2.2] at h'; cases h'), fun _ => ((sub _).2 (h3 (j + 1) (by omega) h1)).2.1⟩
  have hjl : j < (W.runs t).length := by omega
  have hb := took_br hjl hK b1 b2
  -- the load
  obtain ⟨c1, c2, c3, c4⟩ := T.at_ (q := 2920) hjl.le hK (by decide) o6 (by decide)
  generalize hm : j - (2959 - 2920) = m at c2 c3 c4
  have c2 : W.pc t m = 2920 := c2
  have hpm : W.Past t (m + 1) := hp.mono (by omega)
  obtain ⟨hcon, n, n1, n2⟩ := info (p := 2920) (x := 0) (m := 1) (a := 140448) (by decide) c3 (hpm m (Nat.lt_succ_self m)) (hpm.mono (Nat.le_succ m)) c2
  obtain ⟨w, y, dj, w1, w2, w3, w4⟩ := n2 0 (by decide)
  have hlp : (lp t).K = 2918 := by
    unfold lp lpOf; 
    have hx : ∀ x < 8, Nat.beq (wp t) x = false := fun x h => by rw [Bool.eq_false_iff]; intro h1; have := Nat.eq_of_beq_eq_true h1; omega
    rw [hx 4 (by decide), hx 5 (by decide), hx 6 (by decide)]; rfl
  have e1 : W.ρ t (m + 1) (ans 2920 0) = y := by
    have := T.gave c3 (k := 0) (r := dj) (by rw [show (W.st t m).pc = 2920 from c2]; exact w3) (by decide)
    rw [show (W.st t m).pc = 2920 from c2, w4] at this; exact this
  have e2 : W.ρ t j 23460 = y := by
    rw [← e1]
    have := T.still' (q := 2921) hjl.le hK (by decide) (o6.trans (by decide)) (by decide) (t := .var (ans 2920 0)) (by decide)
    rw [show j - (2959 - 2921) = m + 1 by omega] at this; exact this
  have e3 : W.ρ t i 23460 = y := by
    rw [← e2]
    exact T.hold_ans (K := 2920) (k := 0) (by decide) (by decide) hj.le hi.le fun q h1 h2 h3 => by
      rcases Nat.lt_or_eq_of_le h1 with h1 | rfl
      · have := hs q h1 h2.le; rw [show W.pc t q = 2920 from h3] at this; revert this; decide
      · rw [show (W.st t j).pc = 2959 from hK] at h3; cases h3
  have hpi : 2919 ≤ W.pc t i ∧ W.pc t i < 4904 ∨ 4924 ≤ W.pc t i ∧ W.pc t i < 5394 := by
    simp only [path1, path2, within, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h; omega
  have e4 : n = cntL (barLs 2) (W.st t) i := by
    have f1 := task_no hi.le hpi
    have f2 : World.rnd W t m = cnt (W.st t) 2918 m := by unfold World.rnd; rw [hlp]
    have f3 := task_no (t := t) (i := m) c3.le (.inl (by rw [c2]; decide))
    have f4 : cnt (W.st t) 2918 i = cnt (W.st t) 2918 m := cnt_same (by omega) fun q h1 h2 h3 => by
      by_cases h5 : q ≤ j
      · obtain ⟨g1, g2, -, -⟩ := T.at_ (q := 2920) hjl.le hK (by decide) o6 (by decide)
        have := (T.stretch (i := j) (p := 2959) hjl.le hK (by decide)).2 (j - q) (by have : headOf 2959 ≤ 2920 := o6; omega)
        rw [show j - (j - q) = q by omega, show (W.st t q).pc = 2918 from h3] at this; omega
      · have := hs q (by omega) h2.le; rw [show W.pc t q = 2918 from h3] at this; revert this; decide
    omega
  subst e4
  refine ⟨w, w1, by rw [w2, e3], fun h' => ?_, fun h' => ?_⟩
  · have := hb.2 (hz.1 h')
    simp only [Term.eval, op_ne, op_and, e2] at this
    rw [e3]; revert this; split
    · intro h; cases h
    · rename_i h; intro _
      have : (y &&& 4294967293) < 2 ^ 32 := lt_of_le_of_lt Nat.and_le_right (by decide)
      simp only [ne_eq, not_not] at h; omega
  · have := hb.1 (hz.2 h')
    simp only [Term.eval, op_ne, op_and, e2] at this
    rw [e3]; intro h; apply this; rw [h]; decide

/-- **In one task all lanes of the epilogue go one way.** -/
theorem one_way {t u : Thread k} {i i' : Nat} (hc : u.1.val = t.1.val) (h1 : 8 ≤ wp t ∧ wp t < 16) (h2 : 8 ≤ wp u ∧ wp u < 16) (hi : i < (W.runs t).length) (hi' : i' < (W.runs u).length) (hp : W.Past t i) (hp' : W.Past u i')
    (h : cntL (barLs 2) (W.st t) i = cntL (barLs 2) (W.st u) i') (ha : within path1 (W.pc t i) = true) (hb : within path2 (W.pc u i') = true) : False := by
  obtain ⟨w, a1, a2, a3, -⟩ := kind_of hi hp h1 (.inl ha)
  obtain ⟨w', b1, b2, -, b4⟩ := kind_of hi' hp' h2 (.inr hb)
  rw [← h, hc] at b1
  obtain rfl := slot_unique a1 b1
  rw [a2] at b2
  have := Val.num.inj b2
  exact b4 hb (this ▸ a3 ha)

/-- **Behind a barrier of the half**: each lane of the half has come to it in the same task. -/
theorem heard_in {t u : Thread k} {e : W.E} {i j : Nat} {y : Ev Loc} {a : Int} (he : W.H.ev e = .own t (t, i) j y) (hc : u.1.val = t.1.val) (hw : (wp t - 8) / 4 = (wp u - 8) / 4) (h1 : 8 ≤ wp t ∧ wp t < 16) (h2 : 8 ≤ wp u ∧ wp u < 16)
    (ha : tab segT (W.pc t i) = some a) (h0 : 0 < a) : ∃ i' < (W.runs u).length, W.Past u i' ∧ W.pc u i' ∈ wgLs ∧ tab segT (W.pc u i') = some (a - 1) ∧ cntL (barLs 2) (W.st u) i' = cntL (barLs 2) (W.st t) i ∧ cntL wgLs (W.st u) i' < cntL wgLs (W.st t) i := by
  have hil : i < (W.runs t).length := by obtain ⟨i', n, rc, g1, g2, -⟩ := own_pos he; cases g1; exact (List.getElem?_eq_some_iff.1 g2).1
  have hp := past_of he
  obtain ⟨s, g1, g2, g3, g4, g5⟩ := placed hil.le ha
  have hbe := wgb_eq hw h1 h2
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (show cntL wgLs (W.st t) i ≠ 0 by omega)
  obtain ⟨_, -, _, _, _, q, -, -, -, -, a3⟩ := bar_past (n := m) hil.le hp (wgb_in h1) (by rw [wgb_ls]; omega)
  obtain ⟨iu, _, au, f1, f2, f3, f4, f5, -, -⟩ := bar_heard a3 (Nat.lt_succ_self _) hc (by rw [hbe]; exact wgb_in h2)
  rw [wgb_ls] at f3 f4
  have hsome : ∀ p ∈ wgLs, (tab segT p).isSome := by decide
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (hsome _ f3)
  obtain ⟨s', c1, c2, c3, c4, -⟩ := placed (t := u) f1.le hb
  have hb0 := seg_in hb
  have hls := wgb_ls t
  -- the task is the same
  have k1 : cntL (barLs 2) (W.st u) iu ≤ cntL (barLs 2) (W.st t) i := by
    by_contra hn
    have := clock (b := 2) (b' := wgb t) hc.symm (late_two h2) (late_two h1) (by rw [hbe]; exact wgb_in h2) (wgb_in h1) f1.le hil.le f2 hp (by change cntL (barLs 2) _ _ < cntL (barLs 2) _ _; omega)
    rw [hls] at this; omega
  have k2 : cntL (barLs 2) (W.st t) i ≤ cntL (barLs 2) (W.st u) iu := by
    by_contra hn
    obtain ⟨n, hn'⟩ := Nat.exists_eq_succ_of_ne_zero (show cntL (barLs 2) (W.st t) i ≠ 0 by omega)
    obtain ⟨_, -, _, _, _, q', -, -, -, -, d3⟩ := bar_past (b := 2) (n := n) hil.le hp (late_two h1) (by change n < cntL (barLs 2) _ _; omega)
    obtain ⟨iv, _, _, l1, l2, l3, l4, -, -, -⟩ := bar_heard d3 (Nat.lt_succ_self _) hc (late_two h2)
    change W.pc u iv ∈ barLs 2 at l3
    change cntL (barLs 2) _ _ = _ at l4
    have m1 : iu ≤ iv := cntL_le (L := barLs 2) l3 (by omega)
    have m2 : iu ≠ iv := fun h => by
      rw [← h] at l3
      have : ∀ p ∈ barLs 2, p ∉ wgLs := by decide
      exact this _ l3 f3
    have m3 := cntL_mono (L := wgLs) (st := W.st u) (show iu + 1 ≤ iv by omega)
    rw [cntL_step, ite_eq_left (show (W.st u iu).pc ∈ wgLs from f3)] at m3
    have := clock (b := 2) (b' := wgb t) (t := t) (u := u) (i := s + 1) (i' := iv) hc (late_two h1) (late_two h2) (wgb_in h1) (by rw [hbe]; exact wgb_in h2) (by omega) l1.le (hp.mono g1) l2 (by change cntL (barLs 2) _ _ < cntL (barLs 2) _ _; omega)
    rw [hls] at this; omega
  have k := le_antisymm k1 k2
  have := same_pos hc hw h1 h2 hil.le f1.le hp f2 ha hb k.symm
  exact ⟨iu, f1, f2, f3, by rw [hb]; congr 1; omega, k, by omega⟩
end Lachesis.MegaMoe.Epi
#print axioms Lachesis.MegaMoe.Epi.one_way
#print axioms Lachesis.MegaMoe.Epi.heard_in
#print axioms Lachesis.MegaMoe.Epi.all_over
