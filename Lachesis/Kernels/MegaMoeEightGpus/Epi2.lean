import Kernels.MegaMoeEightGpus.Epi
import Kernels.MegaMoeEightGpus.Pub
import Kernels.MegaMoeEightGpus.Heard
import Kernels.MegaMoeEightGpus.Full

/-! # What the lanes of the epilogue do in one task

All were told one kind of task; whoever is behind a barrier has heard of what each lane of the half did before it. -/

namespace Lachesis.MegaMoeEightGpus.Epi
open Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Exec.Ring

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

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

theorem ways : domOk 3477 path1 = true ∧ domOk 3477 path2 = true ∧ predT 5189 = [3477] ∧ headOf 3477 ≤ 3438 ∧ line 3477 = (some (2775, true), .bra 5189) ∧
    look (bankAt 3477) 2775 = some (.binary (.setp .ne 32 false) (.binary (.and 32) (.var 27604) (.lit 4294967293)) (.lit 1)) := by decide +kernel
/-- The waits for a task count the tasks, and barrier 2 those behind. -/
theorem tasksT : ∀ q < tlen, potOk (tab [(0, 286, 0), (1088, 1095, 0), (1102, 1107, 0), (3249, 3256, 0), (3257, 3437, 0), (3437, 5161, 1), (5161, 5189, 0), (5189, 5766, 1), (5766, 5767, 0), (6492, 6497, 1), (6497, 6502, 1)]) [(3436, 1), (5160, -1), (5765, -1), (5777, -1), (5787, -1)] q = true := tab_ok (by decide +kernel)
/-- The lines that a lane of the epilogue may have come through before it stands at one of a task. -/
def ere : List (Nat × Nat) := early ++ [(3428, 5803), (6492, 6502)]
theorem ere_ok : closedR ere = true := by decide +kernel
theorem seg_ere {q : Nat} {a : Int} (h : tab segT q = some a) : within ere q = true := by
  have := seg_in h
  exact List.any_eq_true.2 ⟨(3428, 5803), by decide, by simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; omega⟩

/-- Barrier 1 of a lane of the epilogue: once before its first task, once after its last. -/
theorem lastT1 : ∀ q < tlen, potOk (tab [(0, 286, 0), (1088, 1095, 0), (1102, 1107, 0), (3249, 3256, 0), (3257, 3279, 0), (3279, 5804, 1), (6492, 6502, 1)]) [(530, 1), (784, 1), (3278, 1), (5803, 1)] q = true := tab_ok (by decide +kernel)

/-- At a line of a task the farewell is ahead. -/
theorem not_last {t : Thread k} {i : Nat} {a : Int} (hi : i ≤ (W.runs t).length) (h : tab segT (W.pc t i) = some a) : cnt (W.st t) 5803 i = 0 ∧ cntL (barLs 1) (W.st t) i = 1 := by
  have h1 := closed_all ere_ok hi (seg_ere h)
  have e0 : cnt (W.st t) 5803 i = 0 := by
    have : cntL [5803] (W.st t) i = 0 := cntL_zero fun m hm hx => by
      have := h1 m hm.le; rw [show W.pc t m = 5803 from List.mem_singleton.1 hx] at this; revert this; decide +kernel
    rwa [cntL_cons (by simp), cntL_nil] at this
  refine ⟨e0, ?_⟩
  have hr := seg_in h
  have h2 := (W.way t).pot lastT1 hi (a := 1) (seg_len h) (by
    change tab _ (W.pc t i) = _
    simp only [tab, ble_dec, blt_dec, show ¬ W.pc t i < 286 by omega, show ¬ W.pc t i < 1095 by omega, show ¬ W.pc t i < 1107 by omega, show ¬ W.pc t i < 3256 by omega, show ¬ W.pc t i < 3279 by omega, show 3279 ≤ W.pc t i by omega, show W.pc t i < 5804 by omega, decide_true, decide_false, Bool.and_false, Bool.and_true, Bool.cond_false, Bool.cond_true])
  simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h2
  change cntL [530, 784, 3278, 5803] _ _ = 1
  rw [cntL_cons (by decide), cntL_cons (by decide), cntL_cons (by decide), cntL_cons (by decide), cntL_nil]
  omega

/-- **Whoever is behind the last barrier but one has all that the epilogue did in its tasks behind it.** -/
theorem all_over {t u : Thread k} {e1 e2 : W.E} {i1 j1 i2 j2 : Nat} {y1 y2 : Ev Loc} {a1 : Int} (e1h : W.H.ev e1 = .own u (u, i1) j1 y1) (e2h : W.H.ev e2 = .own t (t, i2) j2 y2) (hc : u.1.val = t.1.val) (h1 : 8 ≤ wp t ∧ wp t < 16) (h2 : 8 ≤ wp u ∧ wp u < 16)
    (ha1 : tab segT (W.pc u i1) = some a1) (hn : cnt (W.st t) 5803 i2 = 1) (c1 : W.H.tcgen05 e1 = false) (c2 : W.H.tcgen05 e2 = false) : W.H.BasePath e1 e2 := by
  have il : ∀ {t : Thread k} {e : W.E} {i j y}, W.H.ev e = .own t (t, i) j y → i < (W.runs t).length := fun h => by
    obtain ⟨i', n, rc, g1, g2, -⟩ := own_pos h; cases g1; exact (List.getElem?_eq_some_iff.1 g2).1
  have hw : ∀ {w : Nat}, 8 ≤ w ∧ w < 16 → w ∈ barW (1 : Fin 16).val := fun h => by
    change _ ∈ [0, 1, 2, 3, 8, 9, 10, 11, 12, 13, 14, 15]; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  obtain ⟨j, g1, g2, g3, -⟩ := (W.way t).last_visit hn
  have g2 : W.pc t j = 5803 := g2
  refine bar_cross (b := 1) e1h e2h hc (hw h2) (hw h1) (fun hx => ?_) ?_ c1 c2
  · have h3 : ∀ p ∈ barLs 1, tab segT p = none := by decide
    rw [h3 _ hx] at ha1; cases ha1
  · change cntL (barLs 1) _ _ < cntL (barLs 1) _ _
    rw [(not_last (il e1h).le ha1).2]
    have h2 := (W.way t).pot lastT1 (i := j) (by have := il e2h; omega) (a := 1) (by change W.pc t j < tlen; rw [g2]; decide) (by change tab _ (W.pc t j) = _; rw [g2]; decide)
    simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h2
    have h3 : cntL (barLs 1) (W.st t) j = 1 := by
      change cntL [530, 784, 3278, 5803] _ _ = 1
      rw [cntL_cons (by decide), cntL_cons (by decide), cntL_cons (by decide), cntL_cons (by decide), cntL_nil]; omega
    have h4 := cntL_mono (L := barLs 1) (st := W.st t) (show j + 1 ≤ i2 from g1)
    rw [cntL_step, h3, ite_eq_left (show (W.st t j).pc ∈ barLs 1 by rw [show (W.st t j).pc = 5803 from g2]; decide)] at h4; omega

/-- A lane of the epilogue in a task has waited for one task more than its block's warps have put behind them. -/
theorem task_no {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (h : 3437 ≤ W.pc t i ∧ W.pc t i < 5161 ∨ 5189 ≤ W.pc t i ∧ W.pc t i < 5766) : cnt (W.st t) 3436 i = cntL (barLs 2) (W.st t) i + 1 := by
  have h2 := (W.way t).pot tasksT hi (a := 1) (by change W.pc t i < tlen; unfold tlen; omega) (by
    change tab _ (W.pc t i) = _
    rcases h with h | h
    · simp only [tab, ble_dec, blt_dec, show ¬ W.pc t i < 286 by omega, show ¬ W.pc t i < 1095 by omega, show ¬ W.pc t i < 1107 by omega, show ¬ W.pc t i < 3256 by omega, show ¬ W.pc t i < 3437 by omega, show 3437 ≤ W.pc t i by omega, show W.pc t i < 5161 by omega, decide_true, decide_false, Bool.and_false, Bool.and_true, Bool.cond_false, Bool.cond_true]
    · simp only [tab, ble_dec, blt_dec, show ¬ W.pc t i < 286 by omega, show ¬ W.pc t i < 1095 by omega, show ¬ W.pc t i < 1107 by omega, show ¬ W.pc t i < 3256 by omega, show ¬ W.pc t i < 3437 by omega, show ¬ W.pc t i < 5161 by omega, show ¬ W.pc t i < 5189 by omega, show 5189 ≤ W.pc t i by omega, show W.pc t i < 5766 by omega, decide_true, decide_false, Bool.and_false, Bool.and_true, Bool.cond_false, Bool.cond_true])
  simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h2
  change _ = cntL [5160, 5765, 5777, 5787] _ _ + 1
  rw [cntL_cons (by decide), cntL_cons (by decide), cntL_cons (by decide), cntL_cons (by decide), cntL_nil]
  omega

/-- What a lane of the epilogue reads as a task's kind. -/
theorem kind_told {t : Thread k} (hw : 8 ≤ wp t) {i : Nat} (hi : i < (W.runs t).length) (hd : W.Done t i) (hp : W.Past t i) (hpc : W.pc t i = 3438) :
    ∃ n y u iu, cnt (W.st t) 3436 i = n + 1 ∧ (W.st t (i + 1)).regs 2742 = some y ∧ W.Told8 t.1 n 0 y u iu := by
  have h := read_task (p := 3438) (x := 0) (m := 1) (a := 144544) (by decide) hi hd hp hpc (j := 0) (dj := 2742) (by decide) rfl (by decide)
  have hA : (lp t).K = 3436 := (by decide : ∀ w < 16, 8 ≤ w → ∀ r < 2, (lpOf w r).K = 3436) _ (W.wp_lt t) hw _ (rk_lt t)
  rw [← hA]; exact h

/-- **The kind of a turn's task**, where a lane of the epilogue has just read it. -/
theorem kind_read {t : Thread k} (hw : 8 ≤ wp t) {j : Nat} (hj : j < (W.runs t).length) (hp : W.Past t j) (h : 3438 < W.pc t j ∧ headOf (W.pc t j) ≤ 3438) :
    ∃ n u iu, cnt (W.st t) 3436 j = n + 1 ∧ W.Told8 t.1 n 0 (W.ρ t j 27604) u iu := by
  obtain ⟨a1, a2, a3, a4⟩ := ans_seen W hj rfl h.2 h.1
  obtain ⟨n, y, u, iu, b1, b2, b3⟩ := kind_told hw a1 (hp _ a2) (hp.mono a2.le) a3
  have hy : W.ρ t j 27604 = y := by
    have := a4 0 (by decide)
    rw [show ans 3438 0 = 27604 from rfl, show (Instr.dsts (line 3438).2)[0]? = some 2742 by decide +kernel, Option.bind_some, b2] at this
    exact this
  refine ⟨n, u, iu, ?_, hy ▸ b3⟩
  rw [← b1]
  refine cnt_same a2.le fun m g1 g2 => ?_
  have k3 := ((W.way t).stretch hj.le rfl ((W.way t).pc_lt hj)).2 (j - m) (by change _ ≤ W.pc t j - headOf (W.pc t j); omega)
  rw [show j - (j - m) = m by omega] at k3
  rw [k3]; change W.pc t j - (j - m) ≠ _; omega

/-- A task's number is a word. -/
theorem _root_.Lachesis.MegaMoeEightGpus.World.told_lt {c n x y : Nat} {u : Thread k} {iu : Nat} (h : W.Told8 c n x y u iu) : y < 2 ^ 32 := by
  obtain ⟨-, -, -, -, -, -, _, _, -, -, h⟩ := h; rw [h]; exact Nat.mod_lt _ (by decide)
/-- A turn's task has one kind, and one of each of its words. -/
theorem _root_.Lachesis.MegaMoeEightGpus.World.told_same {c n x y y' : Nat} {u u' : Thread k} {iu iu' : Nat} (h : W.Told8 c n x y u iu) (h' : W.Told8 c n x y' u' iu') : y = y' := by
  obtain ⟨rfl, rfl⟩ := told_one h h'
  obtain ⟨-, -, -, -, -, -, T, tm, h1, h2, h3⟩ := h
  obtain ⟨-, -, -, -, -, -, T', tm', h1', h2', h3'⟩ := h'
  have key : ∀ a ∈ taskT8, ∀ b ∈ taskT8, a.1 = b.1 → a.2 = b.2 := by decide
  obtain rfl : T = T' := key _ h1 _ h1' rfl
  rw [h2] at h2'; cases h2'; rw [h3, h3']

/-- **The number that says a task's kind to a lane, and what path it has taken by it.** -/
theorem kind_of {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hw : 8 ≤ wp t ∧ wp t < 16) (h : within path1 (W.pc t i) = true ∨ within path2 (W.pc t i) = true) :
    ∃ u iu, W.Told8 t.1 (cntL (barLs 2) (W.st t) i) 0 (W.ρ t i 27604) u iu ∧ (within path1 (W.pc t i) = true → (W.ρ t i 27604) &&& 4294967293 = 1) ∧ (within path2 (W.pc t i) = true → (W.ρ t i 27604) &&& 4294967293 ≠ 1) := by
  have T := W.way t
  obtain ⟨o1, o2, -, o6, b1, b2⟩ := ways
  have hpt : W.pc t i < tlen := by rcases h with h | h <;> simp only [path1, path2, within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h <;> unfold tlen <;> omega
  -- the branch by the kind
  obtain ⟨j, hj, hK, hs, hz⟩ : ∃ j < i, W.pc t j = 3477 ∧ (∀ m, j < m → m ≤ i → within [(3478, 5156), (5189, 5763)] (W.pc t m) = true) ∧ ((within path1 (W.pc t i) = true → W.pc t (j + 1) ≠ 5189) ∧ (within path2 (W.pc t i) = true → W.pc t (j + 1) ≠ 3478)) := by
    have sub : ∀ q, (within path1 q = true → within [(3478, 5156), (5189, 5763)] q = true ∧ q ≠ 5189) ∧ (within path2 q = true → within [(3478, 5156), (5189, 5763)] q = true ∧ q ≠ 3478 ∧ within path1 q = false) := fun q => by
      simp only [path1, path2, within, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    rcases h with h | h
    · obtain ⟨j, h1, h2, h3⟩ := T.since_dom o1 hi.le h hpt
      exact ⟨j, h1, h2, fun m a b => ((sub _).1 (h3 m a b)).1, fun _ => ((sub _).1 (h3 (j + 1) (by omega) h1)).2, fun h' => by rw [((sub _).2 h').2.2] at h; cases h⟩
    · obtain ⟨j, h1, h2, h3⟩ := T.since_dom o2 hi.le h hpt
      exact ⟨j, h1, h2, fun m a b => ((sub _).2 (h3 m a b)).1, fun h' => (by rw [((sub _).2 h).2.2] at h'; cases h'), fun _ => ((sub _).2 (h3 (j + 1) (by omega) h1)).2.1⟩
  have hjl : j < (W.runs t).length := by omega
  have hb := took_br hjl hK b1 b2
  obtain ⟨n, u, iu, e1, e2⟩ := kind_read hw.1 hjl (hp.mono hj.le) (by rw [hK]; exact ⟨by decide, o6⟩)
  have e3 : W.ρ t i 27604 = W.ρ t j 27604 := T.hold_ans (K := 3438) (k := 0) (by decide) (by decide) hj.le hi.le fun q h1 h2 h3 => by
    rcases Nat.lt_or_eq_of_le h1 with h1 | rfl
    · have := hs q h1 h2.le; rw [show W.pc t q = 3438 from h3] at this; revert this; decide
    · rw [show (W.st t j).pc = 3477 from hK] at h3; cases h3
  have e4 : n = cntL (barLs 2) (W.st t) i := by
    have f1 := task_no hi.le (by simp only [path1, path2, within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h; omega)
    have f4 : cnt (W.st t) 3436 i = cnt (W.st t) 3436 j := cnt_same (by omega) fun q h1 h2 h3 => by
      rcases Nat.lt_or_eq_of_le h1 with h1 | rfl
      · have := hs q h1 h2.le; rw [show W.pc t q = 3436 from h3] at this; revert this; decide
      · rw [show (W.st t j).pc = 3477 from hK] at h3; cases h3
    omega
  subst e4
  have hlt := told_lt e2
  rw [e3]
  refine ⟨u, iu, e2, fun h' => ?_, fun h' => ?_⟩
  · have := hb.2 (hz.1 h')
    simp only [Term.eval, op_ne, op_and] at this
    revert this; split
    · intro h; cases h
    · rename_i h; intro _
      have : (W.ρ t j 27604 &&& 4294967293) < 2 ^ 32 := lt_of_le_of_lt Nat.and_le_right (by decide)
      simp only [ne_eq, not_not] at h; omega
  · have := hb.1 (hz.2 h')
    simp only [Term.eval, op_ne, op_and] at this
    intro h; apply this; rw [h]; decide

/-- **In one task all lanes of the epilogue go one way.** -/
theorem one_way {t u : Thread k} {i i' : Nat} (hc : u.1.val = t.1.val) (h1 : 8 ≤ wp t ∧ wp t < 16) (h2 : 8 ≤ wp u ∧ wp u < 16) (hi : i < (W.runs t).length) (hi' : i' < (W.runs u).length) (hp : W.Past t i) (hp' : W.Past u i')
    (h : cntL (barLs 2) (W.st t) i = cntL (barLs 2) (W.st u) i') (ha : within path1 (W.pc t i) = true) (hb : within path2 (W.pc u i') = true) : False := by
  obtain ⟨_, _, a1, a3, -⟩ := kind_of hi hp h1 (.inl ha)
  obtain ⟨_, _, b1, -, b4⟩ := kind_of hi' hp' h2 (.inr hb)
  rw [← h, hc] at b1
  exact b4 hb (told_same a1 b1 ▸ a3 ha)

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
end Lachesis.MegaMoeEightGpus.Epi
