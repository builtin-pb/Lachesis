import Kernels.MegaMoe.Places6

/-! # The tokens loader's wait for its task's rows -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat}

theorem la_ways : onceOk 1430 [1377] [(1378, 1431), (5873, 5924)] = true ∧ onceOk 1437 [1433] [(1434, 1438)] = true ∧ domOk 1379 [(1380, 1555)] = true ∧ domOk 1380 [(1381, 1555)] = true ∧ headOf 1437 ≤ 1430 := by decide +kernel
theorem la_tests : (line 1430 = (some (1088, true), .bra 1440) ∧ look (bankAt 1430) 1088 = some (.binary (.setp .eq 32 false) (.var 11132) (.lit 4))) ∧ (line 1432 = (some (1089, true), .bra 1445) ∧ look (bankAt 1432) 1089 = some (.binary (.setp .ne 32 false) (.var 11132) (.lit 1))) := by decide +kernel
theorem la_role : ((List.range' 1375 170).all fun p => (List.range 16).all fun w => (List.range 2).all fun r => !(roleAt p).testBit (2 * w + r) || Nat.beq w 4) = true := by decide +kernel
/-- The loader's rounds are all before the last barrier of its block's farewell. -/
theorem la_fore : ∀ q < len, potOk (tab [(0, 248, 0), (1170, 1174, 0), (1367, 1555, 0)]) [(1919, 1), (2346, 1), (2729, 1), (5403, 1), (5922, 1)] q = true := tab_ok (by decide +kernel)
def b88 : Term := .binary (.shr 32 false) (.binary (.mulHi 32 false) (.var 11140) (.lit 3123612579)) (.lit 6)
theorem line1437 : line 1437 = (none, .spin (.strong .acquire .gpu) (.sp .global) 4 1094 (.disp 1093 64 0) [(.setp .ne 32 false, 1095, [.reg 1094, .reg 1090])] 1095 true) ∧ rd (bankAt 1437) (.reg 1090) = some (.ternary (.madLo 32) b88 (.lit 240) (.lit 240)) ∧
    rd (bankAt 1437) (.disp 1093 64 0) = some (.disp (.binary (.add 64) (.binary (.add 64) (.var 1036) (.binary (.mulWide 32 false) (.binary (.sub 32) (.var 11140) (.binary (.mulLo 32) b88 (.lit 88))) (.lit 4))) (.lit 37632)) 64 0) := by decide +kernel
theorem b88_eval {ρ : Valuation} {b : Nat} (h : ρ 11140 = b) (hb : b ≤ 87) : b88.eval ρ = 0 := by
  have hx : b < 2 ^ 32 := by omega
  have e1 := magic (M := 3123612579) (s := 38) (d := 88) (a := b) (by decide) (by decide) (by decide) (by decide) hx
  simp only [b88, Term.eval, h, op_hi, op_shr _ _ _ (show 6 ≤ 32 by decide) (show 6 < 2 ^ 32 by decide)]
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt (show 3123612579 < 2 ^ 32 by decide), Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' hx (by decide))), Nat.div_div_eq_div_mul]; rw [show 2 ^ 32 * 2 ^ 6 = 2 ^ 38 by decide, e1]; omega

/-- A word of a task is one number. -/
theorem World.Told8.eq {c n x y y' : Nat} {u u' : Thread k} {iu iu' : Nat} (h : Told8 W c n x y u iu) (h' : Told8 W c n x y' u' iu') : y = y' := by
  obtain ⟨rfl, rfl⟩ := told_one h h'
  obtain ⟨-, -, -, -, -, -, h1⟩ := h
  obtain ⟨-, -, -, -, -, -, h2⟩ := h'
  rcases h1 with ⟨a, tm, b, c⟩ | ⟨a, b⟩ <;> rcases h2 with ⟨a', tm', b', c'⟩ | ⟨a', b'⟩
  · rw [b] at b'; cases b'; rw [c, c']
  · omega
  · omega
  · rw [b, b']
/-- A task has all its words. -/
theorem World.Told8.word {c n x y : Nat} {u : Thread k} {iu : Nat} (h : Told8 W c n x y u iu) {x' : Nat} (hx : x' < 8) : ∃ y', Told8 W c n x' y' u iu := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  rcases h7 with ⟨a, -⟩ | ⟨a, -⟩
  · exact ⟨_, h1, h2, h3, h4, h5, h6, .inl ⟨a, taskV[x'], List.getElem?_eq_getElem hx, rfl⟩⟩
  · exact ⟨0, h1, h2, h3, h4, h5, h6, .inr ⟨a, rfl⟩⟩

namespace World
theorem la_warp {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hr : 1375 ≤ W.pc t i ∧ W.pc t i < 1545) : wp t = 4 := by
  have h2 := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 la_role (W.pc t i) (by rw [List.mem_range'_1]; omega)) (wp t) (List.mem_range.2 (W.wp_lt t))) (rk t) (List.mem_range.2 (rk_lt t))
  rw [role hi hp (by omega)] at h2; simpa using h2
theorem la_lp {t : Thread k} (h : wp t = 4) : lp t = laL := by unfold lp; rw [h]; rfl

/-- What a loader holds of its round's kind and block. -/
theorem la_word {t : Thread k} {i p x : Nat} (hx : (p, x) ∈ [(1379, 0), (1380, 4)]) (hi : i < (W.runs t).length) (hp : W.Past t i) (hr : 1381 ≤ W.pc t i ∧ W.pc t i < 1545) : ∃ n u iu, rnd W t i = n + 1 ∧ Told8 W t.1 n x (W.ρ t i (ans p 0)) u iu := by
  have T := W.way t
  have hw := la_warp hi hp (by omega)
  obtain ⟨m1, a1, x1, x2, x3, hd, r1, r2, r3⟩ : ∃ m1 a1, (p, x, m1, a1) ∈ infos ∧ 0 < m1 ∧ x < 8 ∧ domOk p [(p + 1, 1555)] = true ∧ 1379 ≤ p ∧ p ≤ 1380 ∧ ∃ dj, (Instr.dsts (line p).2)[0]? = some dj := by
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx
    rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨1, 121248, by decide, by decide, by decide, la_ways.2.2.1, by decide, by decide, _, rfl⟩
    · exact ⟨4, 121248, by decide, by decide, by decide, la_ways.2.2.2.1, by decide, by decide, _, rfl⟩
  obtain ⟨dj, hdj⟩ := r3
  obtain ⟨m, g1, g2, g3⟩ := T.since_dom hd hi.le (show within _ (W.pc t i) = true by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; omega) (T.pc_lt hi)
  have g2 : W.pc t m = p := g2
  have hin : ∀ q, m < q → q ≤ i → p < W.pc t q := fun q h1 h2 => by
    have := g3 q h1 h2
    simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at this
    exact this.1
  have hml : m < (W.runs t).length := by omega
  obtain ⟨n, y, u, iu, e1, e2, e3⟩ := read_task x1 hml (hp m g1) (hp.mono g1.le) g2 x2 hdj (by omega)
  refine ⟨n, u, iu, ?_, ?_⟩
  · rw [← e1]
    refine cnt_same g1.le fun q h1 h2 => ?_
    rw [la_lp hw]
    rcases Nat.lt_or_eq_of_le h1 with h1 | h1
    · have := hin q h1 h2.le; change W.pc t q ≠ 1377; omega
    · subst h1; change W.pc t m ≠ 1377; omega
  · have hpl : p < len := by unfold len; omega
    have : W.ρ t i (ans p 0) = y := by
      rw [T.hold_ans (K := p) (i := m + 1) (by decide) hpl g1 hi.le fun q h3 h4 h5 => by
        have := hin q h3 h4.le; change W.pc t q = p at h5; omega]
      rw [ans_is W hml (by unfold ans; omega) (by rw [g2]; unfold ans; omega), g2, Nat.sub_self, hdj, Option.bind_some, e2]; rfl
    rw [this]; exact e3

theorem la_before {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 1437) : Fore W t i := by
  have hw := la_warp hi hp (by omega)
  have := (W.way t).pot la_fore hi.le ((W.way t).pc_lt hi) (a := 0) (by rw [show (W.st t i).pc = 1437 from hpc]; decide)
  simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this
  have h0 : ∀ i, cnt (W.st t) 1919 i = 0 → cnt (W.st t) 2346 i = 0 → cnt (W.st t) 2729 i = 0 → cnt (W.st t) 5403 i = 0 → cnt (W.st t) 5922 i = 0 → cntL (barLs 9) (W.st t) i = 0 := by
    intro i
    induction i with
    | zero => intros; rfl
    | succ i ih =>
      intro a1 a2 a3 a4 a5
      simp only [cnt] at a1 a2 a3 a4 a5
      have n1 : (W.st t i).pc ∉ barLs 9 := by
        simp only [barLs, List.mem_cons, List.not_mem_nil, or_false, not_or]
        refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> simp [h] at a1 a2 a3 a4 a5
      simp only [cntL, n1, ite_false]
      exact ih (by omega) (by omega) (by omega) (by omega) (by omega)
  unfold Fore
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  exact ⟨h0 i (by omega) (by omega) (by omega) (by omega) (by omega), by rw [hpc]; decide⟩

/-- Where a loader waits for its task's rows: at the word of its block. -/
theorem la_adr {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 1437) {b : Nat} (hb : W.ρ t i 11140 = b) (h87 : b ≤ 87) : (W.st t i).val (env k d t) (.disp 1093 64 0) = some (bufA k + 37632 + 4 * b) := by
  obtain ⟨-, h64, -⟩ := buf_room W
  have hbu := buf hi.le hp (by omega) (by rw [hpc]; decide)
  have Nx := W.nx (List.getElem?_eq_getElem hi)
  have v1 := rd_ok Nx.win Nx.lt32 Nx.on.2 (a := .disp 1093 64 0) (by rw [show (W.st t i).pc = 1437 from hpc]; exact line1437.2.2)
  have e1 : (Term.disp (.binary (.add 64) (.binary (.add 64) (.var 1036) (.binary (.mulWide 32 false) (.binary (.sub 32) (.var 11140) (.binary (.mulLo 32) b88 (.lit 88))) (.lit 4))) (.lit 37632)) 64 0).eval (W.ρ t i) = bufA k + 37632 + 4 * b := by
    rw [show (0 : Int) = ((0 : Nat) : Int) from rfl, disp_eval]
    simp only [Term.eval, hb, hbu, op_mul]
    rw [b88_eval hb h87, op_sub _ _ _ (by omega), op_wide32, op_add, op_add]; omega
  rwa [e1] at v1
/-- **What the wait at line 1437 is**: at the word of the task's block, for 240. -/
theorem la_wait {t : Thread k} {i j : Nat} {q : W.E} {fp : List Loc} {sm : Strength Rd} {c : Cond} {v : Val} (hq : W.H.ev q = .own t (t, i) j (.acc ⟨fp, .read sm (.wait c) v⟩)) (hpc : W.pc t i = 1437) {b : Nat} (hb : W.ρ t i 11140 = b) (h87 : b ≤ 87) :
    fp = rowsW k b ∧ sm = .strong .acquire .gpu ∧ ∃ z, v = .num z ∧ z % 2 ^ 32 = 240 := by
  obtain ⟨i', n, rc, e, hr, -⟩ := own_pos hq
  cases e
  have hi := (List.getElem?_eq_some_iff.1 hr).1
  have hp := past_of hq
  obtain ⟨-, h64, h16⟩ := buf_room W
  have Nx := W.nx hr
  have v1 := la_adr hi hp hpc hb h87
  have v2 := rd_ok Nx.win Nx.lt32 Nx.on.2 (a := .reg 1090) (by rw [show (W.st t i).pc = 1437 from hpc]; exact line1437.2.1)
  have e2 : (Term.ternary (.madLo 32) b88 (.lit 240) (.lit 240)).eval (W.ρ t i) = 240 := by
    simp only [Term.eval]; rw [b88_eval hb h87]; decide
  rw [e2] at v2
  obtain ⟨f1, f2, -, z, f3, f4⟩ := spin_reg hq ((congrArg line hpc).trans line1437.1) (by decide) v2 v1 (by omega) (by omega) (by omega) (by decide)
  refine ⟨f1, f2, z, f3, ?_⟩
  rw [op_ne] at f4
  by_contra hc; rw [ite_eq_left (by omega)] at f4; cases f4

/-- The wait of a loader that has gone on is there. -/
theorem la_there {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t (i + 1)) (hpc : W.pc t i = 1437) {b : Nat} (hb : W.ρ t i 11140 = b) (h87 : b ≤ 87) : ∃ (q : W.E) (c : Cond) (u : Val), W.H.ev q = .own t (t, i) 1 (.acc ⟨rowsW k b, .read (.strong .acquire .gpu) (.wait c) u⟩) := by
  obtain ⟨-, h64, h16⟩ := buf_room W
  have hr := List.getElem?_eq_getElem hi
  have hva := la_adr hi (hp.mono (Nat.le_succ i)) hpc hb h87
  have hl : line (W.pc t i) = _ := (congrArg line hpc).trans line1437.1
  have hv := spin_valid hi hl (by omega) ⟨_, hva, by omega, by omega, by omega, by decide⟩
  have hby : (env k d t).bytes (.sp .global) 4 4 (bufA k + 37632 + 4 * b) = some (rowsW k b) := W.set.glBytes t (buf_room W).1 (by omega) (by omega) (by decide) (by omega)
  obtain ⟨told, pick, h⟩ := (W.nx hr).step_of hl hv
  simp only [Instr.step] at h
  replace h := bind_iff.1 h; obtain ⟨v', g1, h⟩ := h
  rw [hva] at g1; cases g1
  replace h := bind_iff.1 h; obtain ⟨l, g2, h⟩ := h
  rw [hby] at g2; cases g2
  replace h := bind_iff.1 h; obtain ⟨c, -, h⟩ := h
  replace h := bind_iff.1 h; obtain ⟨_, -, h⟩ := h
  obtain ⟨h5, -⟩ := Prod.mk.inj (Option.some.inj h)
  obtain ⟨e, hev⟩ := hp i (Nat.lt_succ_self i) ((own_of hr).2 (by rw [← h5]; rfl) : ownAt W.runs t i 1 0 = some (.acc ⟨rowsW k b, .read (.strong .acquire .gpu) (.wait c) (told.own 1)⟩))
  exact ⟨e, c, _, hev⟩

theorem cnt_up {st : Nat → State} {K i j : Nat} (h : i ≤ j) : cnt st K i ≤ cnt st K j := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (Nat.le_add_right _ _)
/-- A line passed between two visits. -/
theorem came_by {st : Nat → State} {K i : Nat} : ∀ {j}, cnt st K i < cnt st K j → ∃ m, i ≤ m ∧ m < j ∧ (st m).pc = K
  | 0, h => by simp [cnt] at h
  | j + 1, h => by
    by_cases hK : (st j).pc = K
    · by_cases hj : i ≤ j
      · exact ⟨j, hj, Nat.lt_succ_self j, hK⟩
      · have := cnt_up (st := st) (K := K) (show j + 1 ≤ i by omega); omega
    · simp only [cnt, hK, ite_false, Nat.add_zero] at h
      obtain ⟨m, h1, h2, h3⟩ := came_by h; exact ⟨m, h1, by omega, h3⟩

/-- **A loader that has gone on from a round of the first kind has waited in it for the block's rows.** -/
theorem la_waited {t : Thread k} (hw : wp t = 4) {i n : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hn : n + 2 ≤ rnd W t i) (hk : Posted W t.1 n 0 1) : ∃ m < i, W.pc t m = 1437 ∧ rnd W t m = n + 1 := by
  have T := W.way t
  have hK : (lp t).K = 1377 := by rw [la_lp hw]; rfl
  unfold rnd at hn ⊢
  rw [hK] at hn ⊢
  obtain ⟨j2, a1, a2, a3⟩ := T.nth (K := 1377) (n := n + 1) (i := i) (by omega)
  obtain ⟨j1, b1, b2, b3⟩ := T.nth (K := 1377) (n := n) (i := j2) (by omega)
  have a2 : W.pc t j2 = 1377 := a2
  have b2 : W.pc t j1 = 1377 := b2
  have hj2 : j2 < (W.runs t).length := by omega
  obtain ⟨m, c1, c2, c3⟩ := came_by (T.leaves la_ways.1 b1 hj2 (by rw [show (W.st t j1).pc = 1377 from b2]; simp) (by rw [show (W.st t j2).pc = 1377 from a2]; decide))
  have c3 : W.pc t m = 1430 := c3
  have hne : m ≠ j1 := by rintro rfl; omega
  have hcn : ∀ q, j1 < q → q ≤ j2 → cnt (W.st t) 1377 q = n + 1 := fun q h1 h2 => by
    have h3 := T.cnt_mono (K := 1377) (show j1 + 1 ≤ q from h1)
    have h4 := T.cnt_mono (K := 1377) h2
    simp only [cnt] at h3
    rw [ite_eq_left (show (W.st t j1).pc = 1377 from b2)] at h3; omega
  -- the kind is 1
  have hml : m < (W.runs t).length := by omega
  obtain ⟨n', u, iu, d1, d2⟩ := la_word (p := 1379) (x := 0) (by simp) hml (hp.mono (by omega)) (by omega)
  unfold rnd at d1
  rw [hK, hcn m (by omega) c2.le] at d1
  obtain rfl : n = n' := by omega
  obtain ⟨u', iu', hk⟩ := hk
  have d3 : W.ρ t m 11132 = 1 := d2.eq hk
  have e1 : W.pc t (m + 1) = 1431 := by
    by_contra h
    have := (took_br hml c3 la_tests.1.1 la_tests.1.2).1 h
    simp only [Term.eval, d3] at this; exact this (by decide)
  have e2 : W.pc t (m + 2) = 1432 := by
    rcases T.goes (i := m + 1) (by omega) with h | ⟨h, -⟩
    · exact (T.goes_len (i := m + 1 + 1) (by omega) h).elim
    · rw [show (W.st t (m + 1)).pc = 1431 from e1] at h
      exact List.mem_singleton.1 (show W.pc t (m + 2) ∈ [1432] from h)
  have hm2 : m + 2 < j2 := by
    rcases Nat.lt_trichotomy (m + 2) j2 with h | h | h
    · exact h
    · rw [h] at e2; omega
    · have : j2 = m + 1 := by omega
      rw [this] at a2; omega
  have e3 : W.ρ t (m + 2) 11132 = 1 := by
    rw [keep_ans W (j := m + 1) (by omega) (by decide) (by rw [e1]; decide), keep_ans W hml (by decide) (by rw [c3]; decide)]; exact d3
  have e4 : W.pc t (m + 3) = 1433 := by
    by_contra h
    have := (took_br (j := m + 2) (by omega) e2 la_tests.2.1 la_tests.2.2).1 h
    simp only [Term.eval, e3] at this; exact this (by decide)
  have hm3 : m + 3 < j2 := by
    rcases Nat.lt_or_eq_of_le (show m + 3 ≤ j2 from hm2) with h | h
    · exact h
    · rw [h] at e4; omega
  obtain ⟨m', f1, f2, f3⟩ := came_by (T.leaves la_ways.2.1 hm3 hj2 (by rw [show (W.st t (m + 3)).pc = 1433 from e4]; simp) (by rw [show (W.st t j2).pc = 1377 from a2]; decide))
  exact ⟨m', by omega, f3, hcn m' (by omega) f2.le⟩
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.la_waited
