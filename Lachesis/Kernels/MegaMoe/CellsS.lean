import Kernels.MegaMoe.CellsR
import Kernels.MegaMoe.LackR1
import Kernels.MegaMoe.Life

/-! # All work on the cells is over before they are freed -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat} {t u s : Thread k} {i i' j j' n n' c x y : Nat} {e e' f g q a i0 i1 : W.E}

theorem free_tab : tab [(0, 248, 0), (1170, 1177, 0), (1184, 1189, 0), (2731, 2738, 0), (2739, 2919, 0), (2919, 2941, 1), (2941, 5395, 0), (5395, 5431, 1)] 5399 = some 1 := by decide

namespace World
theorem cntL1' {K : Nat} {st : Nat → State} (i : Nat) : cntL [K] st i = cnt st K i := by rw [cntL_head (by simp), cntL_none, Nat.add_zero]
/-- What the matrix unit's task is for: not the end. -/
theorem mat_kind (TN : Totals W N) (hi : i < (W.runs t).length) (hp : W.Past t i) (h : W.pc t i ∈ matLs) (hn : W.rnd t i = n + 1) : ∃ kd, Posted W t.1 n 0 kd ∧ kd ≠ 0 := by
  have T := W.way t
  have h : 2077 ≤ W.pc t i ∧ W.pc t i < 2331 := (by decide : ∀ p ∈ matLs, 2077 ≤ p ∧ p < 2331) _ h
  have hin : within [(2077, 2331)] (W.st t i).pc = true := by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; exact h
  obtain ⟨j, hj, hK, hs⟩ := T.since_dom dom2076 hi.le hin (T.pc_lt hi)
  have hK : W.pc t j = 2076 := hK
  have hjl : j < (W.runs t).length := by omega
  have hpj : W.Past t (j + 1) := hp.mono hj
  obtain ⟨l1, l2, l3, l4⟩ := line2070
  have hpj' := hpj.mono (Nat.le_succ j)
  obtain ⟨b1, b2, b3, b4⟩ := ans_seen W hjl hK (q := 2068) l3 (by decide)
  obtain ⟨n0, y0, u0, iu0, f1, f2, f3⟩ := read_task (p := 2068) (x := 0) (m := 1) (a := 131744) (by decide) b1 (hpj' _ b2) (hpj'.mono b2.le) b3 (j := 0) (by decide) (dj := 1591) rfl (by decide)
  have hwp := l4 _ (W.wp_lt t) _ (rk_lt t) (hK ▸ role hjl (hpj.mono (Nat.le_succ j)) (by rw [hK]; decide))
  have hl : (lp t).K = 2066 := by unfold lp lpOf; rw [hwp.1, hwp.2]; rfl
  have hc := T.passed1 (i := j) (p := 2076) (q := 2070) (r := 1592) (u := 2331) hjl.le hK (by decide) (l3.trans (by decide)) (by decide) l1 l2 (by decide)
  simp only [Term.eval, op_eq] at hc
  have hy0 : W.ρ t j 16644 = y0 := by
    have := b4 0 (by decide)
    rw [show ans 2068 0 = 16644 from rfl] at this
    rw [this]; change ((W.st t (j - (2076 - 2068) + 1)).regs 1591).getD 0 = _
    rw [f2]; rfl
  have hne : y0 ≠ 0 := by rw [← hy0]; exact eq0_no hc
  have hrnd : W.rnd t i = W.rnd t j := by
    refine cnt_same hj.le fun m h1 h2 => ?_
    rw [hl]
    rcases Nat.eq_or_lt_of_le h1 with rfl | h3
    · rw [show (W.st t j).pc = 2076 from hK]; decide
    · intro h4
      have := hs m h3 h2.le
      rw [show (W.st t m).pc = 2066 from h4] at this; cases this
  have hr2 : W.rnd t j = W.rnd t (j - (2076 - 2068)) := by
    refine cnt_same (by omega) fun m g1 g2 => ?_
    obtain ⟨-, k2⟩ := T.stretch hjl.le hK (by decide)
    have k3 := k2 (j - m) (by have : headOf 2076 ≤ 2068 := l3; omega)
    rw [show j - (j - m) = m by omega] at k3
    rw [k3, hl]; omega
  obtain rfl : n0 = n := by omega
  exact ⟨y0, ⟨_, _, f3⟩, hne⟩

/-- **The free is of the round after the last task**: any round with work is before it. -/
theorem free_late (L : Lent W) (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 5399) {c' kd : Nat} (h : Posted W c' n 0 kd) (h0 : kd ≠ 0) (hc : ld c' = ld t.1) : wp t = 8 ∧ n + 1 < W.rnd t i := by
  obtain ⟨h1, -⟩ := free_lead hi hp hpc
  obtain ⟨E, j, h2, h3, -⟩ := heard_end (t := t) ⟨by omega, by omega⟩ hi.le hp (by
    have : ∀ r < 2, within (exitOf 8 r).2.2.2 5399 = true := by decide
    rw [hpc]; unfold exitS; rw [h1]; exact this _ (rk_lt t))
  refine ⟨h1, ?_⟩
  have h4 := L.late h3 h hc.symm
  have h5 : n ≠ E := by rintro rfl; exact h0 (post_pair h h3 hc)
  omega

/-- The freeing lane's waits for full accumulators. -/
theorem free_wait (TN : Totals W N) (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 5399) (hn : n + 1 < W.rnd t i) (hw : wp t = 8) : ∃ (jw : Nat) (q : W.E) (fp : List Loc) (sm : Strength Rd) (cd : Cond) (v : Val), jw < i ∧ W.pc t jw = 2940 ∧ W.rnd t jw = n + 1 ∧ W.H.ev q = .own t (t, jw) 1 (.acc ⟨fp, .read sm (.wait cd) v⟩) := by
  have T := W.way t
  have h1 := T.pot once2940 hi.le (T.pc_lt hi) (a := 1) (by rw [show (W.st t i).pc = 5399 from hpc]; exact free_tab)
  have hK := ep_K (t := t) (by omega)
  have h2 : (W.rnd t i : Int) = cnt (W.st t) 2940 i + 1 := by
    simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h1
    unfold rnd; rw [hK]; omega
  obtain ⟨jw, h3, h4, h5⟩ := cntL_nth (L := [2940]) (st := W.st t) (n := n) (i := i) (by rw [cntL1']; omega)
  have h4 : W.pc t jw = 2940 := List.mem_singleton.1 h4
  have h6 := T.pot once2940 (i := jw) (by omega) (T.pc_lt (by omega)) (a := 1) (by rw [show (W.st t jw).pc = 2940 from h4]; decide)
  rw [cntL1'] at h5
  obtain ⟨⟨x, ad, q, ph, b, p0, pos, hh, l1⟩, -⟩ := line2940
  obtain ⟨e, fp, cd, v, he⟩ := wait_at TN (show jw < _ by omega) (hp.mono h3) ((congrArg line h4).trans l1)
  refine ⟨jw, e, fp, _, cd, v, h3, h4, ?_, he⟩
  simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h6
  unfold rnd; rw [hK]; omega

theorem free_alloc {b : Access Loc Empty .thread} (h : W.H.ev f = .own t (t, i) j (.acc b)) {cs : List Loc} {v : Val} {n : Nat} (hb : b = ⟨cs, .rmw .weak (.dealloc n 0 16) none v⟩) : W.H.allocator f = true := by
  subst hb; simp [Exec.allocator, Exec.tcgen05, h, Exec.acc?, Op.mapR]

/-- **All of the matrix unit's work comes before the free.** -/
theorem prod_free (TN : Totals W N) (L : Lent W) {o0 : AsyncOp} (h0 : W.H.ev i0 = .own t (t, i) 0 (.issue o0)) (hc : o0.committed = true) (hm : W.pc t i ∈ matLs) (hn : W.rnd t i = n + 1) (he : W.H.issueOf e = some i0) (ho : W.H.obj e = false)
    {b : Access Loc Empty .thread} (hf : W.H.ev f = .own u (u, i') 2 (.acc b)) (hpc : W.pc u i' = 5399) (ha : W.H.allocator f = true) (hl : ld t.1 = ld u.1) : W.H.BaseCause e f := by
  obtain ⟨kd, k1, k2⟩ := mat_kind TN (in_runs h0) (past_of h0) hm hn
  obtain ⟨w8, h1⟩ := free_late L (in_runs hf) (past_of hf) hpc k1 k2 hl
  obtain ⟨jw, q, fp, sm, cd, v, h2, h3, h4, h5⟩ := free_wait TN (in_runs hf) (past_of hf) hpc h1 w8
  exact (prod_told h0 hc hm hn he ho h5 h3 h4 le_rfl rfl hl).path (to_alloc h5 hf h2 (by simp [Exec.tcgen05, h5]) ha)
end World
theorem onceBar : ∀ q < len, potOk (tab [(0, 248, 0), (1170, 1177, 0), (1184, 1189, 0), (2731, 2738, 0), (2739, 2919, 0), (2919, 4904, 1), (4904, 4924, 0), (4924, 5394, 1), (5394, 5395, 0), (5395, 5431, 1)]) [(2918, 1), (4903, -1), (5393, -1)] q = true := tab_ok (by decide +kernel)
theorem no5406 : ∀ q < len, potOk (tab [(0, 248, 0), (1170, 1177, 0), (1184, 1189, 0), (2731, 2738, 0), (2739, 5407, 0)]) [(5406, 1)] q = true := tab_ok (by decide +kernel)
theorem no5419 : ∀ q < len, potOk (tab [(0, 248, 0), (1170, 1177, 0), (1184, 1189, 0), (2731, 2738, 0), (2739, 5420, 0)]) [(5419, 1)] q = true := tab_ok (by decide +kernel)
theorem in_bar2 : ∀ w < 16, 8 ≤ w → w ∈ barW 2 := by intro w h1 h2; interval_cases w <;> simp [barW]
namespace World
/-- An arrival's event is there once its thread is past it. -/
theorem arrive_at (TN : Totals W N) (hi : i < (W.runs t).length) (hp : W.Past t (i + 1)) (h : W.pc t i ∈ backL) : ∃ a y, W.H.ev a = .own t (t, i) 0 (.acc y) ∧ W.H.tcgen05 a = false := by
  have hr := List.getElem?_eq_getElem hi
  have hl := (lines_back _ h).1
  split at hl
  · rename_i hln
    obtain ⟨told, pick, h4⟩ := (W.nx hr).took hln (W.fine_all TN hr (hp i (Nat.lt_succ_self i)))
    simp only [Instr.step] at h4
    replace h4 := bind_iff.1 h4; obtain ⟨_, -, h4⟩ := h4
    replace h4 := bind_iff.1 h4; obtain ⟨_, -, h4⟩ := h4
    replace h4 := bind_iff.1 h4; obtain ⟨_, -, h4⟩ := h4
    replace h4 := bind_iff.1 h4; obtain ⟨_, -, h4⟩ := h4
    replace h4 := bind_iff.1 h4; obtain ⟨_, -, h4⟩ := h4
    obtain ⟨a, ha⟩ := hp i (Nat.lt_succ_self i) ((own_of hr).2 (by rw [← (Prod.mk.inj (Option.some.inj h4)).1]; rfl) : ownAt W.runs t i 0 0 = some _)
    exact ⟨a, _, ha, by simp [Exec.tcgen05, ha]⟩
  · cases hl

/-- **All loads come before the free**: each lane gives the accumulator back, and comes to the block's barrier behind it, before the free's lane is past that. -/
theorem load_free (TN : Totals W N) (L : Lent W) {v : Val} (h : W.H.ev e = .unit i0 ⟨[.cell c x y], .read .weak (.feed .tmem) v⟩) (h0 : W.H.ev i0 = .own t (t, i) 0 (.issue .tcLd)) (hc : t.1.val = c) (hw : 8 ≤ wp t) (hpc : W.pc t i ∈ tcL) (hn : W.rnd t i = n + 1) {kd : Nat} (hk : Posted W c n 0 kd) (hk0 : kd ≠ 0)
    {b : Access Loc Empty .thread} (hf : W.H.ev f = .own u (u, i') 2 (.acc b)) (hpu : W.pc u i' = 5399) (ha : W.H.allocator f = true) (hu : u.1.val = c) : W.H.BaseCause e f := by
  have hiu := in_runs hf
  obtain ⟨w8, h1⟩ := free_late L hiu (past_of hf) hpu hk hk0 (by rw [hu])
  have pbar : ∀ {s : Thread k} {j : Nat} {z : Int}, 8 ≤ wp s → j < (W.runs s).length → tab [(0, 248, 0), (1170, 1177, 0), (1184, 1189, 0), (2731, 2738, 0), (2739, 2919, 0), (2919, 4904, 1), (4904, 4924, 0), (4924, 5394, 1), (5394, 5395, 0), (5395, 5431, 1)] (W.pc s j) = some z → (W.rnd s j : Int) = cnt (W.st s) 4903 j + cnt (W.st s) 5393 j + z := fun {s j z} h8 hj ht => by
    have := (W.way s).pot onceBar hj.le ((W.way s).pc_lt hj) ht
    simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this
    unfold rnd; rw [ep_K h8]; omega
  have two : ∀ {s : Thread k} {j : Nat}, cntL (barLs 2) (W.st s) j = cnt (W.st s) 4903 j + (cnt (W.st s) 5393 j + (cnt (W.st s) 5406 j + (cnt (W.st s) 5419 j + 0))) := fun {s j} => by
    rw [← cntL_none j, ← cntL_head (by decide), ← cntL_head (by decide), ← cntL_head (by decide), ← cntL_head (by decide)]; rfl
  have k1 := pbar (by omega) hiu (z := 1) (by rw [hpu]; decide)
  have k2 := two (s := u) (j := i')
  obtain ⟨m, hm⟩ : ∃ m, cntL (barLs 2) (W.st u) i' = m + 1 := ⟨cntL (barLs 2) (W.st u) i' - 1, by omega⟩
  obtain ⟨i2, g1, u0, v0, a0, q, g2, g3, g4⟩ := bar_back (b := 2) hf (in_bar2 _ (W.wp_lt u) (by omega)) hm
  obtain ⟨ib, v1, ab, f1, f2, f3, f4, f5, f6, f7⟩ := bar_heard g4 (show n < m + 1 by omega) (u := t) (by rw [hc, hu]) (in_bar2 _ (W.wp_lt t) hw)
  have f4 : cntL (barLs 2) (W.st t) ib = n := f4
  -- the arrival at the block's barrier is of the round
  have hpb : W.pc t ib = 4903 ∨ W.pc t ib = 5393 := by
    have h2 : W.pc t ib = 4903 ∨ W.pc t ib = 5393 ∨ W.pc t ib = 5406 ∨ W.pc t ib = 5419 := by simpa [barLs] using f3
    rcases h2 with h2 | h2 | h2
    · exact .inl h2
    · exact .inr h2
    · exfalso
      have k3 := pbar hw f1 (z := 1) (by rcases h2 with h2 | h2 <;> rw [h2] <;> decide)
      have k4 := two (s := t) (j := ib)
      obtain ⟨E, _, h3, h4, -⟩ := heard_end (t := t) ⟨by omega, by omega⟩ f1.le f2 (by
        have w16 := W.wp_lt t
        have key : ∀ w < 16, 8 ≤ w → ∀ r < 2, within (exitOf w r).2.2.2 5406 = true ∧ within (exitOf w r).2.2.2 5419 = true := by decide
        obtain ⟨k5, k6⟩ := key _ w16 hw _ (rk_lt t)
        unfold exitS
        rcases h2 with h2 | h2 <;> rw [h2]
        · exact k5
        · exact k6)
      rw [hc] at h4
      have h5 := L.late h4 hk rfl
      have h6 : n ≠ E := by rintro rfl; exact hk0 (post_pair hk h4 rfl)
      omega
  have k3 := pbar hw f1 (z := 1) (by rcases hpb with h2 | h2 <;> rw [h2] <;> decide)
  have k4 := two (s := t) (j := ib)
  have k5 : cnt (W.st t) 5406 ib = 0 ∧ cnt (W.st t) 5419 ib = 0 := by
    have h1 := (W.way t).pot no5406 f1.le ((W.way t).pc_lt f1) (a := 0) (by rcases hpb with h2 | h2 <;> rw [show (W.st t ib).pc = _ from h2] <;> decide)
    have h3 := (W.way t).pot no5419 f1.le ((W.way t).pc_lt f1) (a := 0) (by rcases hpb with h2 | h2 <;> rw [show (W.st t ib).pc = _ from h2] <;> decide)
    simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h1 h3
    omega
  have T := W.way t
  have k6 := T.pot onceBack f1.le (T.pc_lt f1) (a := 0) (by rcases hpb with h2 | h2 <;> rw [show (W.st t ib).pc = _ from h2] <;> decide)
  rw [ep_back hw f1.le] at k6
  obtain ⟨ia, r1, r2, r3⟩ := cntL_nth (L := backL) (st := W.st t) (n := n) (i := ib) (by omega)
  have k7 := T.pot onceBack (i := ia) (by omega) (T.pc_lt (by omega)) (back_fence _ r2).2.2.2.2
  rw [ep_back hw (by omega), r3] at k7
  obtain ⟨a, z, a1, a2⟩ := arrive_at TN (show ia < _ by omega) (f2.mono r1) r2
  obtain ⟨f0, r4, r5, r6⟩ := load_out TN h h0 hw hpc hn (show ia < _ by omega) (past_of a1) r2 (by omega)
  have r7 : W.H.BasePath f0 a := CausalPo.base ⟨po r5 a1 (.inl (by omega)), by simp [Exec.allocator, Exec.acc?, r5], .inr (.inl (by simp [Exec.tcBeforeFence, r5]))⟩
  have ca : W.H.tcgen05 ab = false := by simp [Exec.tcgen05, f5]
  have na : ¬W.H.IsRestrictedFence ab := by simp [Exec.IsRestrictedFence, f5]
  have nq : ¬W.H.IsRestrictedFence q := by simp [Exec.IsRestrictedFence, g3]
  exact (((r6.path r7).path (path a1 f5 (.inl r1) a2 ca)).path (f7.base na nq)).path (to_alloc g3 hf g1 (by simp [Exec.tcgen05, g3]) ha)
end World
end Lachesis.MegaMoe
