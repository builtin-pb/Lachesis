import Kernels.MegaMoeEightGpus.CellsR
import Kernels.MegaMoeEightGpus.BarX

/-! # All work on the cells is over before they are freed -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t u s : Thread k} {i i' j j' n n' c x y : Nat} {e e' f g q a i0 i1 : W.E}

private theorem cntL_cons {K : Nat} {L : List Nat} {st : Nat → State} (h : K ∉ L) : ∀ i, cntL (K :: L) st i = cnt st K i + cntL L st i
  | 0 => rfl
  | i + 1 => by
    have h1 := cntL_cons (st := st) h i
    by_cases h2 : (st i).pc = K
    · simp only [cntL, cnt, h1, h2, List.mem_cons, h, or_false, ite_true, ite_false]; omega
    · simp only [cntL, cnt, h1, h2, List.mem_cons, false_or, ite_false]; omega
private theorem cntL_nil {st : Nat → State} : ∀ i, cntL [] st i = 0
  | 0 => rfl
  | i + 1 => by simp [cntL, cntL_nil i]
private theorem cntL_one {K : Nat} {st : Nat → State} (i : Nat) : cntL [K] st i = cnt st K i := by rw [cntL_cons (by simp), cntL_nil, Nat.add_zero]
theorem at5767 : domOk 5767 [(5768, 5804)] = true ∧ (∀ p ∈ (match cutOf 5767 with | some _ => predT 5767 | none => [5767 - 1]), p = 3441) ∧ line 3441 = (some (2744, true), .bra 5767) ∧ look (bankAt 3441) 2744 = some (.binary (.setp .eq 32 false) (.var 27604) (.lit 0)) ∧ ans 3438 0 = 27604 := by decide +kernel
theorem free_tab : tab [(0, 286, 0), (1088, 1095, 0), (1102, 1107, 0), (3249, 3256, 0), (3257, 3437, 0), (3437, 3459, 1), (3459, 5767, 0), (5767, 5804, 1), (6492, 6502, 0)] 5771 = some 1 := by decide

namespace World
/-- **An epilogue's lane behind its loop has heard the end of the tasks**, in its last round. -/
theorem ep_end (hw : 8 ≤ wp t) (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (h : 5767 ≤ W.pc t i ∧ W.pc t i < 5804) : ∃ n, rnd W t i = n + 1 ∧ W.Posted t.1 n 0 0 := by
  have T := W.way t
  obtain ⟨e1, e2, e3, e4, e5⟩ := at5767
  have hl : W.pc t i < tlen := by unfold tlen; omega
  obtain ⟨j, hj, hj1, hs⟩ : ∃ j, j ≤ i ∧ W.pc t j = 5767 ∧ ∀ m, j ≤ m → m ≤ i → 5767 ≤ W.pc t m ∧ W.pc t m < 5804 := by
    by_cases h0 : W.pc t i = 5767
    · exact ⟨i, le_rfl, h0, fun m h1 h2 => by rw [show m = i by omega]; exact h⟩
    · obtain ⟨j, h1, h2, h3⟩ := T.since_dom e1 hi (win1.2 ⟨show 5768 ≤ W.pc t i by omega, h.2⟩) hl
      refine ⟨j, h1.le, h2, fun m h4 h5 => ?_⟩
      rcases Nat.lt_or_eq_of_le h4 with h6 | rfl
      · have := win1.1 (h3 m h6 h5); change 5768 ≤ W.pc t m ∧ _ at this; exact ⟨by omega, this.2⟩
      · rw [show W.pc t j = 5767 from h2]; decide
  obtain ⟨j, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by have := T.pc0; rcases j with _ | j <;> [(rw [show W.pc t 0 = _ from this] at hj1; have := (W.set.text t).cases; omega); rfl]⟩
  have hjl : j < (W.runs t).length := by omega
  obtain ⟨-, h1⟩ := T.came hjl (by rw [show (W.st t (j + 1)).pc = 5767 from hj1]; decide) (by rw [show (W.st t (j + 1)).pc = 5767 from hj1]; decide)
  rw [show (W.st t (j + 1)).pc = 5767 from hj1] at h1
  have h1 : W.pc t j = 3441 := e2 _ h1
  obtain ⟨n, h2, h3⟩ := word_seen (p := 3438) (x := 0) (m := 1) (a := 144544) (j := 0) (D := [(3439, 5763), (6492, 6502)]) (by decide) task_doms.2.1 (fun q h => by rw [win2] at h; unfold tlen; omega) (by decide) (by decide) (by decide) (by decide +kernel) (by rw [ep_K hw]; decide) hjl.le (hp.mono (by omega)) (win2.2 (.inl (by rw [h1]; decide))) (by decide)
  have h3 : W.Posted t.1 n 0 (W.ρ t j (ans 3438 0)) := h3
  rw [e5] at h3
  have h4 := (took_br hjl h1 e3 e4).1 (by rw [hj1]; decide)
  simp only [Term.eval, op_eq] at h4
  have h5 := posted_lt h3
  have h6 : W.ρ t j 27604 = 0 := by
    by_contra h0; exact h4 (ite_eq_right (by rw [Nat.mod_eq_of_lt h5]; exact h0))
  rw [h6] at h3
  refine ⟨n, ?_, h3⟩
  rw [← h2]
  refine cnt_idle (by omega) fun m g1 g2 => ?_
  rw [ep_K hw]; change W.pc t m ≠ _
  rcases Nat.lt_or_eq_of_le g1 with g3 | rfl
  · have := hs m g3 g2.le; omega
  · rw [h1]; decide

/-- What the matrix unit's task is for: not the end. -/
theorem mat_kind (TN : Sums W) (hi : i < (W.runs t).length) (hp : W.Past t i) (h : W.pc t i ∈ matLs) (hn : W.rnd t i = n + 1) : ∃ kd, W.Posted t.1 n 0 kd ∧ kd ≠ 0 := by
  obtain ⟨h1, h2⟩ := solo_role hi hp (List.mem_append_left _ h)
  obtain ⟨n', h3, -, -, -, h4, h5, -⟩ := mat_rows TN h1 h2 hi.le hp ((by decide : ∀ p ∈ matLs, 2110 ≤ p ∧ p < 2377) _ h)
  obtain rfl : n' = n := by omega
  exact ⟨_, h4, h5⟩

/-- **The free is of the round after the last task**: any round with work is before it. -/
theorem free_late (TN : Sums W) (L : Lent W) (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 5771) {c' kd : Nat} (h : W.Posted c' n 0 kd) (h0 : kd ≠ 0) (hc : ld c' = ld t.1) : wp t = 8 ∧ n + 1 < W.rnd t i := by
  have h1 := free_lead hi hp hpc
  obtain ⟨E, h2, h3⟩ := ep_end (by omega) hi.le hp (by rw [hpc]; decide)
  refine ⟨h1, ?_⟩
  have h4 := L.late h3 h h0 hc.symm
  omega

/-- The freeing lane's waits for full accumulators. -/
theorem free_wait (TN : Sums W) (NC : Counted W.X) (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 5771) (hn : n + 1 < W.rnd t i) (hw : wp t = 8) : ∃ (jw : Nat) (q : W.E) (fp : List Loc) (sm : Strength Rd) (cd : Cond) (v : Val), jw < i ∧ W.pc t jw = 3458 ∧ W.rnd t jw = n + 1 ∧ W.H.ev q = .own t (t, jw) 1 (.acc ⟨fp, .read sm (.wait cd) v⟩) := by
  have T := W.way t
  have h1 := T.pot once3458 hi.le (by rw [show (W.st t i).pc = 5771 from hpc]; decide) (a := 1) (by rw [show (W.st t i).pc = 5771 from hpc]; exact free_tab)
  have hK := ep_K (t := t) (by omega)
  have h2 : (W.rnd t i : Int) = cnt (W.st t) 3458 i + 1 := by
    simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h1
    unfold rnd; rw [hK]; omega
  obtain ⟨jw, h3, h4, h5⟩ := cntL_nth (L := [3458]) (st := W.st t) (n := n) (i := i) (by rw [cntL_one]; omega)
  have h4 : W.pc t jw = 3458 := List.mem_singleton.1 h4
  have h6 := T.pot once3458 (i := jw) (by omega) (by rw [show (W.st t jw).pc = 3458 from h4]; decide) (a := 1) (by rw [show (W.st t jw).pc = 3458 from h4]; decide)
  rw [cntL_one] at h5
  obtain ⟨⟨x, ad, q, ph, b, p0, pos, hh, l1⟩, -⟩ := line2940
  obtain ⟨e, fp, cd, v, he⟩ := wait_at TN NC (show jw < _ by omega) (hp.mono h3) ((congrArg line h4).trans l1)
  refine ⟨jw, e, fp, _, cd, v, h3, h4, ?_, he⟩
  simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h6
  unfold rnd; rw [hK]; omega

/-- **All of the matrix unit's work comes before the free.** -/
theorem prod_free (TN : Sums W) (NC : Counted W.X) (L : Lent W) {o0 : AsyncOp} (h0 : W.H.ev i0 = .own t (t, i) 0 (.issue o0)) (hc : o0.committed = true) (hm : W.pc t i ∈ matLs) (hn : W.rnd t i = n + 1) (he : W.H.issueOf e = some i0) (ho : W.H.obj e = false)
    {b : Access Loc Empty .thread} (hf : W.H.ev f = .own u (u, i') 2 (.acc b)) (hpc : W.pc u i' = 5771) (ha : W.H.allocator f = true) (hl : ld t.1 = ld u.1) : W.H.BaseCause e f := by
  obtain ⟨kd, k1, k2⟩ := mat_kind TN (in_runs h0) (past_of h0) hm hn
  obtain ⟨w8, h1⟩ := free_late TN L (in_runs hf) (past_of hf) hpc k1 k2 hl
  obtain ⟨jw, q, fp, sm, cd, v, h2, h3, h4, h5⟩ := free_wait TN NC (in_runs hf) (past_of hf) hpc h1 w8
  exact (prod_told TN h0 hc hm hn he ho h5 h3 h4 le_rfl rfl hl).path (to_alloc h5 hf h2 (by simp [Exec.tcgen05, h5]) ha)
end World
theorem onceBar : ∀ q < tlen, potOk (tab [(0, 286, 0), (1088, 1095, 0), (1102, 1107, 0), (3249, 3256, 0), (3257, 3437, 0), (3437, 5161, 1), (5161, 5189, 0), (5189, 5766, 1), (5766, 5767, 0), (5767, 5804, 1), (6492, 6497, 1), (6497, 6502, 1)]) [(3436, 1), (5160, -1), (5765, -1)] q = true := tab_ok (by decide +kernel)
theorem no5406 : ∀ q < tlen, potOk (tab [(0, 286, 0), (1088, 1095, 0), (1102, 1107, 0), (3249, 3256, 0), (3257, 5778, 0), (6492, 6502, 0)]) [(5777, 1)] q = true := tab_ok (by decide +kernel)
theorem no5419 : ∀ q < tlen, potOk (tab [(0, 286, 0), (1088, 1095, 0), (1102, 1107, 0), (3249, 3256, 0), (3257, 5788, 0), (6492, 6502, 0)]) [(5787, 1)] q = true := tab_ok (by decide +kernel)
theorem in_bar2 : ∀ w < 16, 8 ≤ w → w ∈ barW 2 := by intro w h1 h2; interval_cases w <;> simp [barW]
namespace World
/-- An arrival's event is there once its thread is past it. -/
theorem arrive_at (TN : Sums W) (NC : Counted W.X) (hi : i < (W.runs t).length) (hp : W.Past t (i + 1)) (h : W.pc t i ∈ backL) : ∃ a y, W.H.ev a = .own t (t, i) 0 (.acc y) ∧ W.H.tcgen05 a = false := by
  have hr := List.getElem?_eq_getElem hi
  have hl := (lines_back _ h).1
  split at hl
  · rename_i hln
    obtain ⟨told, pick, h4⟩ := (W.nx hr).took hln (W.fine_all TN NC hr (hp i (Nat.lt_succ_self i)))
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
theorem load_free (TN : Sums W) (NC : Counted W.X) (L : Lent W) {v : Val} (h : W.H.ev e = .unit i0 ⟨[k.own (.cell c x y)], .read .weak (.feed .tmem) v⟩) (h0 : W.H.ev i0 = .own t (t, i) 0 (.issue .tcLd)) (hc : t.1.val = c) (hw : 8 ≤ wp t) (hpc : W.pc t i ∈ tcL) (hn : W.rnd t i = n + 1) {kd : Nat} (hk : W.Posted c n 0 kd) (hk0 : kd ≠ 0)
    {b : Access Loc Empty .thread} (hf : W.H.ev f = .own u (u, i') 2 (.acc b)) (hpu : W.pc u i' = 5771) (ha : W.H.allocator f = true) (hu : u.1.val = c) : W.H.BaseCause e f := by
  have hiu := in_runs hf
  obtain ⟨w8, h1⟩ := free_late TN L hiu (past_of hf) hpu hk hk0 (by rw [hu])
  have pbar : ∀ {s : Thread k} {j : Nat} {z : Int}, 8 ≤ wp s → j < (W.runs s).length → W.pc s j < tlen → tab [(0, 286, 0), (1088, 1095, 0), (1102, 1107, 0), (3249, 3256, 0), (3257, 3437, 0), (3437, 5161, 1), (5161, 5189, 0), (5189, 5766, 1), (5766, 5767, 0), (5767, 5804, 1), (6492, 6497, 1), (6497, 6502, 1)] (W.pc s j) = some z → (W.rnd s j : Int) = cnt (W.st s) 5160 j + cnt (W.st s) 5765 j + z := fun {s j z} h8 hj hl ht => by
    have := (W.way s).pot onceBar hj.le hl ht
    simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this
    unfold rnd; rw [ep_K h8]; omega
  have two : ∀ {s : Thread k} {j : Nat}, cntL (barLs 2) (W.st s) j = cnt (W.st s) 5160 j + (cnt (W.st s) 5765 j + (cnt (W.st s) 5777 j + (cnt (W.st s) 5787 j + 0))) := fun {s j} => by
    rw [← cntL_nil (st := W.st s) j, ← cntL_cons (by decide), ← cntL_cons (by decide), ← cntL_cons (by decide), ← cntL_cons (by decide)]; rfl
  have k1 := pbar (by omega) hiu (by rw [hpu]; decide) (z := 1) (by rw [hpu]; decide)
  have k2 := two (s := u) (j := i')
  obtain ⟨m, hm⟩ : ∃ m, cntL (barLs 2) (W.st u) i' = m + 1 := ⟨cntL (barLs 2) (W.st u) i' - 1, by omega⟩
  obtain ⟨i2, g1, u0, v0, a0, q, g2, g3, g4⟩ := bar_back (b := 2) hf (in_bar2 _ (W.wp_lt u) (by omega)) hm
  obtain ⟨ib, v1, ab, f1, f2, f3, f4, f5, f6, f7⟩ := bar_heard g4 (show n < m + 1 by omega) (u := t) (by rw [hc, hu]) (in_bar2 _ (W.wp_lt t) hw)
  have f4 : cntL (barLs 2) (W.st t) ib = n := f4
  -- the arrival at the block's barrier is of the round
  have hpb : W.pc t ib = 5160 ∨ W.pc t ib = 5765 := by
    have h2 : W.pc t ib = 5160 ∨ W.pc t ib = 5765 ∨ W.pc t ib = 5777 ∨ W.pc t ib = 5787 := by simpa [barLs] using f3
    rcases h2 with h2 | h2 | h2
    · exact .inl h2
    · exact .inr h2
    · exfalso
      have k3 := pbar hw f1 (by rcases h2 with h2 | h2 <;> rw [h2] <;> decide) (z := 1) (by rcases h2 with h2 | h2 <;> rw [h2] <;> decide)
      have k4 := two (s := t) (j := ib)
      obtain ⟨E, h3, h4⟩ := ep_end hw f1.le f2 (by rcases h2 with h2 | h2 <;> rw [h2] <;> decide)
      rw [hc] at h4
      have h5 := L.late h4 hk hk0 rfl
      omega
  have k3 := pbar hw f1 (by rcases hpb with h2 | h2 <;> rw [h2] <;> decide) (z := 1) (by rcases hpb with h2 | h2 <;> rw [h2] <;> decide)
  have k4 := two (s := t) (j := ib)
  have hlb : (W.st t ib).pc < tlen := by rcases hpb with h2 | h2 <;> rw [show (W.st t ib).pc = _ from h2] <;> decide
  have k5 : cnt (W.st t) 5777 ib = 0 ∧ cnt (W.st t) 5787 ib = 0 := by
    have h1 := (W.way t).pot no5406 f1.le hlb (a := 0) (by rcases hpb with h2 | h2 <;> rw [show (W.st t ib).pc = _ from h2] <;> decide)
    have h3 := (W.way t).pot no5419 f1.le hlb (a := 0) (by rcases hpb with h2 | h2 <;> rw [show (W.st t ib).pc = _ from h2] <;> decide)
    simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h1 h3
    omega
  have T := W.way t
  have k6 := T.pot onceBack f1.le hlb (a := 0) (by rcases hpb with h2 | h2 <;> rw [show (W.st t ib).pc = _ from h2] <;> decide)
  rw [ep_back hw] at k6
  obtain ⟨ia, r1, r2, r3⟩ := cntL_nth (L := backL) (st := W.st t) (n := n) (i := ib) (by omega)
  have k7 := T.pot onceBack (i := ia) (by omega) (back_fence _ r2).2.2.2.1 (back_fence _ r2).2.2.2.2
  rw [ep_back hw, r3] at k7
  obtain ⟨a, z, a1, a2⟩ := arrive_at TN NC (show ia < _ by omega) (f2.mono r1) r2
  obtain ⟨f0, r4, r5, r6⟩ := load_out TN NC h h0 hw hpc hn (show ia < _ by omega) (past_of a1) r2 (by omega)
  have r7 : W.H.BasePath f0 a := CausalPo.base ⟨po r5 a1 (.inl (by omega)), by simp [Exec.allocator, Exec.acc?, r5], .inr (.inl (by simp [Exec.tcBeforeFence, r5]))⟩
  have ca : W.H.tcgen05 ab = false := by simp [Exec.tcgen05, f5]
  have na : ¬W.H.IsRestrictedFence ab := by simp [Exec.IsRestrictedFence, f5]
  have nq : ¬W.H.IsRestrictedFence q := by simp [Exec.IsRestrictedFence, g3]
  exact (((r6.path r7).path (path a1 f5 (.inl r1) a2 ca)).path (f7.base na nq)).path (to_alloc g3 hf g1 (by simp [Exec.tcgen05, g3]) ha)
end World
end Lachesis.MegaMoeEightGpus
