import Kernels.MegaMoe.Parts

/-! # The blocks' farewell: the last meetings at the epilogue's own barrier

Threads of a block's warps 8 to 15 do the same rounds, as many as the scheduler tells of tasks, so they come to line 5406 for the same phase of barrier 2, and to line 5419 for the next. -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

theorem cntL_head {K : Nat} {L : List Nat} {st : Nat → State} (h : K ∉ L) : ∀ i, cntL (K :: L) st i = cnt st K i + cntL L st i
  | 0 => rfl
  | i + 1 => by
    simp only [cntL, cnt, cntL_head h i, List.mem_cons]
    by_cases h1 : (st i).pc = K
    · simp [h1, h]; omega
    · simp only [h1, false_or, ite_false]; omega
theorem cntL_none {st : Nat → State} : ∀ i, cntL [] st i = 0
  | 0 => rfl
  | i + 1 => by simp [cntL, cntL_none i]
theorem cntL2 {st : Nat → State} (i : Nat) : cntL (barLs 2) st i = cnt st 4903 i + (cnt st 5393 i + (cnt st 5406 i + (cnt st 5419 i + 0))) := by
  rw [← cntL_none i, ← cntL_head (by decide), ← cntL_head (by decide), ← cntL_head (by decide), ← cntL_head (by decide)]; rfl

theorem ep_rnd : ∀ q < len, potOk (tab [(0, 248, 0), (1170, 1177, 0), (1184, 1189, 0), (2731, 2738, 0), (2739, 2919, 0), (2919, 4904, 1), (4904, 4924, 0), (4924, 5394, 1), (5394, 5395, 0), (5395, 5431, 1)]) [(2918, 1), (4903, -1), (5393, -1)] q = true := tab_ok (by decide +kernel)
theorem ep_6 : ∀ q < len, potOk (tab [(0, 248, 0), (1170, 1177, 0), (1184, 1189, 0), (2731, 2738, 0), (2739, 5407, 0), (5407, 5431, 1)]) [(5406, 1)] q = true := tab_ok (by decide +kernel)
theorem ep_19 : ∀ q < len, potOk (tab [(0, 248, 0), (1170, 1177, 0), (1184, 1189, 0), (2731, 2738, 0), (2739, 5420, 0), (5420, 5431, 1)]) [(5419, 1)] q = true := tab_ok (by decide +kernel)
theorem ep_task : domOk 2924 [(2925, 5395)] = true := by decide +kernel
theorem ep_end : domOk 5395 [(5396, 5431)] = true := by decide +kernel
theorem ep_kind : line 2923 = (some (2288, true), .bra 5395) ∧ look (bankAt 2923) 2288 = some (.binary (.setp .eq 32 false) (.var 23460) (.lit 0)) ∧ predT 5395 = [2923] ∧ headOf 2924 ≤ 2920 ∧ headOf 2923 ≤ 2920 ∧ (cutOf 5395).isSome := by decide +kernel

namespace World
/-- The counts of a thread of the epilogue at a line of the tables. -/
theorem ep_counts {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (h : W.pc t i ∈ [4903, 5393, 5406, 5411, 5414, 5416, 5419]) :
    cnt (W.st t) 2918 i = cnt (W.st t) 4903 i + cnt (W.st t) 5393 i + 1 ∧ cnt (W.st t) 5406 i = (if W.pc t i ≤ 5406 then 0 else 1) ∧ cnt (W.st t) 5419 i = 0 := by
  have hl := (W.way t).pc_lt hi
  have k1 := fun {a} => (W.way t).pot ep_rnd hi.le (a := a) hl
  have k2 := fun {a} => (W.way t).pot ep_6 hi.le (a := a) hl
  have k3 := fun {a} => (W.way t).pot ep_19 hi.le (a := a) hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h <;> rw [h] <;> rw [show (W.st t i).pc = _ from h] at k1 k2 k3 <;> have k1 := k1 rfl <;> have k2 := k2 rfl <;> have k3 := k3 rfl <;>
    simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at k1 k2 k3 <;> refine ⟨by omega, by simp; omega, by omega⟩

/-- The kind of a round's task, where a thread of the epilogue has just read it. -/
theorem kind_read {t : Thread k} (hw : 8 ≤ wp t) {j : Nat} (hj : j < (W.runs t).length) (hp : W.Past t j) (h : W.pc t j = 2923 ∨ W.pc t j = 2924) :
    ∃ n u iu, cnt (W.st t) 2918 j = n + 1 ∧ Told8 W t.1 n 0 (W.ρ t j 23460) u iu ∧ W.ρ t j 23460 < 2 ^ 32 := by
  obtain ⟨-, -, -, h1, h2, -⟩ := ep_kind
  have hh : headOf (W.pc t j) ≤ 2920 := by rcases h with h | h <;> rw [h] <;> assumption
  obtain ⟨a1, a2, a3, a4⟩ := ans_seen W hj rfl hh (by omega)
  obtain ⟨n, y, u, iu, b1, b2, b3⟩ := read_task (p := 2920) (x := 0) (m := 1) (a := 140448) (by decide) a1 (hp _ a2) (hp.mono a2.le) a3 (j := 0) (by decide) rfl (by decide)
  have hK : (lp t).K = 2918 := by
    have h4 : Nat.beq (wp t) 4 = false := by rw [beq_dec]; exact decide_eq_false (by omega)
    have h5 : Nat.beq (wp t) 5 = false := by rw [beq_dec]; exact decide_eq_false (by omega)
    have h6 : Nat.beq (wp t) 6 = false := by rw [beq_dec]; exact decide_eq_false (by omega)
    simp only [lp, lpOf, h4, h5, h6, Bool.cond_false]; rfl
  have hy : W.ρ t j 23460 = y := by
    have := a4 0 (by decide)
    rw [show (ans 2920 0) = 23460 from rfl] at this
    rw [this]; change ((W.st t _).regs 2286).getD 0 = y; rw [b2]; rfl
  refine ⟨n, u, iu, ?_, hy ▸ b3, ?_⟩
  · unfold rnd at b1
    rw [← b1, hK]
    refine cnt_same a2.le fun m g1 g2 => ?_
    have k3 := ((W.way t).stretch hj.le rfl ((W.way t).pc_lt hj)).2 (j - m) (by change _ ≤ W.pc t j - headOf (W.pc t j); omega)
    rw [show j - (j - m) = m by omega] at k3
    rw [k3]; change W.pc t j - (j - m) ≠ _; omega
  · rw [hy]
    obtain ⟨-, -, -, -, -, -, ⟨-, tm, -, h⟩ | ⟨-, h⟩⟩ := b3
    · rw [h]; exact Nat.mod_lt _ (by decide)
    · rw [h]; decide

/-- A thread's meeting at barrier 2 in a round: the round's task is one. -/
theorem meet_task {t : Thread k} (hw : 8 ≤ wp t) {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : W.pc t i = 4903 ∨ W.pc t i = 5393) :
    ∃ y u iu, Told8 W t.1 (cntL (barLs 2) (W.st t) i) 0 y u iu ∧ y ≠ 0 := by
  have T := W.way t
  obtain ⟨j, hj, h1, h2⟩ := T.since_dom ep_task hi.le (by rcases h with h | h <;> rw [show (W.st t i).pc = _ from h] <;> rfl) (T.pc_lt hi)
  have hjl : j < (W.runs t).length := by omega
  obtain ⟨n, u, iu, a1, a2, a3⟩ := kind_read hw hjl (hp.mono hj.le) (.inr h1)
  obtain ⟨e1, e2, -, e4, -⟩ := ep_kind
  have c := passed_br (W := W) (q := 2923) hjl.le h1 (by decide) (e4.trans (by decide)) (by decide) e1 e2 (by decide) (by decide)
  obtain ⟨c1, c2, c3⟩ := ep_counts hi (by rcases h with h | h <;> rw [h] <;> decide)
  have hs : cnt (W.st t) 2918 i = cnt (W.st t) 2918 j := cnt_same hj.le fun m g1 g2 => by
    rcases Nat.eq_or_lt_of_le g1 with rfl | g1
    · rw [h1]; decide
    · intro g3; have := h2 m g1 g2.le; rw [g3] at this; cases this
  have hc : cntL (barLs 2) (W.st t) i = n := by rw [cntL2, c2, c3, ite_eq_left (by omega)]; omega
  refine ⟨_, u, iu, hc ▸ a2, fun h0 => ?_⟩
  simp only [Term.eval, op_eq, h0] at c; simp at c

/-- At one of its last two, there is none. -/
theorem meet_end {t : Thread k} (hw : 8 ≤ wp t) {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : W.pc t i = 5406 ∨ W.pc t i = 5419) :
    ∃ n u iu, Told8 W t.1 n 0 0 u iu ∧ cntL (barLs 2) (W.st t) i = n + if W.pc t i = 5406 then 0 else 1 := by
  have T := W.way t
  obtain ⟨j, hj, h1, h2⟩ := T.since_dom ep_end hi.le (by rcases h with h | h <;> rw [show (W.st t i).pc = _ from h] <;> rfl) (T.pc_lt hi)
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ep_kind
  obtain ⟨j0, rfl⟩ : ∃ j0, j = j0 + 1 := by
    cases j with
    | zero => exact absurd (T.pc0.symm.trans h1) (by decide)
    | succ m => exact ⟨m, rfl⟩
  have hjl : j0 < (W.runs t).length := by omega
  have h0 := came_from W hjl h1 (by decide) e6
  rw [e3, List.mem_singleton] at h0
  obtain ⟨n, u, iu, a1, a2, a3⟩ := kind_read hw hjl (hp.mono (by omega)) (.inl h0)
  have c := (took_br hjl h0 e1 e2).1 (by change (W.st t (j0 + 1)).pc ≠ _; rw [h1]; decide)
  have hy : W.ρ t j0 23460 = 0 := by
    by_contra hy
    simp only [Term.eval, op_eq, Nat.mod_eq_of_lt a3, Nat.zero_mod] at c
    exact c (ite_eq_right hy)
  obtain ⟨c1, c2, c3⟩ := ep_counts hi (by rcases h with h | h <;> rw [h] <;> decide)
  have hs : cnt (W.st t) 2918 i = cnt (W.st t) 2918 j0 := cnt_same (by omega) fun m g1 g2 => by
    rcases Nat.eq_or_lt_of_le g1 with rfl | g1
    · change W.pc t j0 ≠ _; omega
    rcases Nat.eq_or_lt_of_le g1 with rfl | g1
    · rw [h1]; decide
    · intro g3; have := h2 m g1 g2.le; rw [g3] at this; cases this
  refine ⟨n, u, iu, hy ▸ a2, ?_⟩
  rw [cntL2, c2, c3]
  rcases h with h | h <;> rw [h] <;> simp <;> omega

theorem cntL_at {L : List Nat} {st : Nat → State} {m : Nat} : ∀ {i}, m < cntL L st i → ∃ j < i, (st j).pc ∈ L ∧ cntL L st j = m
  | 0, h => by cases h
  | i + 1, h => by
    by_cases h1 : m < cntL L st i
    · obtain ⟨j, h2, h3⟩ := cntL_at h1; exact ⟨j, by omega, h3⟩
    · simp only [cntL] at h
      by_cases h2 : (st i).pc ∈ L
      · rw [ite_eq_left h2] at h; exact ⟨i, by omega, h2, by omega⟩
      · rw [ite_eq_right h2] at h; omega

/-- A round's task has one kind. -/
theorem told_kind {c n x y y' : Nat} {u u' : Thread k} {iu iu' : Nat} (h : Told8 W c n x y u iu) (h' : Told8 W c n x y' u' iu') : y = y' := by
  obtain ⟨rfl, rfl⟩ := told_one h h'
  obtain ⟨-, -, -, -, -, -, h⟩ := h
  obtain ⟨-, -, -, -, -, -, h'⟩ := h'
  rcases h with ⟨h1, tm, h2, h3⟩ | ⟨h1, h2⟩ <;> rcases h' with ⟨h1', tm', h2', h3'⟩ | ⟨h1', h2'⟩
  · rw [h2] at h2'; cases h2'; rw [h3, h3']
  · rw [h1] at h1'; cases h1'
  · rw [h1] at h1'; cases h1'
  · rw [h2, h2']

/-- Who is past the round that ends the tasks is at line 5419. -/
theorem past_end {t : Thread k} (hw : 8 ≤ wp t) {i n : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : W.pc t i ∈ barLs 2) (hn : n < cntL (barLs 2) (W.st t) i) {u : Thread k} {iu : Nat} (h0 : Told8 W t.1 n 0 0 u iu) : W.pc t i = 5419 := by
  obtain ⟨j, h1, h2, h3⟩ := cntL_at hn
  have h2 : W.pc t j ∈ barLs 2 := h2
  have key : cnt (W.st t) 5406 i ≠ 0 ∨ cnt (W.st t) 5419 i ≠ 0 := by
    have h4 : ∀ K, W.pc t j = K → cnt (W.st t) K i ≠ 0 := fun K hK => by
      have := (W.way t).cnt_mono (K := K) (show j + 1 ≤ i from h1)
      simp only [cnt] at this; rw [ite_eq_left hK] at this; omega
    simp only [barLs, List.mem_cons, List.not_mem_nil, or_false] at h2
    rcases h2 with h2 | h2 | h2 | h2
    · obtain ⟨y, _, _, h5, h6⟩ := meet_task hw (by omega) (hp.mono h1.le) (.inl h2); exact absurd (told_kind (h3 ▸ h5) h0) h6
    · obtain ⟨y, _, _, h5, h6⟩ := meet_task hw (by omega) (hp.mono h1.le) (.inr h2); exact absurd (told_kind (h3 ▸ h5) h0) h6
    · exact .inl (h4 _ h2)
    · exact .inr (h4 _ h2)
  have h : W.pc t i = 4903 ∨ W.pc t i = 5393 ∨ W.pc t i = 5406 ∨ W.pc t i = 5419 := by simpa [barLs] using h
  obtain ⟨-, c2, c3⟩ := ep_counts hi (by rcases h with h | h | h | h <;> rw [h] <;> decide)
  rcases h with h | h | h | h
  · rw [h] at c2; simp at c2; omega
  · rw [h] at c2; simp at c2; omega
  · rw [h] at c2; simp at c2; omega
  · exact h

/-- **The threads of a block's epilogue come to its last two meetings together.** -/
theorem last_same {t u : Thread k} (hc : t.1.val = u.1.val) (ht : 8 ≤ wp t) (hu : 8 ≤ wp u) {i j : Nat} (hi : i < (W.runs t).length) (hj : j < (W.runs u).length) (hp : W.Past t i) (hq : W.Past u j) (h : W.pc t i = 5406 ∨ W.pc t i = 5419) (h' : W.pc u j ∈ barLs 2)
    (hm : cntL (barLs 2) (W.st u) j = cntL (barLs 2) (W.st t) i) : W.pc u j = W.pc t i := by
  obtain ⟨n, v, iv, a1, a2⟩ := meet_end ht hi hp h
  rcases h with h | h
  · rw [h, ite_eq_left rfl] at a2
    have h2 : W.pc u j = 4903 ∨ W.pc u j = 5393 ∨ W.pc u j = 5406 ∨ W.pc u j = 5419 := by simpa [barLs] using h'
    rw [h]
    rcases h2 with h2 | h2 | h2 | h2
    · obtain ⟨y, _, _, b1, b2⟩ := meet_task hu hj hq (.inl h2)
      rw [hm, a2, ← hc] at b1; exact absurd (told_kind b1 a1) b2
    · obtain ⟨y, _, _, b1, b2⟩ := meet_task hu hj hq (.inr h2)
      rw [hm, a2, ← hc] at b1; exact absurd (told_kind b1 a1) b2
    · exact h2
    · obtain ⟨n', _, _, b1, b2⟩ := meet_end hu hj hq (.inr h2)
      rw [h2, ite_eq_right (by decide), hm] at b2
      have := past_end ht hi hp (by rw [h]; decide) (n := n') (by omega) (hc ▸ b1)
      omega
  · rw [h, ite_eq_right (by decide)] at a2
    rw [h]
    exact past_end hu hj hq h' (n := n) (by omega) (hc ▸ a1)
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.last_same
