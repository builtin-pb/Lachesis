import Kernels.MegaMoeEightGpus.Epi2

/-! # The blocks' farewell: the last meetings at the epilogue's own barrier

Threads of a block's warps 8 to 15 do the same rounds, as many as the scheduler tells of tasks, so they come to line 5777 for the same phase of barrier 2, and to line 5787 for the next. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

theorem cntL2 {st : Nat → State} (i : Nat) : cntL (barLs 2) st i = cnt st 5160 i + (cnt st 5765 i + (cnt st 5777 i + (cnt st 5787 i + 0))) := by
  rw [← Epi.cntL_nil i, ← Epi.cntL_cons (by decide), ← Epi.cntL_cons (by decide), ← Epi.cntL_cons (by decide), ← Epi.cntL_cons (by decide)]; rfl

theorem ep_rnd : ∀ q < tlen, potOk (tab [(0, 286, 0), (1088, 1095, 0), (1102, 1107, 0), (3249, 3256, 0), (3257, 3437, 0), (3437, 5161, 1), (5161, 5189, 0), (5189, 5766, 1), (5766, 5767, 0), (5767, 5804, 1), (6492, 6497, 1), (6497, 6502, 1)]) [(3436, 1), (5160, -1), (5765, -1)] q = true := tab_ok (by decide +kernel)
theorem ep_6 : ∀ q < tlen, potOk (tab [(0, 286, 0), (1088, 1095, 0), (1102, 1107, 0), (3249, 3256, 0), (3257, 5778, 0), (5778, 5804, 1), (6492, 6502, 0)]) [(5777, 1)] q = true := tab_ok (by decide +kernel)
theorem ep_19 : ∀ q < tlen, potOk (tab [(0, 286, 0), (1088, 1095, 0), (1102, 1107, 0), (3249, 3256, 0), (3257, 5788, 0), (5788, 5804, 1), (6492, 6502, 0)]) [(5787, 1)] q = true := tab_ok (by decide +kernel)
theorem ep_task : domOk 3442 [(3443, 5767), (6492, 6502)] = true := by decide +kernel
theorem ep_end : domOk 5767 [(5768, 5804)] = true := by decide +kernel
theorem ep_kind : line 3441 = (some (2744, true), .bra 5767) ∧ look (bankAt 3441) 2744 = some (.binary (.setp .eq 32 false) (.var 27604) (.lit 0)) ∧ predT 5767 = [3441] ∧ headOf 3442 ≤ 3438 ∧ headOf 3441 ≤ 3438 ∧ (cutOf 5767).isSome := by decide +kernel

namespace World
/-- The counts of a thread of the epilogue at a line of the tables. -/
theorem ep_counts {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (h : W.pc t i ∈ [5160, 5765, 5777, 5783, 5784, 5787]) :
    cnt (W.st t) 3436 i = cnt (W.st t) 5160 i + cnt (W.st t) 5765 i + 1 ∧ cnt (W.st t) 5777 i = (if W.pc t i ≤ 5777 then 0 else 1) ∧ cnt (W.st t) 5787 i = 0 := by
  have hl : W.pc t i < tlen := by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; unfold tlen; omega
  have k1 := fun {a} => (W.way t).pot ep_rnd hi.le (a := a) hl
  have k2 := fun {a} => (W.way t).pot ep_6 hi.le (a := a) hl
  have k3 := fun {a} => (W.way t).pot ep_19 hi.le (a := a) hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h <;> rw [h] <;> rw [show (W.st t i).pc = _ from h] at k1 k2 k3 <;> have k1 := k1 rfl <;> have k2 := k2 rfl <;> have k3 := k3 rfl <;>
    simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at k1 k2 k3 <;> refine ⟨by omega, by simp; omega, by omega⟩

/-- A thread's meeting at barrier 2 in a round: the round's task is one. -/
theorem meet_task {t : Thread k} (hw : 8 ≤ wp t) {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : W.pc t i = 5160 ∨ W.pc t i = 5765) :
    ∃ y u iu, W.Told8 t.1 (cntL (barLs 2) (W.st t) i) 0 y u iu ∧ y ≠ 0 := by
  have T := W.way t
  obtain ⟨j, hj, h1, h2⟩ := T.since_dom ep_task hi.le (by rcases h with h | h <;> rw [show (W.st t i).pc = _ from h] <;> rfl) (by rcases h with h | h <;> rw [show (W.st t i).pc = _ from h] <;> decide)
  have hjl : j < (W.runs t).length := by omega
  obtain ⟨e1, e2, -, e4, -⟩ := ep_kind
  obtain ⟨n, u, iu, a1, a2⟩ := Epi.kind_read hw hjl (hp.mono hj.le) (by rw [show W.pc t j = 3442 from h1]; exact ⟨by decide, e4⟩)
  have a3 := told_lt a2
  have c := passed_br (W := W) (q := 3441) hjl.le h1 (by decide) (e4.trans (by decide)) (by decide) e1 e2 (by decide) (by decide)
  obtain ⟨c1, c2, c3⟩ := ep_counts hi (by rcases h with h | h <;> rw [h] <;> decide)
  have hs : cnt (W.st t) 3436 i = cnt (W.st t) 3436 j := cnt_same hj.le fun m g1 g2 => by
    rcases Nat.eq_or_lt_of_le g1 with rfl | g1
    · rw [h1]; decide
    · intro g3; have := h2 m g1 g2.le; rw [g3] at this; cases this
  have hc : cntL (barLs 2) (W.st t) i = n := by rw [cntL2, c2, c3, ite_eq_left (by omega)]; omega
  refine ⟨_, u, iu, hc ▸ a2, fun h0 => ?_⟩
  simp only [Term.eval, op_eq, h0] at c; simp at c

/-- At one of its last two, there is none. -/
theorem meet_end {t : Thread k} (hw : 8 ≤ wp t) {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : W.pc t i = 5777 ∨ W.pc t i = 5787) :
    ∃ n u iu, W.Told8 t.1 n 0 0 u iu ∧ cntL (barLs 2) (W.st t) i = n + if W.pc t i = 5777 then 0 else 1 := by
  have T := W.way t
  obtain ⟨j, hj, h1, h2⟩ := T.since_dom ep_end hi.le (by rcases h with h | h <;> rw [show (W.st t i).pc = _ from h] <;> rfl) (by rcases h with h | h <;> rw [show (W.st t i).pc = _ from h] <;> decide)
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ep_kind
  obtain ⟨j0, rfl⟩ : ∃ j0, j = j0 + 1 := by
    cases j with
    | zero => have h3 := T.pc0; have := T.code.cases; omega
    | succ m => exact ⟨m, rfl⟩
  have hjl : j0 < (W.runs t).length := by omega
  have h0 := came_from W hjl h1 (by decide) (by decide) e6
  rw [e3, List.mem_singleton] at h0
  obtain ⟨n, u, iu, a1, a2⟩ := Epi.kind_read hw hjl (hp.mono (by omega)) (by rw [h0]; exact ⟨by decide, e5⟩)
  have a3 := told_lt a2
  have c := (took_br hjl h0 e1 e2).1 (by change (W.st t (j0 + 1)).pc ≠ _; rw [h1]; decide)
  have hy : W.ρ t j0 27604 = 0 := by
    by_contra hy
    simp only [Term.eval, op_eq, Nat.mod_eq_of_lt a3, Nat.zero_mod] at c
    exact c (ite_eq_right hy)
  obtain ⟨c1, c2, c3⟩ := ep_counts hi (by rcases h with h | h <;> rw [h] <;> decide)
  have hs : cnt (W.st t) 3436 i = cnt (W.st t) 3436 j0 := cnt_same (by omega) fun m g1 g2 => by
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

/-- Who is past the round that ends the tasks is at line 5787. -/
theorem past_end {t : Thread k} (hw : 8 ≤ wp t) {i n : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : W.pc t i ∈ barLs 2) (hn : n < cntL (barLs 2) (W.st t) i) {u : Thread k} {iu : Nat} (h0 : W.Told8 t.1 n 0 0 u iu) : W.pc t i = 5787 := by
  obtain ⟨j, h1, h2, h3⟩ := cntL_at hn
  have h2 : W.pc t j ∈ barLs 2 := h2
  have key : cnt (W.st t) 5777 i ≠ 0 ∨ cnt (W.st t) 5787 i ≠ 0 := by
    have h4 : ∀ K, W.pc t j = K → cnt (W.st t) K i ≠ 0 := fun K hK => by
      have := (W.way t).cnt_mono (K := K) (show j + 1 ≤ i from h1)
      simp only [cnt] at this; rw [ite_eq_left hK] at this; omega
    simp only [barLs, List.mem_cons, List.not_mem_nil, or_false] at h2
    rcases h2 with h2 | h2 | h2 | h2
    · obtain ⟨y, _, _, h5, h6⟩ := meet_task hw (by omega) (hp.mono h1.le) (.inl h2); exact absurd (told_same (h3 ▸ h5) h0) h6
    · obtain ⟨y, _, _, h5, h6⟩ := meet_task hw (by omega) (hp.mono h1.le) (.inr h2); exact absurd (told_same (h3 ▸ h5) h0) h6
    · exact .inl (h4 _ h2)
    · exact .inr (h4 _ h2)
  have h : W.pc t i = 5160 ∨ W.pc t i = 5765 ∨ W.pc t i = 5777 ∨ W.pc t i = 5787 := by simpa [barLs] using h
  obtain ⟨-, c2, c3⟩ := ep_counts hi (by rcases h with h | h | h | h <;> rw [h] <;> decide)
  rcases h with h | h | h | h
  · rw [h] at c2; simp at c2; omega
  · rw [h] at c2; simp at c2; omega
  · rw [h] at c2; simp at c2; omega
  · exact h

/-- **The threads of a block's epilogue come to its last two meetings together.** -/
theorem last_same {t u : Thread k} (hc : t.1.val = u.1.val) (ht : 8 ≤ wp t) (hu : 8 ≤ wp u) {i j : Nat} (hi : i < (W.runs t).length) (hj : j < (W.runs u).length) (hp : W.Past t i) (hq : W.Past u j) (h : W.pc t i = 5777 ∨ W.pc t i = 5787) (h' : W.pc u j ∈ barLs 2)
    (hm : cntL (barLs 2) (W.st u) j = cntL (barLs 2) (W.st t) i) : W.pc u j = W.pc t i := by
  obtain ⟨n, v, iv, a1, a2⟩ := meet_end ht hi hp h
  rcases h with h | h
  · rw [h, ite_eq_left rfl] at a2
    have h2 : W.pc u j = 5160 ∨ W.pc u j = 5765 ∨ W.pc u j = 5777 ∨ W.pc u j = 5787 := by simpa [barLs] using h'
    rw [h]
    rcases h2 with h2 | h2 | h2 | h2
    · obtain ⟨y, _, _, b1, b2⟩ := meet_task hu hj hq (.inl h2)
      rw [hm, a2, ← hc] at b1; exact absurd (told_same b1 a1) b2
    · obtain ⟨y, _, _, b1, b2⟩ := meet_task hu hj hq (.inr h2)
      rw [hm, a2, ← hc] at b1; exact absurd (told_same b1 a1) b2
    · exact h2
    · obtain ⟨n', _, _, b1, b2⟩ := meet_end hu hj hq (.inr h2)
      rw [h2, ite_eq_right (by decide), hm] at b2
      have := past_end ht hi hp (by rw [h]; decide) (n := n') (by omega) (hc ▸ b1)
      omega
  · rw [h, ite_eq_right (by decide)] at a2
    rw [h]
    exact past_end hu hj hq h' (n := n) (by omega) (hc ▸ a1)
end World
end Lachesis.MegaMoeEightGpus
