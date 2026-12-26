import Kernels.MegaMoeEightGpus.GateL

/-! # The turns of the experts' loop, one after another -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Arith Look

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

theorem out_text : headOf 3004 = 2995 ∧ headOf 3117 = 3110 ∧ predT 3118 = [3093] ∧ (cutOf 3118).isSome = true := by decide +kernel
theorem size_edges : ((140706, some (Term.lit 6144)) ∈ edge 2941 3093 ∧ (140705, some (Term.lit 7168)) ∈ edge 2941 3093) ∧ ((140706, some (Term.var (ans 3092 3))) ∈ edge 3092 3093 ∧ (140705, some (Term.var (ans 3092 2))) ∈ edge 3092 3093) ∧ (Instr.dsts (line 3092).2)[3]? = some 2298 ∧ (Instr.dsts (line 3092).2)[2]? = some 2297 := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> decide +kernel

namespace World
variable {t : Thread k} {B i : Nat}

/-- What a turn of the experts' loop comes to at 3093: its ticket, and what is to come. -/
structure TurnE (W : World k C) (t : Thread k) (B i : Nat) (two : Bool) (φ : Option Nat) (x a : Nat) : Prop where
  did : Did B (home t) φ (W.tickets t 1 i)
  mode : W.ρ t i 140704 = enc φ
  good : ∃ l, goods B (W.tickets t 1 i) = l ++ [(two, x, a)] ∧ l.length = cnt (W.st t) 3117 i
  low : x < 2 ∧ a < Arith.lim B two
  kind : W.ρ t i 140707 = if two then 2 else 1
  blk : W.ρ t i 140710 = a / wide_ two
  slice : W.ρ t i 140709 = sliceOf two x a
  sizes : W.ρ t i 140706 = (if two then 7168 else 6144) ∧ W.ρ t i 140705 = if two then 3072 else 7168
/-- And where the loop is left: no ticket is good any more. -/
def LeftE (W : World k C) (t : Thread k) (B i : Nat) : Prop := Rest B (home t) (W.tickets t 1 i) none ∧ (goods B (W.tickets t 1 i)).length = cnt (W.st t) 3117 i

theorem turn_at (F : FitE W t B) {j : Nat} (H : ∀ i0 < j + 1, W.Past t i0 → W.pc t i0 = 2784 → BeganE W t B i0) (hj : j < (W.runs t).length) (hp : W.Past t (j + 1)) (hq : W.pc t (j + 1) = 3093) :
    (W.pc t j ≠ 3004 ∧ ∃ two φ x a, TurnE W t B (j + 1) two φ x a) ∨ (W.pc t j = 3004 ∧ W.ρ t (j + 1) 140708 = 1 ∧ LeftE W t B (j + 1)) := by
  have hpr := came_from W hj hq (by decide) (by decide) heads93.2.1
  rw [heads93.1] at hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
  have hpj := hp.mono (Nat.le_succ j)
  have quiet_j : ∀ {p}, W.pc t j = p → p ∈ [2941, 3004, 3092] → W.tickets t 1 (j + 1) = W.tickets t 1 j ∧ cnt (W.st t) 3117 (j + 1) = cnt (W.st t) 3117 j := fun {p} h hp => by
    have hh : quiet 1 p = true ∧ p < 3117 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide
    exact ⟨tickets_same (Nat.le_succ j) fun y a b => by rw [show y = j by omega, h]; exact hh.1, cnt_in (Nat.le_succ j) fun y a b => by rw [show y = j by omega, h]; exact hh.2⟩
  rcases hpr with h | h | h
  · left
    refine ⟨by omega, false, ?_⟩
    obtain ⟨i0, n, x, a, h1, h2, h3, h4, h5⟩ := F.one.behind onB hj.le hpj (by rw [h]; decide) (by rw [h]; decide)
    obtain ⟨d, h6, h7⟩ := h2.asks
    obtain ⟨f1, f2, f3⟩ := h2.from_
    have h3' : ∀ y, n ≤ y → y ≤ j → 2848 ≤ W.pc t y ∧ W.pc t y < 2942 := fun y a b => by
      have := h3 y a b
      simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at this
      change 2848 ≤ _ ∧ _ ≤ 2849 ∨ _ at this; omega
    have hr : ∀ y, i0 ≤ y → y ≤ j → 2784 ≤ W.pc t y ∧ W.pc t y < 2942 := fun y a b => by
      by_cases hy : y < n
      · have h1 : 2784 ≤ W.pc t y := (f3 y a hy).1
        have h2 : W.pc t y < 2848 := (f3 y a hy).2
        omega
      · have := h3' y (by omega) b; omega
    obtain ⟨φ, b1, b2, b3, b4⟩ := H i0 (by omega) (hp.mono (by omega)) f2
    have h8 := past_test (show n ≤ _ by omega) (hp.mono (by omega)) h2.from_ h2.at_
    have h9 := (less_num (b1.low F.low) b2).not.1 (not_not.2 h8)
    obtain ⟨m, rfl⟩ : ∃ m, φ = some (m + 1) := by
      match φ, h9 with
      | none, h => exact absurd (.inr rfl) h
      | some 0, h => exact absurd (.inl rfl) h
      | some (m + 1), _ => exact ⟨m, rfl⟩
    have e1 : W.tickets t 1 j = W.tickets t 1 i0 ++ d := by
      rw [tickets_same h1.le fun y a b => quiet_in still_behind.1 (h3' y a b.le).1 (by have := (h3' y a b.le).2; omega)]; exact h6
    have e2 : cnt (W.st t) 3117 j = cnt (W.st t) 3117 i0 := cnt_in (show i0 ≤ j by omega) fun y a b => by have := hr y a b.le; omega
    have h10 : Turn B (home t) false d (some a) := h7.turn
    obtain ⟨q1, q2⟩ := quiet_j h (by simp)
    have hm := b1.low F.low _ rfl
    refine ⟨some m, x, a, by rw [q1, e1]; exact .first b1 h10, ?_, ⟨goods B (W.tickets t 1 i0), by rw [q1, e1, goods_append, h7.good]; rfl, by rw [b4, q2, e2]⟩, h2.low, edge_far W hj h hq rfl edges93.1.1 rfl, ?_, ?_, ⟨edge_far W hj h hq rfl size_edges.1.1 rfl, edge_far W hj h hq rfl size_edges.1.2 rfl⟩⟩
    · rw [edge_far W hj h hq rfl next_edges.1 (by decide)]
      have e3 : W.ρ t j 137121 = m + 1 := by
        rw [← show W.ρ t i0 137121 = m + 1 from b2]
        refine (W.way t).same loop_own.1 (by decide) (show i0 ≤ j by omega) hj.le fun m1 m2 m3 m4 => ?_
        have m4 : W.pc t m1 = 2784 := m4
        obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m1 ≠ 0 by omega)
        have hpr := came_from W (show m' < _ by omega) m4 (by decide) (by decide) loop_preds.2.2.1
        rw [loop_preds.1] at hpr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
        have := hr m' (by omega) (by omega); omega
      simp only [Term.eval, op_add, e3, enc]; omega
    · rw [edge_far W hj h hq rfl edges93.1.2.2 (by decide)]; exact h4
    · rw [edge_far W hj h hq rfl edges93.1.2.1 (by decide)]; exact h5
  · right
    refine ⟨h, edge_far W hj h hq rfl edges93.2.1 rfl, ?_⟩
    obtain ⟨g1, g2, g3, g4⟩ := to_head W hj.le h (by decide)
    rw [out_text.1] at g1 g2 g3 g4
    obtain ⟨r, l1, l2⟩ := brOk_is loop_brs.2.2.1
    have h3 : W.ρ t j 139936 ≠ 0 := (took_br hj h l1 l2).1 (by rw [hq]; decide)
    rw [g4 139936 (.inl (by decide))] at h3
    obtain ⟨i0, h1 | h1⟩ := F.two.ends (show j - (3004 - 2995) ≤ _ by omega) (hp.mono (by omega)) g2
    · obtain ⟨x, a, h1⟩ := h1; exact absurd h1.flag h3
    obtain ⟨d, h6, h7⟩ := h1.asks
    obtain ⟨f1, f2, f3⟩ := h1.from_
    obtain ⟨φ, b0, b1, b2, b3⟩ := at42 F (fun y hy => H y (by omega)) (show i0 ≤ _ by omega) (hp.mono (by omega)) f2
    have e1 : W.tickets t 1 (j + 1) = W.tickets t 1 i0 ++ d := by
      rw [tickets_same (show j - (3004 - 2995) ≤ j + 1 by omega) fun y a b => by rw [g3 y a (by omega)]; exact quiet_in still_behind.2.1 (by omega) (by omega)]; exact h6
    refine ⟨⟨φ, _, d, b0, b1, h7.turn, e1⟩, ?_⟩
    rw [e1, goods_append, List.length_append, b3, h7.good]
    refine (cnt_in (show i0 ≤ j + 1 by omega) fun y a b => ?_).symm
    by_cases hy : y < j - (3004 - 2995)
    · have : W.pc t y < 2995 := (f3 y a hy).2; omega
    · rw [g3 y (by omega) (by omega)]; omega
  · left
    refine ⟨by omega, true, ?_⟩
    obtain ⟨φ, x, a, l, b0, -, b1, b2, b3, b4, b5, b6, b7, b8⟩ := holding F (fun y hy => H y (by omega)) hj.le hpj (by rw [h]; decide)
    obtain ⟨q1, q2⟩ := quiet_j h (by simp)
    have hr := spin_regs hj hpj h
    refine ⟨goOn φ, x, a, by rw [q1]; exact b1, ?_, ⟨l, by rw [q1]; exact b3, by rw [q2]; exact b4⟩, ⟨b5, b6⟩, ?_, ?_, ?_, ⟨?_, ?_⟩⟩
    · rw [edge_far W hj h hq rfl next_edges.2 (by decide)]
      simp only [Term.eval, op_sel, op_eq, b2]
      rcases b0 with rfl | rfl <;> decide
    · rw [edge_own W hj h hq edges93.2.2.1 (by decide) dsts92.1, hr (2299, 2) (by simp)]; rfl
    · rw [edge_own W hj h hq edges93.2.2.2.2 (by decide) dsts92.2.2, hr (2302, W.ρ t j 139938) (by simp)]; exact b7
    · rw [edge_own W hj h hq edges93.2.2.2.1 (by decide) dsts92.2.1, hr (2301, W.ρ t j 139937) (by simp)]; exact b8
    · rw [edge_own W hj h hq size_edges.2.1.1 (by decide) size_edges.2.2.1, hr (2298, 7168) (by simp)]; rfl
    · rw [edge_own W hj h hq size_edges.2.1.2 (by decide) size_edges.2.2.2, hr (2297, 3072) (by simp)]; rfl

/-- **When a turn of the experts' loop begins.** -/
theorem began (F : FitE W t B) : ∀ i ≤ (W.runs t).length, W.Past t i → W.pc t i = 2784 → BeganE W t B i := by
  have T := W.way t
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi hp hpc
    have H : ∀ i0 < i, W.Past t i0 → W.pc t i0 = 2784 → BeganE W t B i0 := fun i0 h h1 h2 => ih i0 h (by omega) h1 h2
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (not_first W (t := t) (i := i) (by rw [hpc]; decide))
    have hj : j < (W.runs t).length := hi
    have hpr := came_from W hj hpc (by decide) (by decide) loop_preds.2.2.1
    rw [loop_preds.1] at hpr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
    rcases hpr with h | h
    · -- the first
      have h1 := T.pot sc0 (show j ≤ _ by omega) (a := 0) (by rw [show (W.st t j).pc = 2783 from h]; decide) (by rw [show (W.st t j).pc = 2783 from h]; decide)
      simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h1
      have h2 : cnt (W.st t) 2784 (j + 1) = 0 := by
        simp only [cnt]; rw [ite_eq_right (by rw [show (W.st t j).pc = 2783 from h]; decide)]; omega
      have h3 : cnt (W.st t) 3117 (j + 1) = 0 := by
        by_contra h0
        obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h0
        obtain ⟨m, m1, m2, -⟩ := T.last_visit hn
        have := T.dom scD (show m ≤ _ by omega) (by rw [m2]; decide) (by rw [m2]; decide)
        have := T.cnt_mono (K := 2784) m1.le
        omega
      have h4 := none_yet (m := 1) (by decide) hi hp h2
      have hl : 2783 < len := by decide
      have hpj := hp.mono (Nat.le_succ j)
      obtain ⟨⟨w1, w2⟩, w3, w4, w5⟩ := warm_lines
      have e1 := T.gave_raw (q := 2774) hj.le h hl (by rw [w3]; decide) (by decide) w1 w4
      have e2 := T.gave_raw (q := 2772) hj.le h hl (by rw [w3]; decide) (by decide) w2 w5
      have e3 := warm_num (F.sum j hj.le hpj (by rw [h]; decide)) F.low e2
      rw [e3] at e1
      refine ⟨some (warm B), by rw [h4]; exact .start, ?_, ?_, by rw [h4, h3]; rfl⟩
      · rw [edge_far W hj h hpc rfl lap_edges.1.1 (by decide)]; exact e1
      · rw [edge_far W hj h hpc rfl lap_edges.1.2 (by decide)]; exact e1
    · -- from the turn before
      obtain ⟨j', j1, j2, j3⟩ := T.since_dom dom93 hj.le (by rw [show (W.st t j).pc = 3117 from h]; decide) (by rw [show (W.st t j).pc = 3117 from h]; decide)
      have j2 : W.pc t j' = 3093 := j2
      have hr : ∀ y, j' < y → y ≤ j → 3094 ≤ W.pc t y ∧ W.pc t y < 3118 := fun y a b => by
        have := j3 y a b
        simpa only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] using this
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (not_first W (t := t) (i := j') (by rw [j2]; decide))
      have hr' : ∀ y, m + 1 ≤ y → y ≤ j → 3093 ≤ W.pc t y ∧ W.pc t y < 3118 := fun y a b => by
        rcases Nat.lt_or_eq_of_le a with h1 | h1
        · have := hr y h1 b; omega
        · rw [← h1, j2]; decide
      have e1 : W.tickets t 1 (j + 1) = W.tickets t 1 (m + 1) := tickets_same (by omega) fun y a b => quiet_in calm1.2.1 (hr' y a (by omega)).1 (by have := (hr' y a (by omega)).2; omega)
      have e2 : W.ρ t j 140704 = W.ρ t (m + 1) 140704 := T.same loop_own.2.2.2 (by decide) (show m + 1 ≤ j by omega) hj.le fun y a b c => by have := (hr y a b).1; rw [show W.pc t y = 3093 from c] at this; omega
      have e3 : cnt (W.st t) 3117 (j + 1) = cnt (W.st t) 3117 (m + 1) + 1 := by
        simp only [cnt]
        rw [ite_eq_left (show (W.st t j).pc = 3117 from h), show cnt (W.st t) 3117 j = cnt (W.st t) 3117 (m + 1) from Look.cnt_same (show m + 1 ≤ j by omega) fun y a b c => ?_]
        · rfl
        · -- the last line leads to the loop's head
          have c : W.pc t y = 3117 := c
          have h9 := (T.goes (i := y) (by omega)).resolve_left fun h => T.goes_len (i := y + 1) (by omega) h
          have h10 : Warp.succs 3117 (line 3117).1 (line 3117).2 = [2784] := by decide +kernel
          rw [show (W.st t y).pc = 3117 from c, h10, List.mem_singleton] at h9
          have := (hr' (y + 1) (by omega) (by omega)).1
          rw [show W.pc t (y + 1) = 2784 from h9.1] at this; omega
      rcases turn_at F (fun y hy => H y (by omega)) (show m < _ by omega) (hp.mono (by omega)) j2 with ⟨-, two, φ, x, a, Q⟩ | ⟨-, h1, -⟩
      · obtain ⟨l, q1, q2⟩ := Q.good
        refine ⟨φ, by rw [e1]; exact Q.did, ?_, ?_, ?_⟩
        · rw [edge_far W hj h hpc rfl lap_edges.2.1.1 (by decide)]; exact e2.trans Q.mode
        · rw [edge_far W hj h hpc rfl lap_edges.2.1.2 (by decide)]; exact e2.trans Q.mode
        · rw [e1, q1, e3, List.length_append, q2]; rfl
      · exfalso
        obtain ⟨r, l1, l2⟩ := brOk_is loop_brs.2.2.2
        have h2 := (took_br (show m + 1 < _ by omega) j2 l1 l2).2 fun h2 => by have := (hr (m + 1 + 1) (by omega) (by omega)).2; rw [h2] at this; omega
        simp only [Term.eval] at h2
        rw [h1] at h2; cases h2
end World
end Lachesis.MegaMoeEightGpus
