import Kernels.MegaMoeEightGpus.Farewell5
import Kernels.MegaMoeEightGpus.Epi2
import Kernels.MegaMoeEightGpus.FarewellTime

/-! # The blocks' first meeting: the words are cleared

What any block's warps 0 to 3 do before line 1044, the clears of the buffer's words among it, comes before all that such warps do past line 1054, in time as well. Only the blocks 1 to 48 pass the barrier at 851, so the count of the barrier's phases goes by the block. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

theorem cntL0 {st : Nat → State} (i : Nat) : cntL (barLs 0) st i = cnt st 319 i + (cnt st 440 i + (cnt st 851 i + (cnt st 1044 i + (cnt st 1054 i + (cnt st 1076 i + (cnt st 1086 i + 0)))))) := by
  rw [show barLs 0 = [319, 440, 851, 1044, 1054, 1076, 1086] from rfl, Epi.cntL_cons (by decide), Epi.cntL_cons (by decide), Epi.cntL_cons (by decide), Epi.cntL_cons (by decide), Epi.cntL_cons (by decide), Epi.cntL_cons (by decide), Epi.cntL_cons (by decide), Epi.cntL_nil]
def firstPhaseT : List (Nat × Nat × Int) := [(0, 320, 0), (320, 441, 1), (441, 1045, 2), (1045, 1055, 3), (1055, 1077, 4), (1077, 1087, 5), (6487, 6492, 2)]
theorem first_bars : ∀ q < tlen, potOk (tab firstPhaseT) [(319, 1), (440, 1), (1044, 1), (1054, 1), (1076, 1), (1086, 1)] q = true := tab_ok (by decide +kernel)
theorem first_851 : ∀ q < tlen, potOk (tab [(0, 787, 0), (829, 852, 0), (6487, 6492, 0)]) [(851, 1)] q = true := tab_ok (by decide +kernel)
theorem dom831 : domOk 830 [(831, 852)] = true := by decide +kernel
def noneFirst : Term := .binary (.setp .ne 32 false) (.unary .mov (.var 3)) (.lit 0)
def pastSome : Term := .binary (.setp .gt 32 false) (.unary .mov (.var 3)) (.lit 48)
theorem block_lines : line 786 = (some (603, true), .bra 829) ∧ look (bankAt 786) 603 = some noneFirst ∧ predT 829 = [786] ∧ (cutOf 829).isSome ∧ line 830 = (some (622, true), .bra 972) ∧ look (bankAt 830) 622 = some pastSome ∧ headOf 830 = 829 ∧
    line 1055 = (some (784, true), .bra 6486) ∧ look (bankAt 1055) 784 = some noneFirst := by decide +kernel
/-- The lines of a thread that has not come to 851, in a block that goes there. -/
def notYet : List (Nat × Nat) := [(0, 787), (829, 852), (1088, 6503)]
theorem notYet_ok : (notYet.all fun (a, b) => (List.range (b - a)).all fun j => Nat.beq (a + j) 786 || Nat.beq (a + j) 830 || Nat.beq (a + j) 851 || (Warp.succs (a + j) (line (a + j)).1 (line (a + j)).2).all (within notYet)) = true := by decide +kernel

theorem first_poll : headOf 1054 ≤ 1051 ∧ (cutOf 1051).isSome ∧ predT 1051 = [1046, 1050] ∧ (match line 1046 with | (some (r, true), .bra 1051) => (look (bankAt 1046) r).any fun c => tries 1046 c fun w _ l _ v => !(Nat.beq w 0 && Nat.beq l 0) || Nat.beq v 0 | _ => false) = true := by decide +kernel

namespace World
/-- The block's thread that adds has polled when it comes to line 1054. -/
theorem poll_first {t : Thread k} (hw : wp t = 0) (hln : ln t = 0) {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : W.pc t i = 1054) : ∃ j < i, W.pc t j = 1050 := by
  have T := W.way t
  obtain ⟨h1, h3, h4, h5⟩ := first_poll
  obtain ⟨-, a2, a3, -⟩ := T.at_ hi.le h (by decide) h1 (by decide)
  obtain ⟨m, hm⟩ : ∃ m, i - (1054 - 1051) = m + 1 := by
    cases h : i - (1054 - 1051) with
    | zero => rw [h] at a2; have h3 := T.pc0; have := T.code.cases; omega
    | succ m => exact ⟨m, rfl⟩
  rw [hm] at a2 a3
  have hml : m < (W.runs t).length := by omega
  have h6 := came_from W hml a2 (by decide) (by decide) h3
  rw [h4] at h6
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h6
  rcases h6 with h6 | h6
  · exfalso
    split at h5
    · rename_i r hl
      obtain ⟨c, h7, h8⟩ := (Option.any_eq_true _ _).1 h5
      have c1 := (took_br hml h6 hl h7).1 (by change (W.st t (m + 1)).pc ≠ _; rw [a2]; decide)
      have hpm : W.Past t m := hp.mono (by omega)
      obtain ⟨σ, h9, -⟩ := tries_ok h8 (fit hml.le hpm (by rw [h6]; decide)).1 (h6 ▸ role hml hpm (by rw [h6]; decide)) (rk_lt t) (W.wp_lt t) (ln_lt t)
      rw [hw, hln] at h9
      simp at h9
      exact c1 h9
    · cases h5
  · exact ⟨m, by omega, h6⟩

theorem none_first {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) : noneFirst.eval (W.ρ t i) = if t.1.val = 0 then 0 else 1 := by
  have := W.set.cta t
  simp only [noneFirst, Term.eval, op_ne, op_mov, (tid_num hi).2]
  rw [Nat.mod_eq_of_lt (by omega)]
  by_cases h : t.1.val = 0 <;> simp [h]
theorem past_some {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) : pastSome.eval (W.ρ t i) = if 48 < t.1.val then 1 else 0 := by
  have := W.set.cta t
  simp only [pastSome, Term.eval, op_gt, op_mov, (tid_num hi).2]
  rw [Nat.mod_eq_of_lt (show t.1.val < 2 ^ 32 by omega)]; rfl

/-- Whoever comes to 851 is of one of the blocks 1 to 48. -/
theorem at851 {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (h : 831 ≤ W.pc t i ∧ W.pc t i < 852) : 1 ≤ t.1.val ∧ t.1.val ≤ 48 := by
  have T := W.way t
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, -⟩ := block_lines
  have hw : within [(831, 852)] (W.pc t i) = true := by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; exact h
  obtain ⟨j, h1, h2, h3⟩ := T.since_dom dom831 hi.le hw (by change W.pc t i < _; unfold tlen; omega)
  have hj : j < (W.runs t).length := by omega
  have c := (took_br hj h2 l5 l6).2 (fun h4 => by have h5 := h3 (j + 1) (by omega) h1; rw [show (W.st t (j + 1)).pc = _ from h4] at h5; cases h5)
  rw [past_some hj.le] at c
  obtain ⟨g1, -⟩ := at_head W hj.le h2 (by decide) l7 (by decide)
  obtain ⟨m, hm⟩ : ∃ m, j - (830 - 829) = m + 1 := by
    cases h : j - (830 - 829) with
    | zero => rw [h] at g1; have h3 := T.pc0; have := T.code.cases; change W.pc t 0 = _ at h3; omega
    | succ m => exact ⟨m, rfl⟩
  rw [hm] at g1
  have hml : m < (W.runs t).length := by omega
  have h5 := came_from W hml g1 (by decide) (by decide) l4
  rw [l3, List.mem_singleton] at h5
  have c' := (took_br hml h5 l1 l2).1 (by rw [g1]; decide)
  rw [none_first hml.le] at c'
  constructor
  · by_contra h0; exact c' (ite_eq_left (by omega))
  · by_contra h0; rw [ite_eq_left (by omega)] at c; cases c

/-- **The threads that have passed the barrier at 851** are all of the blocks 1 to 48, and no others. -/
theorem past851 {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (h : 972 ≤ W.pc t i ∧ W.pc t i < 1087) : cnt (W.st t) 851 i = if 1 ≤ t.1.val ∧ t.1.val ≤ 48 then 1 else 0 := by
  have T := W.way t
  have zero : ∀ {j}, j < (W.runs t).length → W.pc t j = 851 → cnt (W.st t) 851 j = 0 := fun {j} hj h => by
    have := T.pot first_851 hj.le (a := 0) (by rw [show (W.st t j).pc = _ from h]; decide) (by rw [show (W.st t j).pc = _ from h]; rfl)
    simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this; omega
  by_cases hc : 1 ≤ t.1.val ∧ t.1.val ≤ 48
  · rw [ite_eq_left hc]
    have hne : cnt (W.st t) 851 i ≠ 0 := by
      intro h0
      have key : ∀ m ≤ i, skip (env k t) ≤ m → within notYet (W.pc t m) = true := by
        intro m
        induction m with
        | zero => intro _ hs; rw [show W.pc t 0 = 0 by have := T.at_skip (by omega); rwa [show skip (env k t) = 0 by omega] at this]; decide
        | succ m ih =>
          intro hm hs
          by_cases hs' : skip (env k t) = m + 1
          · rw [show W.pc t (m + 1) = 0 by have := T.at_skip (by omega); rwa [hs'] at this]; decide
          have hml : m < (W.runs t).length := by omega
          have h1 := ih (by omega) (by omega)
          have hlt := T.lt_text (i := m) (by omega) hml
          have h851 : W.pc t m ≠ 851 := fun h2 => by
            have := T.cnt_mono (K := 851) (show m + 1 ≤ i by omega)
            simp only [cnt] at this; rw [ite_eq_left (show (W.st t m).pc = 851 from h2)] at this; omega
          obtain ⟨l1, l2, -, -, l5, l6, -⟩ := block_lines
          rcases T.goes hml with h2 | ⟨h2, -⟩
          · exfalso
            have h3 := T.in_text (i := i) (by omega) hi.le
            by_cases h4 : m + 1 = i
            · subst h4; change W.pc t (m + 1) = _ at h2; have := T.code.cases; omega
            · exact absurd (T.pc_in (i := m + 1) (by omega)) (by omega)
          obtain ⟨⟨a, b⟩, h3, h4⟩ := List.any_eq_true.1 h1
          simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h4
          have h5 := List.all_eq_true.1 (List.all_eq_true.1 notYet_ok _ h3) (W.pc t m - a) (List.mem_range.2 (by omega))
          rw [show a + (W.pc t m - a) = W.pc t m by omega] at h5
          simp only [Bool.or_eq_true, Nat.beq_eq] at h5
          rcases h5 with ((h5 | h5) | h5) | h5
          · have := (took_br hml h5 l1 l2).2
            rw [none_first hml.le, ite_eq_right (by omega)] at this
            rw [by_contra fun h => absurd (this h) (by decide)]; decide
          · have := (took_br hml h5 l5 l6).1
            rw [past_some hml.le, ite_eq_right (by omega)] at this
            rw [by_contra fun h => absurd rfl (this h)]; decide
          · exact absurd h5 h851
          · exact List.all_eq_true.1 h5 _ h2
      have h1 := key i le_rfl (T.skip_le hi.le (by change W.pc t i < _; unfold tlen; omega))
      simp only [notYet, within, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h1; omega
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hne
    obtain ⟨j, h1, h2, h3, -⟩ := T.last_visit hn
    have := zero (by omega) h2; omega
  · rw [ite_eq_right hc]
    by_contra hne
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hne
    obtain ⟨j, h1, h2, -⟩ := T.last_visit hn
    have h2 : W.pc t j = 851 := h2
    exact hc (at851 (W := W) (t := t) (i := j) (by omega) (by rw [h2]; decide))
theorem before851 {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) : cnt (W.st t) 851 i ≤ if 1 ≤ t.1.val ∧ t.1.val ≤ 48 then 1 else 0 := by
  have T := W.way t
  by_cases h0 : cnt (W.st t) 851 i = 0
  · rw [h0]; exact Nat.zero_le _
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h0
  obtain ⟨j, h1, h2, h3, -⟩ := T.last_visit hn
  have h2 : W.pc t j = 851 := h2
  have := T.pot first_851 (i := j) (by omega) (a := 0) (by rw [show (W.st t j).pc = _ from h2]; decide) (by rw [show (W.st t j).pc = _ from h2]; rfl)
  simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this
  rw [ite_eq_left (at851 (W := W) (t := t) (i := j) (by omega) (by rw [h2]; decide)), hn]; omega

/-- The phase of barrier 0 that a line of warps 0 to 3 lies in. -/
theorem phase0 {t : Thread k} {i : Nat} {a : Int} (hi : i < (W.runs t).length) (hl : W.pc t i < tlen) (h : tab firstPhaseT (W.pc t i) = some a) : (cntL (barLs 0) (W.st t) i : Int) = a + cnt (W.st t) 851 i := by
  have h1 := (W.way t).pot first_bars hi.le (a := a) hl h
  simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h1
  rw [cntL0]; push_cast; omega

/-- A line of warps 0 to 3 up to their third meeting but one, 1044. -/
def UpTo1044 (W : World k C) (t : Thread k) (i : Nat) : Prop := wp t < 4 ∧ (W.pc t i < 1044 ∨ 6487 ≤ W.pc t i ∧ W.pc t i < 6492) ∧ (tab firstPhaseT (W.pc t i)).isSome ∧ W.pc t i ∉ barLs 0

/-- Before what a thread does past 1054 comes a poll of its block's that has returned. -/
theorem first_poll_held {e2 : W.E} {t : Thread k} {i2 j2 : Nat} {y2 : Ev Loc} (h2 : W.H.ev e2 = .own t (t, i2) j2 y2) (ht : wp t < 4 ∧ 1055 ≤ W.pc t i2 ∧ W.pc t i2 < 1087) (c2 : W.H.tcgen05 e2 = false) :
    ∃ (z : Thread k) (j : Nat), j < (W.runs z).length ∧ W.Past z (j + 1) ∧ W.pc z j = 1050 ∧ ∀ {r : W.E} {jr : Nat} {y : Ev Loc}, W.H.ev r = .own z (z, j) jr y → W.H.tcgen05 r = false → HasWaited y → W.H.HeldBy r e2 := by
  have w0 : ∀ {w}, w < 4 → w ∈ barW 0 := fun h => (by decide : ∀ w < 4, w ∈ barW 0) _ h
  have hi2 := in_run h2
  -- the lane of the other's block that polls
  obtain ⟨z, hc, hz, hl⟩ := W.thread t.1.val 0 0 (W.set.cta t) (by decide) (by decide)
  have p2 : (4 : Int) ≤ cntL (barLs 0) (W.st t) i2 - cnt (W.st t) 851 i2 := by
    have key : ∀ q, 1055 ≤ q ∧ q < 1087 → tab firstPhaseT q = some 4 ∨ tab firstPhaseT q = some 5 := fun q h => by
      simp only [firstPhaseT, tab, ble_dec, blt_dec, show ¬q < 320 by omega, show ¬q < 441 by omega, show ¬q < 1045 by omega, show ¬q < 1055 by omega, show 1055 ≤ q by omega, decide_true, decide_false, Bool.and_false, Bool.cond_false]
      by_cases h' : q < 1077
      · simp [h']
      · simp [h', show 1077 ≤ q by omega, h.2]
    rcases key _ ht.2 with h | h <;> have := phase0 hi2 (by unfold tlen; omega) h <;> omega
  have c851 := past851 hi2 ⟨by omega, ht.2.2⟩
  obtain ⟨n, hn⟩ : ∃ n, cntL (barLs 0) (W.st t) i2 = n + 1 := ⟨cntL (barLs 0) (W.st t) i2 - 1, by omega⟩
  obtain ⟨_, _, _, _, _, q, _, _, hq⟩ := bar_back (b := 0) h2 (w0 ht.1) hn
  obtain ⟨iz, _, _, g1, g2, g3, g4, -⟩ := bar_heard hq (j := 3 + cnt (W.st t) 851 i2) (by omega) hc (w0 (by omega))
  -- it is at 1054 there
  have h1054 : W.pc z iz = 1054 := by
    have b := before851 g1
    have g4 : cntL (barLs 0) (W.st z) iz = _ := g4
    rw [hc, ← c851] at b
    have g3 : W.pc z iz ∈ [319, 440, 851, 1044, 1054, 1076, 1086] := g3
    simp only [List.mem_cons, List.not_mem_nil, or_false] at g3
    have p := fun {a} => phase0 g1 (a := a)
    rcases g3 with h | h | h | h | h | h | h
    · have := p (by rw [h]; decide) (a := 0) (by rw [h]; rfl); omega
    · have := p (by rw [h]; decide) (a := 1) (by rw [h]; rfl); omega
    · have := p (by rw [h]; decide) (a := 2) (by rw [h]; rfl); omega
    · have := p (by rw [h]; decide) (a := 2) (by rw [h]; rfl); omega
    · exact h
    · have := p (by rw [h]; decide) (a := 4) (by rw [h]; rfl)
      have := past851 g1 (by rw [h]; decide); rw [hc, ← c851] at this; omega
    · have := p (by rw [h]; decide) (a := 5) (by rw [h]; rfl)
      have := past851 g1 (by rw [h]; decide); rw [hc, ← c851] at this; omega
  -- and has polled before
  obtain ⟨j, a1, a2⟩ := poll_first hz hl g1 g2 h1054
  have hj : j < (W.runs z).length := by omega
  refine ⟨z, j, hj, g2.mono (by omega), a2, fun hr cr hy => (bar_ahead (b := 0) hr h2 hc (w0 (by omega)) (w0 ht.1) (by rw [a2]; decide) (by
    have h6 := phase0 hj (by rw [a2]; decide) (a := 3) (by rw [a2]; rfl)
    have h7 := past851 hj (by rw [a2]; decide)
    rw [hc, ← c851] at h7
    change cntL (barLs 0) _ _ < cntL (barLs 0) _ _; omega) cr c2).imp (·.1) (· hy)⟩

/-- **What any block's warps 0 to 3 did before 1044 is before what any does past 1054**, in time as well. -/
theorem first_ahead (U : W.X.Each Uses) (B : Begins W) {e1 e2 : W.E} {u t : Thread k} {i1 i2 j1 j2 : Nat} {y1 y2 : Ev Loc} (h1 : W.H.ev e1 = .own u (u, i1) j1 y1) (h2 : W.H.ev e2 = .own t (t, i2) j2 y2) (hu : UpTo1044 W u i1) (ht : wp t < 4 ∧ 1055 ≤ W.pc t i2 ∧ W.pc t i2 < 1087)
    (c1 : W.H.tcgen05 e1 = false) (c2 : W.H.tcgen05 e2 = false) : W.H.Ahead e1 e2 ∧ (HasWaited y1 → W.H.Prior e1 e2) := by
  have w0 : ∀ {w}, w < 4 → w ∈ barW 0 := fun h => (by decide : ∀ w < 4, w ∈ barW 0) _ h
  have hi1 := in_run h1
  obtain ⟨z, j, hj, hp, a2, f3⟩ := first_poll_held h2 ht c2
  have hg : (0, 1049) ∈ gates := by decide
  obtain ⟨r, c, m, hr, h5⟩ := gate_heard U hg B hj hp a2
  obtain ⟨z', iz', n', a, b1, b2, b3, b4, b5, b6, b7⟩ := h5 _ (W.set.cta u)
  have ca : W.H.tcgen05 a = false := by simp [Exec.tcgen05, b5]
  have cr : W.H.tcgen05 r = false := by simp [Exec.tcgen05, hr]
  have f3 := f3 hr cr ⟨_, _, _, _, rfl⟩
  obtain ⟨f1, f2⟩ := bar_ahead (b := 0) h1 b5 b1.symm (w0 hu.1) (w0 (by have := (gate_who hg b2 b3 b4).1; omega)) hu.2.2.2 (by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hu.2.2.1
    have h6 := phase0 hi1 (by have := hu.2.1; unfold tlen; omega) hx
    have hx2 : x ≤ 2 := by
      have := hu.2.1
      generalize W.pc u i1 = q at this hx
      simp only [firstPhaseT, tab, ble_dec, blt_dec] at hx
      by_cases q1 : q < 320
      · simp [q1] at hx; omega
      by_cases q2 : q < 441
      · simp [q1, q2, show 320 ≤ q by omega] at hx; omega
      by_cases q3 : q < 1045
      · simp [q1, q2, q3, show 441 ≤ q by omega] at hx; omega
      · simp [q1, q2, q3, show ¬q < 1055 by omega, show ¬q < 1077 by omega, show ¬q < 1087 by omega, show 6487 ≤ q by omega, show q < 6492 by omega] at hx; omega
    have h7 := before851 hi1
    have h8 := phase0 b2 (by rw [b4]; decide) (a := 3) (by rw [b4]; rfl)
    have h9 := past851 b2 (by rw [b4]; decide)
    rw [b1] at h9
    change cntL (barLs 0) _ _ < cntL (barLs 0) _ _; omega) c1 ca
  have f4 : W.H.BasePath a r := b6.base (not_restrictedFence_acc b5) (not_restrictedFence_acc hr)
  exact ⟨⟨(f1.1.trans f4).trans f3.1, fun v hv => InTime.prior ((f1.2 v hv).later.trans b7) f3.2⟩, fun hy => InTime.prior ((f2 hy).later.trans b7) f3.2⟩
end World
end Lachesis.MegaMoeEightGpus
