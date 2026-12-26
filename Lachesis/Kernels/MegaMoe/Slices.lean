import Kernels.MegaMoe.Slices3
import Kernels.MegaMoe.StageF

/-! # The slices of the first products

A loader of the second matrix keeps, bit_turned over, the marks that it has read last; each turn of its loop goes on when the two of its slice are among them. -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

/-- The mask by which marks are bit_turned over: all ones, for a block below 88. -/
def overT : Term := .ternary .selp (.lit 0) (.lit 4294967295) (.binary (.setp .ne 32 false) (.binary (.and 32) (.binary (.shr 32 false) (.binary (.mulHi 32 false) (.var 11140) (.lit 3123612579)) (.lit 6)) (.lit 1)) (.lit 0))
/-- The two marks of the loop's slice, in what a term says. -/
def pairT (x : Term) : Term := .binary (.and 64) (.binary (.shr 64 false) x (.binary (.shl 32) (.var 123809) (.lit 1))) (.lit 3)
theorem loop_edges : predT 1472 = [1471, 1533] ∧ predT 1494 = [1473, 1478, 1493] ∧ (cutOf 1472).isSome ∧ (cutOf 1494).isSome ∧ (123811, some (Term.lit 4294967295)) ∈ edge 1471 1472 ∧ (123811, some (Term.var 124320)) ∈ edge 1533 1472 ∧
    (124320, some (Term.var 123811)) ∈ edge 1473 1494 ∧ (124320, some (Term.var 123811)) ∈ edge 1478 1494 ∧ (124320, some (Term.binary (.xor 64) (.var 11964) overT)) ∈ edge 1493 1494 := by decide +kernel
theorem loop_tests : (line 1473 = (some (1127, true), .bra 1494) ∧ look (bankAt 1473) 1127 = some (.binary (.setp .ne 32 false) (.var 11132) (.lit 2))) ∧ (line 1478 = (some (1131, true), .bra 1494) ∧ look (bankAt 1478) 1131 = some (.binary (.setp .eq 64 false) (pairT (.var 123811)) (.lit 0))) ∧
    (line 1492 = (some (1143, true), .bra 1483) ∧ look (bankAt 1492) 1143 = some (.binary (.setp .ne 64 false) (pairT (.binary (.xor 64) (.var 11964) overT)) (.lit 0))) := by decide +kernel
theorem loop_heads : headOf 1473 = 1472 ∧ headOf 1478 = 1472 ∧ headOf 1492 = 1483 ∧ headOf 1493 = 1483 ∧ domOk 1494 [(1495, 1534)] = true ∧ domOk 1472 [(1473, 1534)] = true := by decide +kernel
theorem loop_owners : (List.range len).all (fun p => !ownBy p 123811 || Nat.beq p 1472) = true ∧ (List.range len).all (fun p => !ownBy p 123809 || Nat.beq p 1472) = true ∧ (List.range len).all (fun p => !ownBy p 124320 || Nat.beq p 1494) = true := by decide +kernel

theorem over_eval {ρ : Valuation} (h : ρ 11140 ≤ 87) : overT.eval ρ = 4294967295 := by
  have hx : ρ 11140 < 2 ^ 32 := by omega
  have e1 := magic (M := 3123612579) (s := 38) (d := 88) (a := ρ 11140) (by decide) (by decide) (by decide) (by decide) hx
  have e2 : (ρ 11140 % 2 ^ 32 * (3123612579 % 2 ^ 32) / 2 ^ 32) % 2 ^ 32 / 2 ^ 6 = 0 := by
    rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt (show 3123612579 < 2 ^ 32 by decide), Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' hx (by decide))), Nat.div_div_eq_div_mul]; rw [show 2 ^ 32 * 2 ^ 6 = 2 ^ 38 by decide, e1]; omega
  simp only [overT, Term.eval, op_hi, op_shr _ _ _ (show 6 ≤ 32 by decide) (show 6 < 2 ^ 32 by decide)]
  rw [e2]; decide
theorem and_three (x : Nat) : x &&& 3 = x % 4 := Nat.and_two_pow_sub_one_eq_mod x 2
/-- If the two bits are none, each is none. -/
theorem pair_none {ρ : Valuation} {x : Term} {X j : Nat} (hx : x.eval ρ = X) (hj : ρ 123809 = j) (h15 : j < 16) (h : (pairT x).eval ρ % 2 ^ 64 = 0) : X.testBit (2 * j) = false ∧ X.testBit (2 * j + 1) = false := by
  simp only [pairT, Term.eval, hx, hj] at h
  rw [op_shl _ _ _ (by decide) (by decide), show j * 2 ^ 1 % 2 ^ 32 = 2 * j by omega, op_shr _ _ _ (by omega) (by omega), op_and, and_three] at h
  have h4 : X % 2 ^ 64 / 2 ^ (2 * j) % 4 = 0 := by omega
  have b : ∀ i < 2, X.testBit (2 * j + i) = false := fun i hi => by
    have e1 : (X % 2 ^ 64 / 2 ^ (2 * j) % 2 ^ 2).testBit i = false := by rw [show (2 : Nat) ^ 2 = 4 by rfl, h4]; simp
    rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow] at e1
    simpa [hi, show i + 2 * j < 64 by omega, Nat.add_comm] using e1
  exact ⟨b 0 (by decide), b 1 (by decide)⟩
theorem bit_turned {n q : Nat} (hq : q < 32) (h : ((n % 2 ^ 64 ^^^ 4294967295) % 2 ^ 64).testBit q = false) : n.testBit q = true := by
  rw [show (4294967295 : Nat) = 2 ^ 32 - 1 by rfl, Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one] at h
  simpa [hq, show q < 64 by omega] using h

namespace World
/-- Thread `t` has heard, before record `i`, of mark `q` on its block's word. -/
def Heeds (W : World k d C) (t : Thread k) (i q : Nat) : Prop := ∃ w u m s, W.MarkAt (W.ρ t i 11140) w u m ∧ 2 * s + rk u = q ∧ (∃ n', wp u = 8 ∧ rnd W u m = n' + 1 ∧ Job W u.1 n' 1 (W.ρ t i 11140) s) ∧ ∃ i1 < i, ∃ (e : W.E) (j : Nat) (y : Ev Loc), W.H.ev e = .own t (t, i1) j y ∧ W.H.tcgen05 e = false ∧ W.H.BasePath w e

/-- Behind the head of the loop, until it is there again, the thread's block, kind and step stay. -/
theorem in_loop {t : Thread k} {j i : Nat} (hj : j ≤ i) (hi : i ≤ (W.runs t).length) (h : ∀ m, j ≤ m → m ≤ i → 1472 ≤ W.pc t m ∧ W.pc t m < 1534) : W.ρ t i 11140 = W.ρ t j 11140 ∧ W.ρ t i 11132 = W.ρ t j 11132 := by
  have T := W.way t
  exact ⟨T.hold_ans (K := 1380) (k := 0) (by decide) (by decide) hj hi fun m h1 h2 h3 => by have := h m h1 h2.le; change W.pc t m = 1380 at h3; omega,
    T.hold_ans (K := 1379) (k := 0) (by decide) (by decide) hj hi fun m h1 h2 h3 => by have := h m h1 h2.le; change W.pc t m = 1379 at h3; omega⟩

theorem step_low {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : 1472 ≤ W.pc t i ∧ W.pc t i < 1534) : W.ρ t i 123809 < 16 := by
  have hw := la_warp hi hp (by omega)
  have hs : ∃ d, standAt (walkOf (wp t) (rk t)).T (W.pc t i) = some (.by_ [123809] (List.range 16) d) := by
    rw [hw]
    have key : ∀ j < 62, ∃ d, standAt laT.T (1472 + j) = some (.by_ [123809] (List.range 16) d) := by
      intro j hj
      by_cases h29 : j < 29
      · exact ⟨0, by interval_cases j <;> rfl⟩
      · exact ⟨1, by interval_cases j <;> first | rfl | omega⟩
    have := key (W.pc t i - 1472) (by omega)
    rwa [show 1472 + (W.pc t i - 1472) = W.pc t i by omega] at this
  obtain ⟨d, hs⟩ := hs
  obtain ⟨J, ⟨x, h1, h2, -⟩, -⟩ := stands ⟨by omega, by omega⟩ hi hp hs
  rw [h2 _ (.head _)]; exact List.mem_range.1 h1

/-- **The marks that the loop keeps are marks it has heard**, and behind the wait those of its slice are among them. -/
theorem keeps {t : Thread k} : ∀ i < (W.runs t).length, W.Past t i →
    (W.pc t i = 1472 → ∀ q < 32, (W.ρ t i 123811).testBit q = false → W.Heeds t i q) ∧
    (W.pc t i = 1494 → (∀ q < 32, (W.ρ t i 124320).testBit q = false → W.Heeds t i q) ∧ (W.ρ t i 11132 = 2 → (W.ρ t i 124320).testBit (2 * W.ρ t i 123809) = false ∧ (W.ρ t i 124320).testBit (2 * W.ρ t i 123809 + 1) = false)) := by
  have TN := told_all_right W
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro hi hp
  have T := W.way t
  obtain ⟨p1, p2, c1, c2, a1, a2, a3, a4, a5⟩ := loop_edges
  obtain ⟨⟨t1, t1'⟩, ⟨t2, t2'⟩, t3, t3'⟩ := loop_tests
  obtain ⟨h1, h2, h3, h4, d1, -⟩ := loop_heads
  -- what was heard stays heard
  have mono : ∀ {j q}, j ≤ i → (∀ m, j ≤ m → m ≤ i → 1472 ≤ W.pc t m ∧ W.pc t m < 1534) → W.Heeds t j q → W.Heeds t i q := fun {j q} hj hr ⟨w, u, m, s, g1, g2, g5, i1, g3, g4⟩ =>
    ⟨w, u, m, s, by rw [(in_loop hj hi.le hr).1]; exact g1, g2, by rw [(in_loop hj hi.le hr).1]; exact g5, i1, by omega, g4⟩
  have before : ∀ {q}, W.pc t i = q → q ≠ 0 → ∃ m, i = m + 1 := fun h h0 => by
    cases i with
    | zero => exact absurd (T.pc0.symm.trans h).symm h0
    | succ m => exact ⟨m, rfl⟩
  refine ⟨fun hpc q hq hb => ?_, fun hpc => ?_⟩
  · obtain ⟨m, rfl⟩ := before hpc (by decide)
    have hm : m < (W.runs t).length := by omega
    have hpr := came_from W hm hpc (by decide) c1
    rw [p1] at hpr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
    rcases hpr with h | h
    · exfalso
      rw [show W.ρ t (m + 1) 123811 = 4294967295 from edge_far W hm h hpc rfl a1 rfl, show (4294967295 : Nat) = 2 ^ 32 - 1 by rfl, Nat.testBit_two_pow_sub_one] at hb
      simp [hq] at hb
    · obtain ⟨j, g1, g2, g3⟩ := T.since_dom d1 hm.le (show within _ (W.pc t m) = true by rw [h]; decide) (T.pc_lt hm)
      have g2 : W.pc t j = 1494 := g2
      have hin : ∀ n, j < n → n ≤ m → 1495 ≤ W.pc t n ∧ W.pc t n < 1534 := fun n h1 h2 => by
        have := g3 n h1 h2
        simpa only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] using this
      have e1 : W.ρ t (m + 1) 123811 = W.ρ t m 124320 := edge_far W hm h hpc rfl a2 (by decide)
      have e2 : W.ρ t m 124320 = W.ρ t j 124320 := T.hold (H := 1494) (fun q hq ho => by
        have := List.all_eq_true.1 loop_owners.2.2 q (List.mem_range.2 hq); rw [ho] at this; simpa using this) (by decide) g1.le hm.le fun q h1 h2 h3 => by
        have := hin q h1 h2; change W.pc t q = 1494 at h3; omega
      rw [e1, e2] at hb
      refine mono (by omega) (fun n h1 h2 => ?_) (((ih j (by omega) (by omega) (hp.mono (by omega))).2 g2).1 q hq hb)
      rcases Nat.lt_or_eq_of_le h2 with h3 | h3
      · rcases Nat.lt_or_eq_of_le h1 with h4 | h4
        · have := hin n h4 (by omega); omega
        · subst h4; omega
      · rw [h3]; omega
  · obtain ⟨m, rfl⟩ := before hpc (by decide)
    have hm : m < (W.runs t).length := by omega
    have hpm := hp.mono (Nat.le_succ m)
    have hpr := came_from W hm hpc (by decide) c2
    rw [p2] at hpr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
    -- the head of the loop is not between
    have k1 : W.ρ t (m + 1) 123809 = W.ρ t m 123809 := stays W hm (by decide) loop_owners.2.1 (by rw [hpc]; decide)
    have hstep := step_low hm hpm (by omega)
    obtain ⟨k2, k3⟩ := in_loop (j := m) (i := m + 1) (by omega) hi.le fun n h1 h2 => by
      rcases (show n = m ∨ n = m + 1 by omega) with rfl | rfl <;> omega
    -- without a wait: what the head had
    have head : ∀ {p}, W.pc t m = p → p = 1473 ∨ p = 1478 → W.ρ t (m + 1) 124320 = W.ρ t m 123811 → ∀ q < 32, (W.ρ t (m + 1) 124320).testBit q = false → W.Heeds t (m + 1) q := fun {p} h hp' e1 q hq hb => by
      have hh : headOf p = 1472 := by rcases hp' with rfl | rfl <;> assumption
      obtain ⟨s1, s2⟩ := T.stretch hm.le h (by rcases hp' with rfl | rfl <;> decide)
      obtain ⟨g1, g⟩ := at_head W hm.le h (by rcases hp' with rfl | rfl <;> decide) hh (by omega)
      rw [e1, g 123811 (.inl (by decide))] at hb
      refine mono (by omega) (fun n h1 h2 => ?_) ((ih (m - (p - 1472)) (by omega) (by omega) (hp.mono (by omega))).1 g1 q hq hb)
      rcases Nat.lt_or_eq_of_le h2 with h3 | h3
      · have := s2 (m - n) (by rw [hh]; omega)
        rw [show m - (m - n) = n by omega] at this
        change W.pc t n = _ at this; omega
      · rw [h3]; omega
    rcases hpr with h | h | h
    · have e1 : W.ρ t (m + 1) 124320 = W.ρ t m 123811 := edge_far W hm h hpc rfl a3 (by decide)
      refine ⟨head h (.inl rfl) e1, fun hk => ?_⟩
      have := (took_br hm h t1 t1').1 (by rw [hpc]; decide)
      rw [k3] at hk
      simp only [Term.eval, hk] at this; exact absurd (by decide) this
    · have e1 : W.ρ t (m + 1) 124320 = W.ρ t m 123811 := edge_far W hm h hpc rfl a4 (by decide)
      refine ⟨head h (.inr rfl) e1, fun _ => ?_⟩
      have hc := (took_br hm h t2 t2').1 (by rw [hpc]; decide)
      rw [e1, k1]
      refine pair_none (x := .var 123811) rfl rfl hstep ?_
      by_contra h0
      exact hc (by rw [Term.eval, op_eq]; exact ite_eq_right (by simpa [Term.eval] using h0))
    · have e1 := edge_far W hm h hpc rfl a5 (by decide)
      -- the poll
      obtain ⟨m1, m2, m3, m4⟩ := T.at_ (q := 1483) hm.le h (by decide) (by omega) (by decide)
      rw [show 1493 - 1483 = 10 by rfl] at m1 m2 m3 m4
      have m2 : W.pc t (m - 10) = 1483 := m2
      have hpo := hp.mono (show m - 10 + 1 ≤ m + 1 by omega)
      obtain ⟨e, n, c, y, f1, -, -, f2⟩ := poll_ev m3 hpo m2
      have hb87 : W.ρ t (m - 10) 11140 ≤ 87 := by
        obtain ⟨_, _, _, -, b2⟩ := la_word (p := 1380) (x := 4) (by simp) m3 (hpo.mono (Nat.le_succ _)) (by omega)
        exact (word_low TN b2).2.2 rfl
      rw [Nat.mod_eq_of_lt (by omega)] at f1
      have s1 : W.ρ t m 11140 = W.ρ t (m - 10) 11140 := T.still' (q := 1483) hm.le h (by decide) (by omega) (by decide) (t := .var 11140) (by decide)
      have s2 : W.ρ t m 11964 = n % 2 ^ 64 := by
        rw [← f2]
        have := T.still' (q := 1484) hm.le h (by decide) (by omega) (by decide) (t := .var 11964) (by decide)
        rw [show m - (1493 - 1484) = m - 10 + 1 by omega] at this; exact this
      have hX : (Term.binary (.xor 64) (.var 11964) overT).eval (W.ρ t m) = (n % 2 ^ 64 ^^^ 4294967295) % 2 ^ 64 := by
        rw [Term.eval, over_eval (by omega), Term.eval, s2, op_xor]
      rw [hX] at e1
      refine ⟨fun q hq hbit => ?_, fun _ => ?_⟩
      · rw [e1] at hbit
        obtain ⟨w, u, m', s, g1, g2, g3, g5⟩ := bit_heard (q := q) (by omega) (by omega) e (.inr ⟨t, _, n, m2, c, f1⟩) n (read_facts f1).2.2 (bit_turned hq hbit)
        have g1' := g1
        obtain ⟨-, x, z, g4⟩ := g1'
        exact ⟨w, u, m', s, by rw [k2, s1]; exact g1, g3, by rw [k2, s1]; exact g5, m - 10, by omega, e, _, _, f1, by simp [Exec.tcgen05, f1], hop_sync g4 f1 g2⟩
      · have hc := T.passed1 (i := m) (p := 1493) (q := 1492) (r := 1143) (u := 1483) hm.le h (by decide) (by omega) (by decide) t3 t3' (by decide)
        rw [e1, k1]
        refine pair_none (x := .binary (.xor 64) (.var 11964) overT) hX rfl hstep ?_
        by_contra h0
        rw [Term.eval, op_ne, ite_eq_left (by simpa [Term.eval] using h0)] at hc; cases hc

/-- **Behind its wait for a slice of a block of rows a loader has heard of the slice's task**, of both blocks of the pair that had it: in a task of the second matrix, at step `j` of its loop (`ρ 123809`), of the add at line 4918. -/
theorem slice_heard {t : Thread k} {i n b s j' : Nat} {e : W.E} {y : Ev Loc} (he : W.H.ev e = .own t (t, i) j' y) (hc : W.H.tcgen05 e = false) (hpc : 1494 ≤ W.pc t i ∧ W.pc t i < 1534) (hn : rnd W t i = n + 1) (hb : Job W t.1 n 2 b s) {r : Nat} (hr : r < 2) :
    ∃ (c' n' : Nat) (u : Thread k) (iu ju : Nat) (a : W.E) (yu : Ev Loc), Job W c' n' 1 b (W.ρ t i 123809) ∧ ld u.1 = ld c' ∧ rk u = r ∧ wp u = 8 ∧ rnd W u iu = n' + 1 ∧ W.pc u iu = 4918 ∧ W.H.ev a = .own u (u, iu) ju yu ∧ W.H.BasePath a e := by
  obtain ⟨_, _, _, e1, hr', -⟩ := own_pos he
  cases e1
  have hi := (List.getElem?_eq_some_iff.1 hr').1
  have hp := past_of he
  have T := W.way t
  -- where the wait was passed
  obtain ⟨j, g1, g2, g3⟩ : ∃ j ≤ i, W.pc t j = 1494 ∧ ∀ m, j < m → m ≤ i → 1495 ≤ W.pc t m ∧ W.pc t m < 1534 := by
    rcases Nat.lt_or_eq_of_le hpc.1 with h | h
    · obtain ⟨j, g1, g2, g3⟩ := T.since_dom loop_heads.2.2.2.2.1 hi.le (show within _ (W.pc t i) = true by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; omega) (T.pc_lt hi)
      exact ⟨j, g1.le, g2, fun m h1 h2 => by
        have := g3 m h1 h2
        simpa only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] using this⟩
    · exact ⟨i, le_rfl, h.symm, fun m h1 h2 => by omega⟩
  have hjl : j < (W.runs t).length := by omega
  have hin : ∀ m, j ≤ m → m ≤ i → 1472 ≤ W.pc t m ∧ W.pc t m < 1534 := fun m h1 h2 => by
    rcases Nat.lt_or_eq_of_le h1 with h3 | h3
    · have := g3 m h3 h2; omega
    · subst h3; omega
  obtain ⟨k1, k2⟩ := in_loop g1 hi.le hin
  have k3 : W.ρ t i 123809 = W.ρ t j 123809 := T.hold (H := 1472) (fun q hq ho => by
    have := List.all_eq_true.1 loop_owners.2.1 q (List.mem_range.2 hq); rw [ho] at this; simpa using this) (by decide) g1 hi.le fun q h1 h2 h3 => by
    have := g3 q h1 h2; change W.pc t q = 1472 at h3; omega
  -- its task
  obtain ⟨⟨u0, iu0, b0⟩, ⟨u4, iu4, b4⟩, -⟩ := hb
  obtain ⟨n0, v0, iv0, a1, a2⟩ := la_word (p := 1379) (x := 0) (by simp) hi hp (by omega)
  obtain ⟨n4, v4, iv4, a3, a4⟩ := la_word (p := 1380) (x := 4) (by simp) hi hp (by omega)
  obtain rfl : n = n0 := by omega
  obtain rfl : n = n4 := by omega
  have hk : W.ρ t i 11132 = 2 := a2.eq b0
  have hbk : W.ρ t i 11140 = b := a4.eq b4
  obtain ⟨S1, S2⟩ := (keeps j hjl (hp.mono g1)).2 g2
  have S2 := S2 (by rw [← k2]; exact hk)
  have h16 := step_low hjl (hp.mono g1) (by omega)
  obtain ⟨w, u, m, s', f1, f2, ⟨n', l1, l2, l3⟩, i1, f3, e1, j1, y1, f4, f5, f6⟩ := S1 (2 * W.ρ t j 123809 + r) (by omega) (by
    rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
    · exact S2.1
    · exact S2.2)
  have hru := rk_lt u
  obtain rfl : s' = W.ρ t j 123809 := by omega
  obtain ⟨hpu, x, z, hw⟩ := f1
  rw [← k1, hbk] at l3
  exact ⟨u.1, n', u, m, 0, w, _, by rw [k3]; exact l3, rfl, by omega, l1, l2, hpu, hw, f6.trans (path f4 he (.inl (by omega)) f5 hc)⟩
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.slice_heard
