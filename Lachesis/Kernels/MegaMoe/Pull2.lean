import Kernels.MegaMoe.Pull

/-! # A lane's place is one of its expert's -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat}

/-- What holds at the heads of the scan; what it says of a total holds if whoever waits for one reads it. -/
structure Scan (W : World k d C) (N : Nat → Nat) (t : Thread k) (i : Nat) : Prop where
  b : W.pc t i ∈ [395, 399, 416, 616] → KB N (Whole W N) (ln t) (W.ρ t i)
  c : W.pc t i = 399 → KC N (W.ρ t i)
  d : W.pc t i ∈ [416, 616, 629, 630] → KD N (W.ρ t i)
  e : W.pc t i ∈ [616, 629, 630] → W.ρ t i 105632 ≤ 15
  f : W.pc t i = 629 → Whole W N → W.ρ t i 109472 = lane0 N (ln t) (W.ρ t i 105632)
  g : W.pc t i = 630 → Whole W N → W.ρ t i 109729 = lane0 N (ln t) (W.ρ t i 105632)

/-- A number of `KB`, `KC`, `KD` is one of these. -/
theorem KB.cong {ok : Prop} {l : Nat} {ρ ρ' : Valuation} (h : KB N ok l ρ) (he : ∀ v ∈ [105121, 105122, 105128, 105130, 105131, 105132], ρ' v = ρ v) : KB N ok l ρ' := by
  unfold KB at *
  rw [he 105121 (by simp), he 105122 (by simp), he 105128 (by simp), he 105130 (by simp), he 105131 (by simp), he 105132 (by simp)]; exact h
theorem KD.cong {ρ ρ' : Valuation} (h : KD N ρ) (he : ∀ v ∈ [105121, 105632, 105633, 105634], ρ' v = ρ v) : KD N ρ' := by
  unfold KD at *
  rw [he 105121 (by simp), he 105632 (by simp), he 105633 (by simp), he 105634 (by simp)]; exact h

namespace World
/-- Numbers of heads not come to stay. -/
theorem stays (W : World k d C) {t : Thread k} {j v H : Nat} (hj : j < (W.runs t).length) (hv : 100000 ≤ v) (ho : ((List.range len).all fun p => !ownBy p v || Nat.beq p H) = true) (h : W.pc t (j + 1) ≠ H) : W.ρ t (j + 1) v = W.ρ t j v :=
  by_contra fun hc => h (head_change W hj hv ho hc)
end World
theorem own395 : ([105121, 105122, 105128, 105130, 105131, 105132].all fun v => (List.range len).all fun p => !ownBy p v || Nat.beq p 395) = true := by decide +kernel
theorem own416 : ([105632, 105633, 105634].all fun v => (List.range len).all fun p => !ownBy p v || Nat.beq p 416) = true := by decide +kernel

namespace World
theorem scan_ok (TN : Lanes W N) {t : Thread k} : ∀ i ≤ (W.runs t).length, W.Past t i → Scan W N t i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro hi hp
  have T := W.way t
  have hcum := cum_le N TN.small
  have hln32 := ln_lt t
  -- a step back to the head of the line before
  cases i with
  | zero =>
    have h0 : W.pc t 0 = 0 := T.pc0
    exact ⟨fun h => absurd h (by rw [h0]; decide), fun h => absurd h (by rw [h0]; decide), fun h => absurd h (by rw [h0]; decide), fun h => absurd h (by rw [h0]; decide), fun h => absurd h (by rw [h0]; decide), fun h => absurd h (by rw [h0]; decide)⟩
  | succ j =>
  have hj : j < (W.runs t).length := hi
  have hpj := hp.mono (Nat.le_succ j)
  have back : ∀ {p q}, W.pc t j = p → headOf p = q → p < len → ∃ m ≤ j, W.pc t m = q ∧ (∀ v, 100000 ≤ v → W.ρ t j v = W.ρ t m v) ∧ Scan W N t m := fun {p q} h1 h2 h3 => by
    have hle : q ≤ p := by have := (T.stretch hj.le h1 h3); rw [← h2]; exact headOf_le p
    rcases Nat.lt_or_eq_of_le hle with h4 | h4
    · obtain ⟨g1, g⟩ := at_head W hj.le h1 h3 h2 h4
      exact ⟨j - (p - q), by omega, g1, fun v hv => g v (.inl hv), ih _ (by omega) (by omega) (hpj.mono (by omega))⟩
    · exact ⟨j, le_rfl, by rw [h1, h4], fun _ _ => rfl, ih j (Nat.lt_succ_self j) hj.le hpj⟩
  have keep : ∀ v ∈ [105121, 105122, 105128, 105130, 105131, 105132], W.pc t (j + 1) ≠ 395 → W.ρ t (j + 1) v = W.ρ t j v := fun v hv h =>
    stays W hj (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; omega) (List.all_eq_true.1 own395 v hv) h
  have keep' : ∀ v ∈ [105632, 105633, 105634], W.pc t (j + 1) ≠ 416 → W.ρ t (j + 1) v = W.ρ t j v := fun v hv h =>
    stays W hj (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; omega) (List.all_eq_true.1 own416 v hv) h
  have only : ∀ q, W.pc t (j + 1) = q → q ∉ [395, 399, 416, 616, 629, 630] → Scan W N t (j + 1) := fun q h1 h2 => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h2
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> simp only [List.mem_cons, List.not_mem_nil, or_false, h1] at h <;> omega
  obtain ⟨p1, p2, p3, p4, p5, p6, -, -, -, q1, q2, q3, q4, q5, q6, q7, q8, q9, -, -, -⟩ := pull_heads
  by_cases hq : W.pc t (j + 1) ∈ [395, 399, 416, 616, 629, 630]
  swap
  · exact only _ rfl hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with hq | hq | hq | hq | hq | hq
  · -- 395
    have hpr := came_from W hj hq (by decide) (by decide +kernel)
    rw [p1] at hpr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
    refine ⟨fun _ => ?_, fun h => absurd h (by rw [hq]; decide), fun h => absurd h (by rw [hq]; decide), fun h => absurd h (by rw [hq]; decide), fun h => absurd h (by rw [hq]; decide), fun h => absurd h (by rw [hq]; decide)⟩
    rcases hpr with h | h
    · obtain ⟨a1, a2, a3, a4, a5⟩ := pull1
      have e1 := edge_far W hj h hq rfl a1 (by decide)
      have e2 : W.ρ t (j + 1) 105122 = 4294967295 := edge_far W hj h hq rfl a2 rfl
      have e3 : W.ρ t (j + 1) 105128 = 0 := edge_far W hj h hq rfl a3 rfl
      have e4 : W.ρ t (j + 1) 105130 = 4294967295 := edge_far W hj h hq rfl a4 rfl
      have e5 : W.ρ t (j + 1) 105132 = 0 := edge_far W hj h hq rfl a5 rfl
      have hf := (fit hj.le hpj (by rw [h]; decide)).1
      have hc : W.ρ t j 3 < 148 := by
        rw [(T.inv hj.le).2.2 3 (by decide)]
        change ((env k d t).start.regs _).getD 0 < _
        rw [W.set.initial t]; exact W.set.cta t
      have h284 : W.ρ t j 284 = wp t := hf.base 284 rfl
      have hw := W.wp_lt t
      simp only [Term.eval, h284, op_add, op_mov, op_shl _ _ _ (show 2 ≤ 32 by decide) (show 2 < 2 ^ 32 by decide)] at e1
      exact ⟨by rw [e1]; omega, by rw [e5]; exact Nat.zero_le _, .inl ⟨e2, e3, e4⟩⟩
    · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := pull2
      have e1 := edge_far W hj h hq rfl a1 (by decide)
      have e2 := edge_far W hj h hq rfl a2 (by decide)
      have e3 := edge_far W hj h hq rfl a3 (by decide)
      have e4 := edge_far W hj h hq rfl a4 (by decide)
      have e5 := edge_far W hj h hq rfl a5 (by decide)
      have e6 := edge_far W hj h hq rfl a6 (by decide)
      obtain ⟨m, hm, hK, hs⟩ := T.since_dom pull_doms.2.1 hj.le (by rw [show (W.st t j).pc = 851 from h]; decide) (T.pc_lt hj)
      have hK : W.pc t m = 630 := hK
      have K := ih m (by omega) (by omega) (hpj.mono (by omega))
      have k1 := held_own W (v := 105121) (H := 395) (by simp) hm.le hj.le hs (by decide)
      have k2 := held_own W (v := 105632) (H := 416) (by simp) hm.le hj.le hs (by decide)
      have k3 := held_own W (v := 105633) (H := 416) (by simp) hm.le hj.le hs (by decide)
      have k4 := held_own W (v := 105634) (H := 416) (by simp) hm.le hj.le hs (by decide)
      have k5 := held_own W (v := 109729) (H := 630) (by simp) hm.le hj.le hs (by decide)
      have h15 := K.e (by rw [hK]; decide)
      obtain ⟨d1, d2, d3, d4⟩ := K.d (by rw [hK]; decide) h15
      have hg := K.g hK
      have hc := hcum (W.ρ t m 105632 + 1) (by omega)
      simp only [Term.eval, op_add, op_mov, k1, k2, k3, k4, k5] at e1 e2 e3 e4 e5 e6
      refine ⟨by rw [e1]; omega, by rw [e1, e5]; omega, .inr ⟨by rw [e2]; exact h15, by rw [e2, e4], by rw [e2, e3]; exact d4, by rw [e2, e3, e5]; exact d3, fun ok => by rw [e6, e2]; exact hg ok⟩⟩
  · -- 399
    have hpr := came_from W hj hq (by decide) (by decide +kernel)
    rw [p2] at hpr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
    have kp := keep 105121 (by simp) (by rw [hq]; decide)
    obtain ⟨a1, a2, a3, a4⟩ := pull3
    rcases hpr with h | h
    · obtain ⟨m, hm, g1, g2, K⟩ := back h q1 (by decide)
      have KB0 := K.b (by rw [g1]; decide)
      have KB1 : KB N (Whole W N) (ln t) (W.ρ t (j + 1)) := KB0.cong fun v hv => by
        rw [keep v hv (by rw [hq]; decide)]; exact g2 v (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; omega)
      refine ⟨fun _ => KB1, fun _ => ?_, fun h => absurd h (by rw [hq]; decide), fun h => absurd h (by rw [hq]; decide), fun h => absurd h (by rw [hq]; decide), fun h => absurd h (by rw [hq]; decide)⟩
      have e1 := edge_far W hj h hq rfl a1 (by decide)
      have e2 := edge_far W hj h hq rfl a2 (by decide)
      simp only [Term.eval, op_mov] at e1 e2
      have hb := T.passed1 (i := j) (p := 398) (q := 396) (r := 295) (u := 416) hj.le h (by decide) (by omega) (by decide) pull_tests.2.1.1 pull_tests.2.1.2 (by decide)
      simp only [Term.eval, op_lt] at hb
      obtain ⟨b1, b2, b3⟩ := KB0
      rw [← g2 105121 (by decide), ← g2 105132 (by decide), ← g2 105122 (by decide), ← g2 105128 (by decide), ← g2 105130 (by decide), ← g2 105131 (by decide)] at *
      have hnl : ¬ W.ρ t j 105121 % 2 ^ 32 < W.ρ t j 105128 % 2 ^ 32 := fun h => by rw [ite_eq_left h] at hb; cases hb
      have h28 : W.ρ t j 105128 ≤ 17280 := by
        rcases b3 with ⟨-, h, -⟩ | ⟨h, -, h', -⟩
        · rw [h]; decide
        · exact h'.trans (hcum _ (by omega))
      refine ⟨by rw [e1, kp]; omega, ?_⟩
      rw [e1, e2]
      rcases b3 with ⟨h1, h2, -⟩ | ⟨h1, -, h3, -⟩
      · exact .inl ⟨h1, h2⟩
      · exact .inr ⟨h1, h3⟩
    · obtain ⟨m, hm, g1, g2, K⟩ := back h q2 (by decide)
      have KB1 : KB N (Whole W N) (ln t) (W.ρ t (j + 1)) := (K.b (by rw [g1]; decide)).cong fun v hv => by
        rw [keep v hv (by rw [hq]; decide)]; exact g2 v (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; omega)
      refine ⟨fun _ => KB1, fun _ => ?_, fun h => absurd h (by rw [hq]; decide), fun h => absurd h (by rw [hq]; decide), fun h => absurd h (by rw [hq]; decide), fun h => absurd h (by rw [hq]; decide)⟩
      have e1 := edge_far W hj h hq rfl a3 (by decide)
      have e2 := edge_far W hj h hq rfl a4 (by decide)
      simp only [Term.eval, op_mov, op_add] at e1 e2
      have hb := (took_br hj h pull_tests.2.2.2.1.1 pull_tests.2.2.2.1.2).1 (by rw [hq]; decide)
      have hx := T.passed1 (i := j) (p := 415) (q := 402) (r := 297) (u := 416) hj.le h (by decide) (by omega) (by decide) pull_tests.2.2.1.1 pull_tests.2.2.1.2 (by decide)
      simp only [Term.eval, op_ge, op_mov, op_add] at hb
      simp only [Term.eval, op_gt, op_add] at hx
      obtain ⟨c1, c2⟩ := K.c g1
      rw [← g2 105121 (by decide), ← g2 105377 (by decide), ← g2 105376 (by decide)] at *
      have h15 : (W.ρ t j 105376 + 1) % 2 ^ 32 ≤ 15 := by
        by_contra hc; rw [ite_eq_left (by omega)] at hx; cases hx
      have h10 := told410 TN hj hpj h (by omega) (by decide) h15 (by decide)
      have hge : (W.ρ t j 3380 + W.ρ t j 105377) % 2 ^ 32 % 2 ^ 32 ≤ W.ρ t j 105121 % 2 ^ 32 := by
        by_contra hc; rw [ite_eq_right hc] at hb; exact hb rfl
      have hp2 : W.ρ t j 105121 ≤ 20000 := by have := KB1.1; rw [kp] at this; exact this
      have hNe := TN.each _ (show (W.ρ t j 105376 + 1) % 2 ^ 32 < 16 by omega)
      refine ⟨by rw [e1, kp]; omega, .inr ⟨by rw [e2]; exact h15, ?_⟩⟩
      rw [e1, e2, h10]
      have hs : cum N ((W.ρ t j 105376 + 1) % 2 ^ 32 + 1) = cum N ((W.ρ t j 105376 + 1) % 2 ^ 32) + N ((W.ρ t j 105376 + 1) % 2 ^ 32) := by
        simp only [cum, nOf]; rw [ite_eq_left (by omega)]
      rw [hs]
      have hz : W.ρ t j 105377 ≤ cum N ((W.ρ t j 105376 + 1) % 2 ^ 32) := by
        rcases c2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h2]; exact Nat.zero_le _
        · rw [Nat.mod_eq_of_lt (by omega)]; exact h2
      exact (Nat.mod_le ..).trans (by omega)
  · -- 416
    have hpr := came_from W hj hq (by decide) (by decide +kernel)
    rw [p3] at hpr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
    have kp := keep 105121 (by simp) (by rw [hq]; decide)
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := pull4
    rcases hpr with h | h | h
    · obtain ⟨m, hm, g1, g2, K⟩ := back h q3 (by decide)
      have KB0 := K.b (by rw [g1]; decide)
      have KB1 : KB N (Whole W N) (ln t) (W.ρ t (j + 1)) := KB0.cong fun v hv => by
        rw [keep v hv (by rw [hq]; decide)]; exact g2 v (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; omega)
      refine ⟨fun _ => KB1, fun h => absurd h (by rw [hq]; decide), fun _ => ?_, fun h => absurd h (by rw [hq]; decide), fun h => absurd h (by rw [hq]; decide), fun h => absurd h (by rw [hq]; decide)⟩
      have e1 : W.ρ t (j + 1) 105634 = W.ρ t j 105132 := edge_far W hj h hq rfl a1 (by decide)
      have e2 : W.ρ t (j + 1) 105633 = W.ρ t j 105128 := edge_far W hj h hq rfl a2 (by decide)
      have e3 : W.ρ t (j + 1) 105632 = W.ρ t j 105130 := edge_far W hj h hq rfl a3 (by decide)
      have hb := (took_br hj h pull_tests.2.1.1 pull_tests.2.1.2).1 (by rw [hq]; decide)
      simp only [Term.eval, op_lt] at hb
      obtain ⟨b1, b2, b3⟩ := KB0
      rw [← g2 105121 (by decide), ← g2 105132 (by decide), ← g2 105122 (by decide), ← g2 105128 (by decide), ← g2 105130 (by decide), ← g2 105131 (by decide)] at *
      have hl : W.ρ t j 105121 % 2 ^ 32 < W.ρ t j 105128 % 2 ^ 32 := by
        by_contra hc; rw [ite_eq_right hc] at hb; exact hb rfl
      intro h15
      rcases b3 with ⟨-, h2, -⟩ | ⟨h1, h2, h3, h4, -⟩
      · rw [h2] at hl; exact absurd hl (Nat.not_lt_zero _)
      · have hc := hcum _ (show W.ρ t j 105122 + 1 ≤ 16 by omega)
        rw [e1, e2, e3, kp, h2]
        exact ⟨b2, by omega, h4, h3⟩
    · obtain ⟨m, hm, g1, g2, K⟩ := back h q4 (by decide)
      have KB1 : KB N (Whole W N) (ln t) (W.ρ t (j + 1)) := (K.b (by rw [g1]; decide)).cong fun v hv => by
        rw [keep v hv (by rw [hq]; decide)]; exact g2 v (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; omega)
      refine ⟨fun _ => KB1, fun h => absurd h (by rw [hq]; decide), fun _ => ?_, fun h => absurd h (by rw [hq]; decide), fun h => absurd h (by rw [hq]; decide), fun h => absurd h (by rw [hq]; decide)⟩
      have e3 := edge_far W hj h hq rfl a4 (by decide)
      have hb := (took_br hj h pull_tests.2.2.1.1 pull_tests.2.2.1.2).1 (by rw [hq]; decide)
      simp only [Term.eval, op_gt, op_add] at hb e3
      intro h15
      rw [e3] at h15
      rw [ite_eq_right (by omega)] at hb; exact absurd rfl hb
    · obtain ⟨m, hm, g1, g2, K⟩ := back h q2 (by decide)
      have KB1 : KB N (Whole W N) (ln t) (W.ρ t (j + 1)) := (K.b (by rw [g1]; decide)).cong fun v hv => by
        rw [keep v hv (by rw [hq]; decide)]; exact g2 v (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; omega)
      refine ⟨fun _ => KB1, fun h => absurd h (by rw [hq]; decide), fun _ => ?_, fun h => absurd h (by rw [hq]; decide), fun h => absurd h (by rw [hq]; decide), fun h => absurd h (by rw [hq]; decide)⟩
      have e1 := edge_far W hj h hq rfl a5 (by decide)
      have e2 := edge_far W hj h hq rfl a6 (by decide)
      have e3 := edge_far W hj h hq rfl a7 (by decide)
      simp only [Term.eval, op_mov, op_add] at e1 e2 e3
      have hb := (took_br hj h pull_tests.2.2.2.1.1 pull_tests.2.2.2.1.2).2 (by rw [hq]; decide)
      simp only [Term.eval, op_ge, op_mov, op_add] at hb
      obtain ⟨c1, c2⟩ := K.c g1
      rw [← g2 105121 (by decide), ← g2 105377 (by decide), ← g2 105376 (by decide)] at *
      intro h15
      rw [e3] at h15
      have h10 := told410 TN hj hpj h (by omega) (by decide) h15 (by decide)
      have hlt : W.ρ t j 105121 % 2 ^ 32 < (W.ρ t j 3380 + W.ρ t j 105377) % 2 ^ 32 % 2 ^ 32 := by
        by_contra hc; rw [ite_eq_left (by omega)] at hb; cases hb
      have hp2 : W.ρ t j 105121 ≤ 20000 := by have := KB1.1; rw [kp] at this; exact this
      have hNe := TN.each _ (show (W.ρ t j 105376 + 1) % 2 ^ 32 < 16 by omega)
      have hs : cum N ((W.ρ t j 105376 + 1) % 2 ^ 32 + 1) = cum N ((W.ρ t j 105376 + 1) % 2 ^ 32) + N ((W.ρ t j 105376 + 1) % 2 ^ 32) := by
        simp only [cum, nOf]; rw [ite_eq_left (by omega)]
      have hz : W.ρ t j 105377 ≤ cum N ((W.ρ t j 105376 + 1) % 2 ^ 32) := by
        rcases c2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h2]; exact Nat.zero_le _
        · rw [Nat.mod_eq_of_lt (show W.ρ t j 105376 + 1 < 2 ^ 32 by omega)]; exact h2
      rw [e1, e2, e3, kp, hs]
      rw [h10] at hlt ⊢
      generalize N ((W.ρ t j 105376 + 1) % 2 ^ 32) = n at *
      generalize cum N ((W.ρ t j 105376 + 1) % 2 ^ 32) = z at *
      generalize W.ρ t j 105377 = S at *
      generalize W.ρ t j 105121 = P at *
      exact ⟨c1, by omega, by omega, by omega⟩
  · -- 616
    have hpr := came_from W hj hq (by decide) (by decide +kernel)
    rw [p4, List.mem_singleton] at hpr
    obtain ⟨m, hm, g1, g2, K⟩ := back hpr q5 (by decide)
    have hb := (took_br hj hpr pull_tests.2.2.2.2.1.1 pull_tests.2.2.2.2.1.2).1 (by rw [hq]; decide)
    simp only [Term.eval, op_lt] at hb
    have hlow := exp_low (W := W) (t := t) (i := j + 1) hi hp (by rw [hq]; decide +kernel) (by rw [hq]; decide)
    have k' : ∀ v ∈ [105121, 105632, 105633, 105634], W.ρ t (j + 1) v = W.ρ t m v := fun v hv => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · rw [keep _ (by simp) (by rw [hq]; decide)]; exact g2 _ (by decide)
      · rw [keep' _ (by simp) (by rw [hq]; decide)]; exact g2 _ (by decide)
      · rw [keep' _ (by simp) (by rw [hq]; decide)]; exact g2 _ (by decide)
      · rw [keep' _ (by simp) (by rw [hq]; decide)]; exact g2 _ (by decide)
    refine ⟨fun _ => (K.b (by rw [g1]; decide)).cong fun v hv => ?_, fun h => absurd h (by rw [hq]; decide), fun _ => (K.d (by rw [g1]; decide)).cong k', fun _ => hlow, fun h => absurd h (by rw [hq]; decide), fun h => absurd h (by rw [hq]; decide)⟩
    rw [keep v hv (by rw [hq]; decide)]; exact g2 v (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; omega)
  · -- 629
    have hpr := came_from W hj hq (by decide) (by decide +kernel)
    rw [p5] at hpr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
    have fin : ∀ {p}, W.pc t j = p → headOf p = 616 → p < len → (Whole W N → W.ρ t (j + 1) 109472 = lane0 N (ln t) (W.ρ t (j + 1) 105632)) → Scan W N t (j + 1) := fun {p} h1 h2 h3 h4 => by
      obtain ⟨m, hm, g1, g2, K⟩ := back h1 h2 h3
      have k' : ∀ v ∈ [105121, 105632, 105633, 105634], W.ρ t (j + 1) v = W.ρ t m v := fun v hv => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · rw [keep _ (by simp) (by rw [hq]; decide)]; exact g2 _ (by decide)
        · rw [keep' _ (by simp) (by rw [hq]; decide)]; exact g2 _ (by decide)
        · rw [keep' _ (by simp) (by rw [hq]; decide)]; exact g2 _ (by decide)
        · rw [keep' _ (by simp) (by rw [hq]; decide)]; exact g2 _ (by decide)
      exact ⟨fun h => absurd h (by rw [hq]; decide), fun h => absurd h (by rw [hq]; decide), fun _ => (K.d (by rw [g1]; decide)).cong k', fun _ => by rw [k' _ (by simp)]; exact K.e (by rw [g1]; decide), fun _ => h4, fun h => absurd h (by rw [hq]; decide)⟩
    have hln : W.ρ t j 2 = ln t := ln_num hj.le
    rcases hpr with h | h
    · refine fin h q6 (by decide) fun _ => ?_
      have e1 : W.ρ t (j + 1) 109472 = 0 := edge_far W hj h hq rfl pull5.2.2.1 rfl
      have hb := (took_br hj h pull_tests.2.2.2.2.2.2.1.1 pull_tests.2.2.2.2.2.2.1.2).1 (by rw [hq]; decide)
      simp only [Term.eval, op_ne, op_mov, hln] at hb
      rw [e1, lane0, ite_eq_right]
      intro h0; rw [h0] at hb; exact hb (by decide)
    · refine fin h q7 (by decide) fun ok => ?_
      have e1 := edge_far W hj h hq rfl pull5.2.2.2.1 (by decide)
      have hb := T.passed1 (i := j) (p := 628) (q := 623) (r := 458) (u := 629) hj.le h (by decide) (by omega) (by decide) pull_tests.2.2.2.2.2.2.1.1 pull_tests.2.2.2.2.2.2.1.2 (by decide)
      simp only [Term.eval, op_ne, op_mov, hln] at hb
      have h0 : ln t = 0 := by
        by_contra hc; rw [ite_eq_left (by omega)] at hb; cases hb
      obtain ⟨m1, m2, m3, -⟩ := T.at_ (q := 627) hj.le h (by decide) (by omega) (by decide)
      obtain ⟨m, hm, g1, g2, K⟩ := back h q7 (by decide)
      have h15 := K.e (by rw [g1]; decide)
      have s1 := T.still' (q := 627) hj.le h (by decide) (by omega) (by decide) (t := .var 105632) (by decide)
      have s1 : W.ρ t j 105632 = W.ρ t (j - (628 - 627)) 105632 := s1
      have h9 := ok t (j - (628 - 627)) m3 (hp.mono (by omega)) m2 (by rw [← s1, g2 _ (by decide)]; exact h15)
      rw [show j - (628 - 627) + 1 = j by omega, ← s1] at h9
      simp only [Term.eval, op_cvt] at e1
      rw [e1, keep' _ (by simp) (by rw [hq]; decide), lane0, ite_eq_left h0, ← h9]
      exact cvt_low _
  · -- 630
    have hpr := came_from W hj hq (by decide) (by decide +kernel)
    rw [p6] at hpr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
    have fin : ∀ {m}, W.pc t m ∈ [616, 629] → (∀ v, 100000 ≤ v → W.ρ t j v = W.ρ t m v) → Scan W N t m → (Whole W N → W.ρ t (j + 1) 109729 = lane0 N (ln t) (W.ρ t (j + 1) 105632)) → Scan W N t (j + 1) := fun {m} g1 g2 K h4 => by
      have k' : ∀ v ∈ [105121, 105632, 105633, 105634], W.ρ t (j + 1) v = W.ρ t m v := fun v hv => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · rw [keep _ (by simp) (by rw [hq]; decide)]; exact g2 _ (by decide)
        · rw [keep' _ (by simp) (by rw [hq]; decide)]; exact g2 _ (by decide)
        · rw [keep' _ (by simp) (by rw [hq]; decide)]; exact g2 _ (by decide)
        · rw [keep' _ (by simp) (by rw [hq]; decide)]; exact g2 _ (by decide)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at g1
      exact ⟨fun h => absurd h (by rw [hq]; decide), fun h => absurd h (by rw [hq]; decide), fun _ => (K.d (by rcases g1 with g1 | g1 <;> rw [g1] <;> decide)).cong k', fun _ => by rw [k' _ (by simp)]; exact K.e (by rcases g1 with g1 | g1 <;> rw [g1] <;> decide), fun h => absurd h (by rw [hq]; decide), fun _ => h4⟩
    rcases hpr with h | h
    · obtain ⟨m, hm, g1, g2, K⟩ := back h q8 (by decide)
      refine fin (by rw [g1]; decide) g2 K fun ok => ?_
      have e1 : W.ρ t (j + 1) 109729 = W.ρ t j 105131 := edge_far W hj h hq rfl pull5.1 (by decide)
      have hb := (took_br hj h pull_tests.2.2.2.2.2.1.1 pull_tests.2.2.2.2.2.1.2).1 (by rw [hq]; decide)
      simp only [Term.eval, op_eq] at hb
      obtain ⟨-, -, b3⟩ := K.b (by rw [g1]; decide)
      have h15 := K.e (by rw [g1]; decide)
      rw [← g2 105122 (by decide), ← g2 105128 (by decide), ← g2 105130 (by decide), ← g2 105131 (by decide), ← g2 105132 (by decide)] at b3
      rw [← g2 105632 (by decide)] at h15
      have he : W.ρ t j 105122 % 2 ^ 32 = W.ρ t j 105632 % 2 ^ 32 := by
        by_contra hc; rw [ite_eq_right hc] at hb; exact hb rfl
      rw [e1, keep' _ (by simp) (by rw [hq]; decide)]
      rcases b3 with ⟨h1, -⟩ | ⟨h1, -, -, -, h5⟩
      · rw [h1] at he; omega
      · rw [h5 ok, show W.ρ t j 105122 = W.ρ t j 105632 by omega]
    · obtain ⟨m, hm, g1, g2, K⟩ := back h q9 (by decide)
      refine fin (by rw [g1]; decide) g2 K fun ok => ?_
      have e1 : W.ρ t (j + 1) 109729 = W.ρ t j 109472 := edge_far W hj h hq rfl pull5.2.1 (by decide)
      rw [e1, keep' _ (by simp) (by rw [hq]; decide), g2 _ (by decide), g2 _ (by decide)]
      exact K.f g1 ok
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.scan_ok
