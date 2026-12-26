import Kernels.MegaMoe.MidB

/-! # Behind each mark that a loader has read there is its fence -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat}

theorem line1493 : line 1493 = (none, .fence (.proxy (.sp .global))) := rfl

namespace World
/-- Thread `t` has heard, before record `i`, of mark `q` on its block's word, and fenced since. -/
def Fenced (W : World k d C) (t : Thread k) (i q : Nat) : Prop := ∃ w u m s, W.MarkAt (W.ρ t i 11140) w u m ∧ 2 * s + rk u = q ∧ (∃ n', wp u = 8 ∧ rnd W u m = n' + 1 ∧ Job W u.1 n' 1 (W.ρ t i 11140) s) ∧ ∃ i1 < i, ∃ f : W.E, W.H.ev f = .own t (t, i1) 0 (.fence (.proxy (.sp .global))) ∧ W.H.BasePath w f

/-- **The marks that the loop keeps are fenced.** -/
theorem keeps_fenced {t : Thread k} {i0 j0 : Nat} {e0 : W.E} {y0 : Ev Loc} (he : W.H.ev e0 = .own t (t, i0) j0 y0) : ∀ i ≤ i0,
    (W.pc t i = 1472 → ∀ q < 32, (W.ρ t i 123811).testBit q = false → W.Fenced t i q) ∧ (W.pc t i = 1494 → ∀ q < 32, (W.ρ t i 124320).testBit q = false → W.Fenced t i q) := by
  have hi0 : i0 < (W.runs t).length := by obtain ⟨_, _, _, e, hr, -⟩ := own_pos he; cases e; exact (List.getElem?_eq_some_iff.1 hr).1
  have hp0 := past_of he
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro hii
  have hi : i < (W.runs t).length := by omega
  have hp := hp0.mono hii
  have T := W.way t
  obtain ⟨p1, p2, c1, c2, a1, a2, a3, a4, -⟩ := loop_edges
  obtain ⟨h1, h2, h3, h4, d1, -⟩ := loop_heads
  have mono : ∀ {j q}, j ≤ i → (∀ m, j ≤ m → m ≤ i → 1472 ≤ W.pc t m ∧ W.pc t m < 1534) → W.Fenced t j q → W.Fenced t i q := fun {j q} hj hr ⟨w, u, m, s, g1, g2, g5, i1, g3, g4⟩ =>
    ⟨w, u, m, s, by rw [(in_loop hj hi.le hr).1]; exact g1, g2, by rw [(in_loop hj hi.le hr).1]; exact g5, i1, by omega, g4⟩
  have before : ∀ {q}, W.pc t i = q → q ≠ 0 → ∃ m, i = m + 1 := fun h h0 => by
    cases i with
    | zero => exact absurd (T.pc0.symm.trans h).symm h0
    | succ m => exact ⟨m, rfl⟩
  refine ⟨fun hpc q hq hb => ?_, fun hpc q hq hb => ?_⟩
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
      refine mono (by omega) (fun n h1 h2 => ?_) ((ih j (by omega) (by omega)).2 g2 q hq hb)
      rcases Nat.lt_or_eq_of_le h2 with h3 | h3
      · rcases Nat.lt_or_eq_of_le h1 with h4 | h4
        · have := hin n h4 (by omega); omega
        · subst h4; omega
      · rw [h3]; omega
  · obtain ⟨m, rfl⟩ := before hpc (by decide)
    have hm : m < (W.runs t).length := by omega
    have hpr := came_from W hm hpc (by decide) c2
    rw [p2] at hpr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
    -- without a wait: what the head had
    have head : ∀ {p}, W.pc t m = p → p = 1473 ∨ p = 1478 → W.ρ t (m + 1) 124320 = W.ρ t m 123811 → W.Fenced t (m + 1) q := fun {p} h hp' e1 => by
      have hh : headOf p = 1472 := by rcases hp' with rfl | rfl <;> assumption
      obtain ⟨s1, s2⟩ := T.stretch hm.le h (by rcases hp' with rfl | rfl <;> decide)
      obtain ⟨g1, g⟩ := at_head W hm.le h (by rcases hp' with rfl | rfl <;> decide) hh (by omega)
      rw [e1, g 123811 (.inl (by decide))] at hb
      refine mono (by omega) (fun n h1 h2 => ?_) ((ih (m - (p - 1472)) (by omega) (by omega)).1 g1 q hq hb)
      rcases Nat.lt_or_eq_of_le h2 with h3 | h3
      · have := s2 (m - n) (by rw [hh]; omega)
        rw [show m - (m - n) = n by omega] at this
        change W.pc t n = _ at this; omega
      · rw [h3]; omega
    rcases hpr with h | h | h
    · exact head h (.inl rfl) (edge_far W hm h hpc rfl a3 (by decide))
    · exact head h (.inr rfl) (edge_far W hm h hpc rfl a4 (by decide))
    · obtain ⟨w, u, m', s, g1, g2, g3, i1, g4, e, j, y, g5, g6, g7⟩ := ((keeps (m + 1) hi hp).2 hpc).1 q hq hb
      obtain ⟨f, hf⟩ := fence_there he (show m < i0 by omega) ((congrArg line h).trans line1493)
      refine ⟨w, u, m', s, g1, g2, g3, m, by omega, f, hf, ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ g4) with h5 | h5
      · exact g7.trans (path g5 hf (.inl h5) g6 (by simp [Exec.tcgen05, hf]))
      · subst h5
        have hr := List.getElem?_eq_getElem hm
        have N := W.nx hr
        have hv := valid_of_ev hf (by simp) hr
        obtain ⟨told, pick, h7⟩ := N.step_of ((congrArg line h).trans line1493) hv
        have hrc : (W.runs t)[i1].own = [[.fence (.proxy (.sp .global))]] := by rw [← (Prod.mk.inj (Option.some.inj h7)).1]
        obtain ⟨_, n, rc', q1, q2, q3⟩ := own_pos g5
        cases q1
        obtain rfl := Option.some.inj (hr.symm.trans q2)
        rw [hrc] at q3
        obtain ⟨st, q4, q5⟩ := Option.bind_eq_some_iff.1 q3
        have hj0 : j = 0 := by have := (List.getElem?_eq_some_iff.1 q4).1; simpa using this
        subst hj0
        rwa [← own_one hr (by rw [hrc]; rfl) g5 hf]

/-- **Behind its wait for a slice a loader has heard of the slice's mark and fenced**, before a copy that it starts there. -/
theorem slice_fenced {t : Thread k} {i j' : Nat} {e : W.E} {y : Ev Loc} (he : W.H.ev e = .own t (t, i) j' y) (hc : W.H.tcgen05 e = false) (hpc : 1494 ≤ W.pc t i ∧ W.pc t i < 1534) (hk : W.ρ t i 11132 = 2) {r : Nat} (hr : r < 2) :
    ∃ (n' : Nat) (u : Thread k) (iu ju : Nat) (a f : W.E) (yu : Ev Loc) (m : Nat), Job W u.1 n' 1 (W.ρ t i 11140) (W.ρ t i 123809) ∧ rk u = r ∧ wp u = 8 ∧ rnd W u iu = n' + 1 ∧ W.pc u iu = 4918 ∧ W.H.ev a = .own u (u, iu) ju yu ∧
      W.H.ev f = .own t (t, m) 0 (.fence (.proxy (.sp .global))) ∧ W.H.BasePath a f ∧ W.H.BasePath f e := by
  have hi : i < (W.runs t).length := by obtain ⟨_, _, _, e, hr, -⟩ := own_pos he; cases e; exact (List.getElem?_eq_some_iff.1 hr).1
  have hp := past_of he
  have T := W.way t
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
  have S2 := ((keeps j hjl (hp.mono g1)).2 g2).2 (by rw [← k2]; exact hk)
  have h16 := step_low hjl (hp.mono g1) (by omega)
  obtain ⟨w, u, m, s', f1, f2, ⟨n', l1, l2, l3⟩, i1, f3, f, f4, f5⟩ := (keeps_fenced he j g1).2 g2 (2 * W.ρ t j 123809 + r) (by omega) (by
    rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
    · exact S2.1
    · exact S2.2)
  have hru := rk_lt u
  obtain rfl : s' = W.ρ t j 123809 := by omega
  obtain ⟨hpu, x, z, hw⟩ := f1
  exact ⟨n', u, m, 0, w, f, _, i1, by rw [k3, k1]; exact l3, by omega, l1, l2, hpu, hw, f4, f5, path f4 he (.inl (by omega)) (by simp [Exec.tcgen05, f4]) hc⟩
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.slice_fenced
