import Kernels.MegaMoe.TailB
import Kernels.MegaMoe.TailV

/-! # A round copies a row where the row has an expert, and only there -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {t : Thread k} {i i0 : Nat}

/-- Where the lines of a round with a row are. -/
theorem RowWay.lines (R : RowWay W t i0 i) (h0 : i0 + 263 + (W.pc t i - 5806) = i) (hc : W.pc t i ∈ outLs) {j : Nat} (h1 : i0 ≤ j) (h2 : j ≤ i) : 5509 ≤ W.pc t j ∧ W.pc t j < 5872 := by
  have hr := (by decide : ∀ p ∈ outLs, 5806 < p ∧ p ≤ 5871) _ hc
  rcases Nat.lt_or_ge j (i0 + 78) with h3 | h3
  · have := R.first (j - i0) (by omega) (by omega); rw [show i0 + (j - i0) = j by omega] at this; omega
  rcases Nat.lt_or_ge j (i0 + 263) with h4 | h4
  · have := R.second (j - i0 - 78) (by omega) (by omega); rw [show i0 + 78 + (j - i0 - 78) = j by omega] at this; omega
  · have := R.third (j - i0 - 263) (by omega) (by omega); rw [show i0 + 263 + (j - i0 - 263) = j by omega] at this; omega
theorem NoWay.lines (R : NoWay W t i0 i) (h0 : i0 + 66 + (W.pc t i - 5806) = i) (hc : W.pc t i ∈ outLs) {j : Nat} (h1 : i0 ≤ j) (h2 : j ≤ i) : 5479 ≤ W.pc t j ∧ W.pc t j < 5872 := by
  have hr := (by decide : ∀ p ∈ outLs, 5806 < p ∧ p ≤ 5871) _ hc
  rcases Nat.eq_or_lt_of_le h1 with rfl | h3
  · have := R.test; omega
  rcases Nat.lt_or_ge j (i0 + 66) with h4 | h4
  · have := R.first (j - i0 - 1) (by omega) (by omega); rw [show i0 + 1 + (j - i0 - 1) = j by omega] at this; omega
  · have := R.third (j - i0 - 66) (by omega) (by omega); rw [show i0 + 66 + (j - i0 - 66) = j by omega] at this; omega

namespace World
/-- Past the loop's head a lane's row stays, and so does each count of the lines before. -/
theorem row_stays {j : Nat} (hi : i ≤ (W.runs t).length) (hj : j ≤ i) (h : ∀ m, j ≤ m → m ≤ i → 5454 < W.pc t m ∧ W.pc t m < 5872) : W.ρ t i 160416 = W.ρ t j 160416 := by
  refine (W.way t).hold (H := 5454) (v := 160416) (fun q hq ho => ?_) (by decide) hj hi fun m h1 h2 => ?_
  · have := List.all_eq_true.1 own5454 q (List.mem_range.2 hq)
    rw [ho] at this; simpa using this
  · have := h m (by omega) h2; change W.pc t m ≠ _; omega

/-- The ballot's answer up to the copy. -/
theorem ballot_said (hi : i < (W.runs t).length) (hp : W.Past t i) (hr : 5464 ≤ W.pc t i ∧ W.pc t i < 5514) : W.ρ t i 43804 = if C.expert (W.ρ t i 160416) < 16 then 1 else 0 := by
  have T := W.way t
  obtain ⟨j, h1, h2, h3⟩ := T.since_dom vote_dom.1 hi.le (by change within _ (W.pc t i) = true; simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; omega) (T.pc_lt hi)
  have h2 : W.pc t j = 5463 := h2
  have h3 : ∀ m, j < m → m ≤ i → 5464 ≤ W.pc t m ∧ W.pc t m < 5514 := fun m a b => by
    have := h3 m a b
    change within _ (W.pc t m) = true at this
    simpa only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] using this
  have e1 : W.ρ t i 43804 = W.ρ t (j + 1) 43804 := T.hold_ans (K := 5463) (k := 0) (by decide) (by decide) h1 hi.le fun m a b => by
    have := h3 m a (by omega); change W.pc t m ≠ _; omega
  have e2 : W.ρ t i 160416 = W.ρ t j 160416 := row_stays hi.le h1.le fun m a b => by
    rcases Nat.eq_or_lt_of_le a with rfl | a
    · omega
    · have := h3 m a b; omega
  rw [e1, e2, vote_is (by omega) (hp.mono h1) h2]

theorem row_has (hi : i < (W.runs t).length) (hp : W.Past t i) (h0 : i0 + 263 + (W.pc t i - 5806) = i) (hc : W.pc t i ∈ outLs) (R : RowWay W t i0 i) : C.expert (W.ρ t i 160416) < 16 := by
  have h1 : W.pc t i0 = 5509 := R.first 0 (by omega) (by omega)
  have h2 := ballot_said (show i0 < _ by omega) (hp.mono (by omega)) (by omega)
  rw [late_one (show i0 < _ by omega) (hp.mono (by omega)) (by omega), ← row_stays hi.le (show i0 ≤ i by omega) fun m a b => by have := R.lines h0 hc a b; omega] at h2
  by_contra h
  rw [ite_eq_right h] at h2; cases h2
theorem row_hasnt (hi : i < (W.runs t).length) (hp : W.Past t i) (h0 : i0 + 66 + (W.pc t i - 5806) = i) (hc : W.pc t i ∈ outLs) (R : NoWay W t i0 i) : ¬C.expert (W.ρ t i 160416) < 16 := by
  have h1 := R.test
  have h2 := ballot_said (show i0 < _ by omega) (hp.mono (by omega)) (by omega)
  have h3 := (took_br (show i0 < _ by omega) h1 late_tests.1.1 late_tests.1.2).1 (by have := R.first 0 (by omega) (by omega); rw [show i0 + 1 + 0 = i0 + 1 by omega] at this; rw [this]; decide)
  rw [← row_stays hi.le (show i0 ≤ i by omega) fun m a b => by have := R.lines h0 hc a b; omega] at h2
  intro h
  rw [ite_eq_left h] at h2
  simp only [Term.eval, op_eq, h2] at h3; exact h3 rfl
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.row_has
#print axioms Lachesis.MegaMoe.World.row_hasnt
