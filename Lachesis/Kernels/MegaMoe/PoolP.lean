import Kernels.MegaMoe.Places5
import Kernels.MegaMoe.OwnPlan

/-! # Whose turn a place of the pool is

A place is one row's (`Seat`), a row one lane's in one turn of its warp: so whatever is written for a place, is written in the turn of the add that counts it. -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat}

theorem tail_preds : predT 846 = [829, 845] ∧ predT 849 = [681, 848] ∧ (∀ p ∈ [847, 848, 850, 851], (cutOf p).isNone) ∧ domOk 846 [(847, 849)] = true ∧ domOk 681 [(682, 849)] = true := by decide +kernel
theorem zero846 : ∀ q < len, potOk (tab [(0, 395, 0)]) [(846, 1)] q = true := tab_ok (by decide +kernel)

namespace World
/-- In a turn's body a lane's warp holds two rows, or its last one. -/
theorem holds_two {u : Thread k} {j : Nat} (hj : j < (W.runs u).length) (hb : 424 ≤ W.pc u j ∧ W.pc u j < 575 ∨ 686 ≤ W.pc u j ∧ W.pc u j < 849) (h01 : W.ρ u j 105120 ≤ 1) : W.ρ u j 105120 = 1 := by
  have T := W.way u
  have held : ∀ m, m < j → (∀ q, m < q → q ≤ j → W.pc u q ≠ 395) → W.ρ u j 105120 = W.ρ u m 105120 := fun m h1 h2 =>
    T.hold (H := 395) (fun q hq ho => by
      have := List.all_eq_true.1 (List.all_eq_true.1 turn_heads.1 105120 (by simp)) q (List.mem_range.2 hq); rw [ho] at this; simpa using this) (by decide) h1.le hj.le h2
  rcases hb with hb | hb
  · obtain ⟨m0, g1, g2, g3⟩ := T.since_dom add_doms hj.le (show within _ (W.pc u j) = true by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; omega) (T.pc_lt hj)
    have g2 : W.pc u m0 = 419 := g2
    have g4 := g3 (m0 + 1) (by omega) (by omega)
    have h := (took_br (by omega) g2 add_tests.1.1 add_tests.1.2).2 (fun h5 => by rw [show (W.st u (m0 + 1)).pc = 575 from h5] at g4; revert g4; decide)
    have k2 := held m0 g1 fun q h1 h2 h3 => by have := g3 q h1 h2; rw [show (W.st u q).pc = 395 from h3] at this; revert this; decide
    simp only [Term.eval, op_eq, ← k2] at h
    by_contra hc; rw [ite_eq_left (by omega)] at h; cases h
  · obtain ⟨m0, g1, g2, g3⟩ := T.since_dom tail_preds.2.2.2.2 hj.le (show within _ (W.pc u j) = true by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; omega) (T.pc_lt hj)
    have g2 : W.pc u m0 = 681 := g2
    have g4 := g3 (m0 + 1) (by omega) (by omega)
    have h := (took_br (by omega) g2 turn_tests.1.1 turn_tests.1.2).2 (fun h5 => by rw [show (W.st u (m0 + 1)).pc = 849 from h5] at g4; revert g4; decide)
    have k2 := held m0 g1 fun q h1 h2 h3 => by have := g3 q h1 h2; rw [show (W.st u q).pc = 395 from h3] at this; revert this; decide
    simp only [Term.eval, op_ne, ← k2] at h
    by_contra hc; rw [ite_eq_left (by omega)] at h; cases h

/-- **How a warp's turns count its rows**: two rounds of the scan to each, but behind the scan's odd round, and in the lines after a turn's last. -/
theorem turns_no (TN : Lanes W N) {t : Thread k} : ∀ i < (W.runs t).length, W.Past t i → 0 < cnt (W.st t) 395 (i + 1) →
    if cnt (W.st t) 395 (i + 1) % 2 = 1 then 2 * cnt (W.st t) 846 (i + 1) + 1 = cnt (W.st t) 395 (i + 1)
    else if 846 ≤ W.pc t i ∧ W.pc t i < 852 then 2 * cnt (W.st t) 846 (i + 1) = cnt (W.st t) 395 (i + 1) else 2 * cnt (W.st t) 846 (i + 1) + 2 = cnt (W.st t) 395 (i + 1) := by
  intro i
  induction i with
  | zero =>
    intro _ _ h
    have h0 : (W.st t 0).pc = 0 := (W.way t).pc0
    simp [cnt, h0] at h
  | succ j ih =>
  intro hi hp hon
  have T := W.way t
  have hj : j < (W.runs t).length := by omega
  have S := turns TN (j + 1) hi hp
  obtain ⟨-, s2, -⟩ := S.p hon
  have S' := turns TN j hj (hp.mono (Nat.le_succ j))
  have IH := ih hj (hp.mono (Nat.le_succ j))
  have cs : ∀ K, cnt (W.st t) K (j + 1 + 1) = cnt (W.st t) K (j + 1) + if W.pc t (j + 1) = K then 1 else 0 := fun K => rfl
  have hq := T.came (i := j) hj (T.pc_lt hi)
  change _ ∧ W.pc t j ∈ (match cutOf (W.pc t (j + 1)) with | some _ => predT (W.pc t (j + 1)) | none => [W.pc t (j + 1) - 1]) at hq
  by_cases h5 : W.pc t (j + 1) = 395
  · have hpr := came_from W hj h5 (by decide) (by decide +kernel)
    rw [pull_heads.1] at hpr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
    rw [cs 395, cs 846, ite_eq_left h5, ite_eq_right (show ¬W.pc t (j + 1) = 846 by omega), ite_eq_right (show ¬(846 ≤ W.pc t (j + 1) ∧ W.pc t (j + 1) < 852) by omega), Nat.add_zero]
    rcases hpr with h | h
    · have h0 := T.pot turn0 hj.le (T.pc_lt hj) (a := 0) (by rw [show (W.st t j).pc = 394 from h]; decide)
      have h1 := T.pot zero846 hj.le (T.pc_lt hj) (a := 0) (by rw [show (W.st t j).pc = 394 from h]; decide)
      simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h0 h1
      have e1 : cnt (W.st t) 395 (j + 1) = cnt (W.st t) 395 j := by rw [cnt_on, ite_eq_right (show ¬(W.st t j).pc = 395 by change ¬W.pc t j = 395; omega)]; rfl
      have e2 : cnt (W.st t) 846 (j + 1) = cnt (W.st t) 846 j := by rw [cnt_on, ite_eq_right (show ¬(W.st t j).pc = 846 by change ¬W.pc t j = 846; omega)]; rfl
      rw [e1, e2]; split <;> omega
    · have hb : 0 < cnt (W.st t) 395 (j + 1) := by
        have := T.dom seat_doms.2.1 hj.le (show within _ (W.pc t j) = true by rw [h]; decide) (T.pc_lt hj); rw [cnt_on]; omega
      have IH := IH hb
      rw [ite_eq_left (show 846 ≤ W.pc t j ∧ W.pc t j < 852 by omega)] at IH
      split at IH <;> split <;> omega
  · have e1 : cnt (W.st t) 395 (j + 1 + 1) = cnt (W.st t) 395 (j + 1) := by rw [cs, ite_eq_right h5]; rfl
    rw [e1] at hon ⊢ s2
    have IH := IH hon
    obtain ⟨-, s2', -⟩ := S'.p hon
    by_cases h6 : W.pc t (j + 1) = 846
    · have h1 := holds_two hi (.inr (by omega)) (by omega)
      rw [h6, tail_preds.1] at hq
      have hq := hq.2
      rw [show cutOf 846 = some _ from rfl] at hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rw [cs 846, ite_eq_left h6, ite_eq_right (by omega), ite_eq_left (by omega)]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)] at IH
      omega
    · have e2 : cnt (W.st t) 846 (j + 1 + 1) = cnt (W.st t) 846 (j + 1) := by rw [cs, ite_eq_right h6]; rfl
      rw [e2]
      by_cases h7 : 846 ≤ W.pc t (j + 1) ∧ W.pc t (j + 1) < 852
      · -- in the tail
        have hj7 : 846 ≤ W.pc t j ∧ W.pc t j < 852 ∨ W.pc t j = 681 ∧ W.pc t (j + 1) = 849 := by
          obtain ⟨-, hq⟩ := hq
          have := tail_preds.2.2.1
          rcases (show W.pc t (j + 1) = 849 ∨ W.pc t (j + 1) ∈ [847, 848, 850, 851] by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) with h8 | h8
          · rw [h8, tail_preds.2.1, show cutOf 849 = some _ from rfl] at hq
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; omega
          · rw [Option.isNone_iff_eq_none.1 (this _ h8), List.mem_singleton] at hq; omega
        rw [ite_eq_left h7]
        rcases hj7 with h8 | ⟨h8, h9⟩
        · rw [ite_eq_left h8] at IH; exact IH
        · have hb := (took_br hj h8 turn_tests.1.1 turn_tests.1.2).1 (by rw [h9]; decide)
          simp only [Term.eval, op_ne] at hb
          have : W.ρ t j 105120 ≠ 1 := fun h => hb (by rw [h]; decide)
          rw [ite_eq_left (by omega)] at IH ⊢; exact IH
      · have hj7 : ¬(846 ≤ W.pc t j ∧ W.pc t j < 852) := fun h8 => by
          rcases T.goes hj with h | ⟨h, -⟩
          · have := T.pc_lt hi; change W.pc t (j + 1) = len at h; change W.pc t (j + 1) < len at this; omega
          · have := (by decide +kernel : ∀ p ∈ List.range' 846 6, ∀ q ∈ Warp.succs p (line p).1 (line p).2, q = 395 ∨ 846 ≤ q ∧ q < 852) _ (List.mem_range'_1.2 (by omega : 846 ≤ W.pc t j ∧ W.pc t j < 846 + 6)) _ h
            change W.pc t (j + 1) = 395 ∨ _ at this; exact this.elim h5 h7
        rw [ite_eq_right h7]
        rw [ite_eq_right hj7] at IH; exact IH

/-- Where lanes 0 and 1 of a warp tell the places of a turn's rows. -/
def TellsAt (W : World k d C) (u : Thread k) (j : Nat) : Prop := 424 ≤ W.pc u j ∧ W.pc u j < 575 ∧ ln u = 0 ∨ 686 ≤ W.pc u j ∧ W.pc u j < 847 ∧ ln u ≤ 1
/-- **The row of such a place**: its lane's in this turn. -/
theorem seat_of (TN : Lanes W N) {u : Thread k} {j : Nat} (hj : j < (W.runs u).length) (hp : W.Past u j) (hb : W.TellsAt u j) :
    ∃ R f, Seat N R (plc W u j) f ∧ wp u < 4 ∧ ln u ≤ 1 ∧ R + 1184 = 4 * u.1.val + wp u + 592 * (2 * trn W u j + 2 + ln u) := by
  have T := W.way u
  have hw : wp u < 4 := pull_warp hj hp (by rcases hb with h | h <;> omega)
  have S := turns TN j hj hp
  have hon : 0 < cnt (W.st u) 395 (j + 1) := by
    have := T.dom seat_doms.2.1 hj.le (show within _ (W.pc u j) = true by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; rcases hb with h | h <;> omega) (T.pc_lt hj); rw [cnt_on]; omega
  obtain ⟨p1, p2, p3⟩ := S.p hon
  have h1 := holds_two hj (by rcases hb with h | h <;> omega) (by omega)
  have h2 := turns_no TN j hj hp hon
  have h2 : 2 * trn W u j + 2 = cnt (W.st u) 395 (j + 1) := by
    rw [ite_eq_right (by omega)] at h2
    by_cases h8 : W.pc u j = 846
    · rw [ite_eq_left (by omega), show cnt (W.st u) 846 (j + 1) = trn W u j + 1 by rw [cnt_on, ite_eq_left h8]] at h2; omega
    · rw [ite_eq_right (by rcases hb with h | h <;> omega), show cnt (W.st u) 846 (j + 1) = trn W u j by rw [cnt_on, ite_eq_right h8]; rfl] at h2; exact h2
  rcases hb with ⟨h4, h5, h6⟩ | ⟨h4, h5, h6⟩
  · exact ⟨_, _, by unfold plc; rw [ite_eq_left h5]; exact S.s hon h1 h6, hw, by omega, by omega⟩
  · obtain ⟨r1, r2⟩ := S.r (by omega)
    unfold plc; rw [ite_eq_right (by omega)]
    rcases (show ln u = 0 ∨ ln u = 1 by omega) with h | h
    · exact ⟨_, _, r2 h1 h, hw, h6, by omega⟩
    · exact ⟨_, _, r1 (by omega), hw, h6, by omega⟩

/-- **Who tell one place are one lane, in one turn.** -/
theorem tells_one (TN : Lanes W N) {t u : Thread k} {i j : Nat} (hi : i < (W.runs t).length) (hj : j < (W.runs u).length) (hp : W.Past t i) (hq : W.Past u j) (h1 : W.TellsAt t i) (h2 : W.TellsAt u j) (h : plc W t i = plc W u j) : t = u ∧ trn W t i = trn W u j := by
  obtain ⟨R, f, a1, a2, a3, a4⟩ := seat_of TN hi hp h1
  obtain ⟨R', g, b1, b2, b3, b4⟩ := seat_of TN hj hq h2
  obtain ⟨rfl, -⟩ := a1.exp TN.each (h ▸ b1)
  have c1 := W.set.cta t; have c2 := W.set.cta u
  generalize trn W t i = x at *
  generalize trn W u j = y at *
  have e : 2 * x + 2 + ln t = 2 * y + 2 + ln u := by omega
  exact ⟨thr_ext (by omega) (by omega) (by omega), by omega⟩
/-- An add's place is one that its lane tells. -/
theorem adds_tell (TN : Lanes W N) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 573 ∨ W.pc t i = 845) : W.TellsAt t i ∧ place W t i = plc W t i := by
  obtain ⟨R, f, A⟩ := add_at TN hi hp hpc
  have := A.l; have := A.z
  refine ⟨by unfold TellsAt; rcases hpc with h | h <;> omega, ?_⟩
  unfold place plc
  rcases hpc with h | h <;> rw [h] <;> rfl
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.tells_one
