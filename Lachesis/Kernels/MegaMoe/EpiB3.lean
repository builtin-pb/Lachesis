import Kernels.MegaMoe.EpiB2

/-! # Who halts further on in a round has passed as many of the half's barriers -/

namespace Lachesis.MegaMoe.Epi
open Lachesis.MegaMoe Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat} {t v : Thread k} {i iv : Nat}

/-- The barriers of a task in order, and a test's place among them. -/
theorem bar_order : (∀ p ∈ wgLs, ∀ q ∈ wgLs, p ≤ q → (p < 4904 ↔ q < 4904) → ∃ a b, tab segT p = some a ∧ tab segT q = some b ∧ a ≤ b) ∧
    (∀ p ∈ wgLs, ∃ a, tab segT p = some a ∧ (p < 4904 → a < 6) ∧ (4904 ≤ p → a < 5)) ∧
    (∀ y ∈ testL, ∀ p ∈ wgLs, ∀ a, tab segT p = some a → (y.2.2.1 : Int) ≤ a → (p < 4904 ↔ y.2.2.2.2.2 = 4899) → y.2.2.2.2.1 < p ∧ p < y.2.2.2.2.2) ∧
    (∀ y ∈ testL, (2948 ≤ y.1 ∧ y.1 < 4904 ∨ 4924 ≤ y.1 ∧ y.1 < 5391) ∧ y.2.2.2.2.2 ≤ len ∧ (y.2.2.2.2.2 = 4899 ∨ y.2.2.2.2.2 = 5391)) ∧
    (∀ p ∈ barsE, ∀ q ∈ barsE, p ∈ barLs 2 → p ≤ q → (p < 4904 ↔ q < 4904) → p = q) ∧ (∀ p ∈ barsE, p ∈ wgLs ∨ p ∈ barLs 2) ∧ (∀ p ∈ barsE, p ∈ barLs 2 → p = 4903 ∨ p = 5393) := by
  refine ⟨?_, ?_, ?_, by decide, by decide, by decide, by decide⟩
  · have h : (wgLs.all fun p => wgLs.all fun q => !Nat.ble p q || decide ¬(p < 4904 ↔ q < 4904) || match tab segT p, tab segT q with | some a, some b => decide (a ≤ b) | _, _ => false) = true := by decide +kernel
    intro p hp q hq h1 h2
    have := List.all_eq_true.1 (List.all_eq_true.1 h p hp) q hq
    rw [show Nat.ble p q = true by rw [ble_dec, decide_eq_true_eq]; exact h1, decide_eq_false (not_not.2 h2)] at this
    simp only [Bool.not_true, Bool.false_or] at this
    split at this
    · rename_i a b h3 h4; exact ⟨a, b, h3, h4, of_decide_eq_true this⟩
    · cases this
  · have h : (wgLs.all fun p => match tab segT p with | some a => decide ((p < 4904 → a < 6) ∧ (4904 ≤ p → a < 5)) | _ => false) = true := by decide +kernel
    intro p hp
    have := List.all_eq_true.1 h p hp
    split at this
    · rename_i a h3; exact ⟨a, h3, of_decide_eq_true this⟩
    · cases this
  · have h : (testL.all fun y => wgLs.all fun p => match tab segT p with | some a => decide ((y.2.2.1 : Int) ≤ a → (p < 4904 ↔ y.2.2.2.2.2 = 4899) → y.2.2.2.2.1 < p ∧ p < y.2.2.2.2.2) | _ => false) = true := by decide +kernel
    intro y hy p hp a ha
    have := List.all_eq_true.1 (List.all_eq_true.1 h y hy) p hp
    rw [ha] at this
    exact of_decide_eq_true this

/-- **A lane further on in its task than a test has a row left there.** -/
theorem went_on (TN : Totals W N) {p c a H E : Nat} {b : Bool} (hx : (p, c, a, b, H, E) ∈ testL) (hi : i < (W.runs t).length) (hp : W.Past t i) (hw : 8 ≤ wp t) (h1 : H < W.pc t i) (h2 : W.pc t i < E) :
    ∃ n r, tk W t i = n ∧ Posted W t.1 n 5 r ∧ 120 * ((wp t - 8) / 4) + c < r := by
  have h := List.all_eq_true.1 tests_ok _ hx
  unfold testOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨-, -⟩, h3⟩, h4⟩, -⟩, -⟩, -⟩, h8⟩ := h
  have h5 := (bar_order.2.2.2.1 _ hx)
  simp only at h5
  have T := W.way t
  obtain ⟨j, hj, hK, hs⟩ := T.since_dom h3 hi.le (by change within _ (W.pc t i) = true; simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; omega) (T.pc_lt hi)
  have hK : W.pc t j = H := hK
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := by
    cases j with
    | zero =>
      exfalso; have h9 : W.pc t 0 = 0 := T.pc0
      have : ∀ y ∈ testL, y.2.2.2.2.1 ≠ 0 := by decide
      exact this _ hx (hK.symm.trans h9)
    | succ m => exact ⟨m, rfl⟩
  have hm : m < (W.runs t).length := by omega
  have hpm : W.pc t m = p := by
    have h1 := (T.came hm (by change W.pc t (m + 1) < len; omega)).2
    change W.pc t m ∈ (match cutOf (W.pc t (m + 1)) with | some _ => predT (W.pc t (m + 1)) | none => [W.pc t (m + 1) - 1]) at h1
    rw [hK] at h1
    revert h1 h4
    cases cutOf H <;> (intro h4 h1; dsimp only at h4 h1; rw [h4] at h1; simpa using h1)
  obtain ⟨n, r, g1, g2, g3⟩ := test_says TN hx hm (hp.mono (by omega)) hw hpm
  refine ⟨n, r, ?_, g2, g3.1 hK⟩
  have e1 : World.rnd W t m = tk W t m + 1 := (rnd_is hw m).trans (task_no hm.le (by rw [hpm]; have := h5.1; omega))
  have e2 : tk W t i = tk W t m := cntL_flat (L := barLs 2) (by omega) fun q q1 q2 q3 => by
    rcases Nat.eq_or_lt_of_le q1 with rfl | q1
    · have := List.all_eq_true.1 tests_plain _ hx
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
      rw [inB_iff.2 (show p ∈ barLs 2 by rw [← hpm]; exact q3)] at this; exact absurd this.2 (by decide)
    · have hq : H ≤ W.pc t q ∧ W.pc t q < E := by
        rcases Nat.eq_or_lt_of_le (show m + 1 ≤ q from q1) with rfl | q1
        · omega
        · have := hs q q1 q2.le
          simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at this
          change H + 1 ≤ W.pc t q ∧ W.pc t q < E at this; omega
      have := List.all_eq_true.1 h8 (W.pc t q - H) (List.mem_range.2 (by omega))
      rw [show H + (W.pc t q - H) = W.pc t q by omega] at this
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
      rw [inB_iff.2 (show W.pc t q ∈ barLs 2 from q3)] at this; exact absurd this.1 (by decide)
  omega

/-- **Further on in the task, not behind in barriers**: a lane of the half that stands at a later barrier of the task has passed more of the half's. -/
theorem half_ahead (TN : Totals W N) (hi : i < (W.runs t).length) (hp : W.Past t i) (hiv : iv < (W.runs v).length) (hpv : W.Past v iv) (hc : v.1.val = t.1.val) (hw : 8 ≤ wp t) (hwv : 8 ≤ wp v) (hh : (wp t - 8) / 4 = (wp v - 8) / 4)
    (hb : W.pc t i ∈ wgLs) (hbv : W.pc v iv ∈ barsE) (hle : W.pc t i ≤ W.pc v iv) (hs : W.pc t i < 4904 ↔ W.pc v iv < 4904) (ht : tk W v iv = tk W t i) :
    cntL wgLs (W.st t) i < cntL wgLs (W.st v) iv ∨ W.pc v iv ∈ wgLs ∧ cntL wgLs (W.st v) iv = cntL wgLs (W.st t) i := by
  obtain ⟨o1, o2, o3, o4, -, o6, o7⟩ := bar_order
  have w1 : 8 ≤ wp t ∧ wp t < 16 := ⟨hw, W.wp_lt t⟩
  have w2 : 8 ≤ wp v ∧ wp v < 16 := ⟨hwv, W.wp_lt v⟩
  rcases o6 _ hbv with h | h
  · obtain ⟨a, b, h1, h2, h3⟩ := o1 _ hb _ h hle hs
    have := same_pos hc hh w1 w2 hi.le hiv.le hp hpv h1 h2 ht.symm
    by_cases h4 : a = b
    · right; exact ⟨h, by omega⟩
    · left; omega
  · obtain ⟨a, h1, h2, h3⟩ := o2 _ hb
    obtain ⟨X, Y, A, E, hx, hA, hE⟩ : ∃ X Y A E, (W.pc v iv, E, X, Y, A) ∈ endL ∧ a < A ∧ (W.pc t i < 4904 ↔ E = 4899) := by
      rcases o7 _ hbv h with h4 | h4 <;> rw [h4] at hs ⊢
      · exact ⟨_, _, _, _, .head _, h2 (by omega), by omega⟩
      · exact ⟨_, _, _, _, .tail _ (.head _), h3 (by omega), by omega⟩
    obtain ⟨e, he, g1, g2, g3⟩ := came_out hx hiv rfl
    have hev : e < (W.runs v).length := by omega
    rcases g3 with g3 | ⟨⟨p, c, b, bb, H, E'⟩, y1, y2, rfl, y3⟩
    · have := same_pos hc hh w1 w2 hi.le hev.le hp (hpv.mono he.le) h1 g3 (ht.symm.trans g2)
      left; omega
    · simp only at y2 y3 hE hx
      have k0 := List.all_eq_true.1 tests_ok _ y1
      unfold testOk at k0
      simp only [Bool.and_eq_true, decide_eq_true_eq] at k0
      have k1 : tab segT (W.pc v e) = some (b : Int) := by rw [← y2]; exact k0.1.1.1.1.1.1.2
      have := same_pos hc hh w1 w2 hi.le hev.le hp (hpv.mono he.le) h1 k1 (ht.symm.trans g2)
      by_cases h4 : a < b
      · left; omega
      · exfalso
        obtain ⟨k2, k3⟩ := o3 _ y1 _ hb a h1 (by simp only; omega) hE
        obtain ⟨n, r, l1, l2, l3⟩ := went_on TN y1 hi hp hw k2 k3
        obtain ⟨n', r', m1, m2, m3⟩ := test_says TN y1 hev (hpv.mono he.le) hwv y2.symm
        have m4 : World.rnd W v e = tk W v e + 1 := (rnd_is hwv e).trans (task_no hev.le (by rw [← y2]; have := (o4 _ y1).1; simp only at this; omega))
        obtain rfl : n = n' := by omega
        obtain rfl := post_pair l2 m2 (by rw [hc])
        rw [← hh] at m3
        exact y3 (m3.2 l3)

/-- The warps of a half are those of its barrier. -/
theorem half_of (h : 8 ≤ wp t ∧ wp t < 16) (hv : wp v ∈ barW (wgb t).val) : (8 ≤ wp v ∧ wp v < 16) ∧ (wp t - 8) / 4 = (wp v - 8) / 4 := by
  unfold wgb at hv
  cases h1 : Nat.blt (wp t) 12 <;> rw [h1] at hv <;> [have h1 : ¬ wp t < 12 := (by rw [blt_dec] at h1; simpa using h1); have h1 : wp t < 12 := (by rw [blt_dec] at h1; simpa using h1)]
  · change wp v ∈ [12, 13, 14, 15] at hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; omega
  · change wp v ∈ [8, 9, 10, 11] at hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; omega
end Lachesis.MegaMoe.Epi
