import Kernels.MegaMoe.LackR8

/-! # Whom an accumulator's wait lacks -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Exec.Ring2

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

namespace World
theorem acc_inits (f : Bool) (c n : Nat) : ∃ p, (p, SW.offA ⟨f, c, n % 2⟩, (if f then 2 else 512), (if f then 2 else 512)) ∈ inits := by
  have key : ∀ f, ∀ s < 2, ∃ y ∈ inits, y.2 = (SW.offA ⟨f, 0, s⟩, (if f then 2 else 512), (if f then 2 else 512)) := by decide
  obtain ⟨⟨p, r⟩, h1, h2⟩ := key f (n % 2) (Nat.mod_lt _ (by decide))
  exact ⟨p, by simp only at h2; subst h2; exact h1⟩

/-- Who halts at an accumulator's word lacks an arrival of the lap before, or the lap itself is full. -/
theorem halt_acc (S : W.Stopped) {t : Thread k} {i j : Nat} {a : Access Loc Empty .thread} (h : W.Halts t i j a) (hno : ¬W.AtMeet t i a) :
    (∀ n, W.pc t i = 2940 → rnd W t i = n + 1 → ¬(accP W).Filled ⟨true, t.1, n % 2⟩ (n / 2) ∨ (accP W).Filled ⟨true, t.1, n % 2⟩ (n / 2 + 1)) ∧
    (∀ n, (W.pc t i = 2096 ∧ rnd W t i = n + 1 ∨ W.pc t i = 2343 ∧ rnd W t i = n) → (2 ≤ n ∧ ¬(accP W).Filled ⟨false, t.1, n % 2⟩ (n / 2 - 1)) ∨ (accP W).Filled ⟨false, t.1, n % 2⟩ (n / 2)) := by
  obtain ⟨-, -, rc, hr, hv, -⟩ := h.wait hno
  obtain ⟨w1, w2⟩ := acc_wait h.lt h.past hr hv
  have go : ∀ (f : Bool) (n m : Nat) (sm : Strength Rd) (v : Val) (e : W.E) (y : Ev Loc), 242 ≤ W.pc t i → W.H.ev e = .own t (t, i) 0 y → a = ⟨mb t.1 (SW.offA ⟨f, t.1, n % 2⟩), .read sm (.wait (.parity (m % 2 == 0))) v⟩ →
      (∃ m', m = m' + 1 ∧ ¬(accP W).Filled ⟨f, t.1, n % 2⟩ m') ∨ (accP W).Filled ⟨f, t.1, n % 2⟩ m := fun f n m sm v e y h1 h2 h3 => by
    subst h3
    obtain ⟨p, hx⟩ := acc_inits f t.1 n
    exact h.ring S (acc_rules W) (by simp only [accP]; rfl) hx h2 h1 rfl (fun g1 g2 g3 g4 => acc_hit (w := ⟨f, _, _⟩) (Nat.mod_lt _ (by decide)) g1 g2 g3 g4) fun ⟨_, _, h⟩ => (acc_arrives h).2.2.2
  refine ⟨fun n h1 h2 => ?_, fun n h1 => ?_⟩
  · obtain ⟨n', u0, u1, h3, h4⟩ := w1 h1
    obtain rfl : n' = n := by omega
    obtain ⟨ha, e, y, he⟩ := h.second hr h4
    rcases go true n' (n' / 2 + 1) _ _ e y (by omega) he ha with ⟨m, h5, h6⟩ | h5
    · obtain rfl : m = n' / 2 := by omega
      exact .inl h6
    · exact .inr h5
  · obtain ⟨n', u0, u1, h3, h4⟩ := w2 (by omega)
    obtain rfl : n' = n := by omega
    obtain ⟨ha, e, y, he⟩ := h.second hr h4
    rcases go false n' (n' / 2) _ _ e y (by omega) he ha with ⟨m, h5, h6⟩ | h5
    · exact .inl ⟨by omega, by rw [show n' / 2 - 1 = m by omega]; exact h6⟩
    · exact .inr h5

variable (S : W.Stopped) (O : Past0 W)
include S O

/-- The matrix unit waits for an accumulator: an epilogue has not given it back, two rounds before the next. -/
theorem no_acc {t : Thread k} {i n : Nat} (h : W.Real t i) (hp : W.pc t i = 2096 ∧ rnd W t i = n + 1 ∨ W.pc t i = 2343 ∧ rnd W t i = n) :
    ∃ u iu, W.Real u iu ∧ 8 ≤ wp u ∧ ld u.1 = ld t.1 ∧ rnd W u iu + 1 ≤ n := by
  by_contra hcon
  push Not at hcon
  have TN := told_all_right W
  obtain ⟨-, j, a, h, hno⟩ := h
  have hc148 := W.set.cta t
  have hw : wp t = 6 ∧ rk t = 0 := by
    have h1 := role h.lt h.past (by omega)
    have : ∀ p, p = 2096 ∨ p = 2343 → ∀ w < 16, ∀ r < 2, (roleAt p).testBit (2 * w + r) = true → w = 6 ∧ r = 0 := by
      rintro p (rfl | rfl) <;> decide +kernel
    exact this _ (by omega) _ (W.wp_lt t) _ (rk_lt t) h1
  have hw' : 4 ≤ wp t ∧ wp t ≤ 6 := by omega
  have hc : Con t := ⟨by omega, by omega⟩
  have hwk : walkOf (wp t) (rk t) = mmT := by rw [hw.1, hw.2]; rfl
  have hc0 : t.1.val % 2 = 0 := hw.2
  have hld : ld t.1 = t.1.val := by unfold ld; omega
  -- its steps
  have hst : stp W t i + 16 = 16 * rnd W t i := by
    rcases hp with ⟨h1, -⟩ | ⟨h1, -⟩ <;> obtain ⟨J, h2, h3⟩ := stands (s := .is 0) hw' h.lt h.past (by rw [hwk, h1]; rfl) <;> (have h2 : J = 0 := h2; omega)
  rcases (halt_acc S h hno).2 n hp with ⟨h2, h3⟩ | h3
  · -- the lap before
    refine h3 ?_
    rw [show n % 2 = (n - 2) % 2 by omega, show n / 2 - 1 = (n - 2) / 2 by omega]
    have hA : n - 2 < cnt (W.st t) (lp t).A i := by
      rcases hp with ⟨h1, h4⟩ | ⟨h1, h4⟩
      · have := slot_freed (W := W) (x := 0) h.lt (by rw [h1, hw.1, hw.2]; decide +kernel)
        omega
      · obtain ⟨N, j, k1, -, k3, k4, k5, k6⟩ := heard_end hc h.lt.le h.past (by rw [h1]; show within (exitOf (wp t) (rk t)).2.2.2 _ = _; rw [hw.1, hw.2]; rfl)
        have := slot_freed (W := W) (i := j) (x := 1) (k3.trans h.lt) (by rw [k4]; show freedAt _ _ (exitOf (wp t) (rk t)).2.1 1 = _; rw [hw.1, hw.2]; decide +kernel)
        omega
    have key : ∀ c w, ld c = ld t.1 → 8 ≤ w → Been W c w 2918 (n - 2 + 1) := fun c w hcc h8 =>
      been_epi S O h8 (live_at hc h.lt.le h.past hA hcc.symm) fun u iu g1 g2 g3 => by
        have := hcon u iu g1 (by omega) (by rw [g2]; exact hcc); omega
    exact acc_freed hc148 hc0 fun w h8 _ => ⟨key _ w rfl h8, key _ w (by unfold ld; omega) h8⟩
  · -- the lap itself
    obtain ⟨a1, ha1⟩ := h3 0 (by simp [accP, Mode.slots])
    obtain ⟨-, u, iu, i0, b1, b2, b3, ⟨b4, b5, -⟩, b6⟩ := acc_empty.1 ha1
    obtain ⟨jr, yr, hroot⟩ := b6.root
    have h8 := back_wp b4 b2 b1
    obtain ⟨jq, q, v, d1, d2, d3, d4, -⟩ := epi_there TN hroot (n := n) (by rw [(epi_cnt b2 b1).1 b4]; omega)
    obtain ⟨⟨v, iv, a2, i1, e1, e2, e3, e4, e5, e6, e7, e8, -⟩, -⟩ := tfull_heard d4 d2 d3 le_rfl rfl
    obtain ⟨i2, f1, f2, -, f3, -⟩ := last_back e1 e2 e3 ⟨e8, e6⟩
    have hm : Mate v t := ⟨block_eq (by rw [e6, hw.2]) (by rw [e7, b5, hld]), by rw [e8, hw.1]⟩
    have := h.ahead hm (p := 2306) (K := 2299) (by decide) (iu := i2) (by omega) (e2.mono f1) f2 hw'
    omega

/-- The epilogue waits for the round's products: the matrix unit or its block's tokens' loader is not through the round. -/
theorem no_products {t : Thread k} {i n : Nat} (h : W.Real t i) (hp : W.pc t i = 2940) (hn : rnd W t i = n + 1) :
    ∃ u iu, W.Real u iu ∧ (wp u = 4 ∨ wp u = 6 ∧ rk u = 0) ∧ ld u.1 = ld t.1 ∧ stp W u iu ≤ 16 * n + 15 ∧ W.pc u iu ≠ 2343 := by
  by_contra hcon
  push Not at hcon
  have TN := told_all_right W
  obtain ⟨-, j, a, h, hno⟩ := h
  have hc148 := W.set.cta t
  have h8 : 8 ≤ wp t := by
    have h1 := role h.lt h.past (by omega)
    rw [hp] at h1
    exact (by decide +kernel : ∀ w < 16, ∀ r < 2, (roleAt 2940).testBit (2 * w + r) = true → 8 ≤ w) _ (W.wp_lt t) _ (rk_lt t) h1
  have hc : Con t := ⟨by omega, by omega⟩
  rcases (halt_acc S h hno).1 n hp hn with h3 | h3
  · refine h3 ?_
    have hL : Live W t.1 n := fun r hr => by
      have hk := con_all (P := kinds3) kinds_ok8 W hc
      simp only [kinds3, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hk
      have hk := hk.2.resolve_left (by rw [ble_dec]; simp [h8])
      rcases Nat.lt_or_eq_of_le hr with hr | rfl
      · have hA := slot_freed (W := W) (x := 1) h.lt (by
          rw [hp]
          have := con_all (P := fun w r => !Nat.ble 8 w || freedAt w r 2940 1) (by decide +kernel) W hc
          rw [show Nat.ble 8 (wp t) = true by rw [ble_dec]; simpa using h8] at this; simpa using this)
        exact live_at hc h.lt.le h.past (by omega) rfl r le_rfl
      · obtain ⟨n', y, k1, k2, k3, -⟩ := kind_at hc h.lt h.past (by rw [hp]; exact hk)
        obtain rfl : n' = r := by omega
        refine ⟨t.1, y, rfl, k3 ?_, k2⟩
        rw [hp]
        have := con_all (P := fun w r => !Nat.ble 8 w || Nat.blt (exitOf w r).2.1 2940) (by decide +kernel) W hc
        rw [show Nat.ble 8 (wp t) = true by rw [ble_dec]; simpa using h8] at this
        simpa [blt_dec] using this
    have hL' : ∀ c, ld c = ld t.1 → Live W c n := fun c hcc r hr => by obtain ⟨c', y, k1, k2⟩ := hL r hr; exact ⟨c', y, k1.trans hcc.symm, k2⟩
    refine acc_filled hc148 (passed_of S O (by decide) (by rw [show (16 * n + 15) / 16 = n by omega]; exact hL' _ (by unfold ld; omega)) fun u iu g1 g2 g3 g4 => ?_) (been_round S O hL fun u iu g1 g2 g3 g4 => ?_)
    · by_contra hle
      have hr : rk u = 0 := by unfold rk; rw [g2]; unfold ld; omega
      rw [hcon u iu g1 (.inr ⟨g3, hr⟩) (by rw [g2]; unfold ld; omega) (by omega)] at g4
      exact mids_no43 u (by omega) g4
    · by_contra hle
      rw [hcon u iu g1 (.inl g3) (by rw [g2]) (by omega)] at g4
      exact mids_no43 u (by omega) g4
  · obtain ⟨a1, ha1⟩ := h3 0 (by simp [accP, Mode.slots])
    obtain ⟨-, u, iu, i0, b1, b2, b3, b4, b6⟩ := acc_full.1 ha1
    obtain ⟨b4, b5, -⟩ : W.pc u iu = 2318 ∧ ld u.1 = ld t.1 ∧ True := by
      rcases b4 with ⟨h1, h2, -⟩ | ⟨-, -, h⟩
      · exact ⟨h1, h2, trivial⟩
      · cases h
    obtain ⟨jr, yr, hroot⟩ := b6.root
    have hwu := last_wp b4 b2 b1
    obtain ⟨jq, q, v, d1, d2, d3, d4, -⟩ := mm_there TN hroot (n := n + 2) (by rw [(mm_cnt b2 hwu).1 (by omega)]; omega)
    obtain ⟨iv, a2, e1, e2, e3, e4, e5⟩ := tempty_heard d4 (n := n + 2) (n' := n) (.inl ⟨d2, d3⟩) (by omega) (by omega) h8 b5.symm
    obtain ⟨jr', yr', hroot'⟩ := e5.hit.root
    have f1 : iv ≤ i := by rcases h.last hroot' with h | h <;> omega
    have f2 := (epi_cnt e1 e2).1 e3
    have f3 := (epi_cnt h.lt h.past).2 hp
    have f4 := (W.way t).cnt_mono (K := 2940) f1
    omega
end World
end Lachesis.MegaMoe
