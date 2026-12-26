import Kernels.MegaMoeEightGpus.NearApprox

/-! # The bound: the sigmoid's reciprocal, `1 / (1 + 2 ^ s)`, by the approximate instructions -/

namespace Lachesis.MegaMoeEightGpus.Near
open Lachesis.Float
open Lachesis.MegaMoeEightGpus.Work (value)

set_option maxRecDepth 4096

/-! ## Some magnitudes -/

theorem mag_least : mag f32 1 = 1 / 2 ^ 149 ∧ mag f32 (2 ^ 23) = 1 / 2 ^ 126 ∧ mag f32 (2 ^ 23 - 1) = 8388607 / 2 ^ 149 ∧ mag f32 one = 1 ∧ mag f32 top = 2 ^ 128 := by
  have h1 : mag f32 1 = (1 : ℕ) * 2 ^ (-149 : ℤ) := rfl
  have h2 : mag f32 (2 ^ 23) = (8388608 : ℕ) * 2 ^ (-149 : ℤ) := rfl
  have h3 : mag f32 (2 ^ 23 - 1) = (8388607 : ℕ) * 2 ^ (-149 : ℤ) := rfl
  have h4 : mag f32 one = (8388608 : ℕ) * 2 ^ (-23 : ℤ) := rfl
  have h5 : mag f32 top = (8388608 : ℕ) * 2 ^ (105 : ℤ) := rfl
  rw [h1, h2, h3, h4, h5]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

theorem one_word : Word f32 one false one ∧ value f32 one = 1 := by
  have w : Word f32 one false one := ⟨by decide, by decide⟩
  exact ⟨w, by rw [w.value o32, mag_least.2.2.2.1]; norm_num⟩

theorem below_top {m : ℕ} (h : m ≤ top) (hm : mag f32 m ≤ 2 ^ 126) : m ≤ f32.maxFin := by
  by_contra! h'
  have := (mag_strict f32).monotone h'.le
  have := max32.2
  have : (2 : ℝ) ^ 126 < 2 ^ 127 := by norm_num
  linarith

/-! ## The power -/

/-- **`2 ^ s`** for a source that is not very small: within `2 ^ -21` of itself, and from an overflow a large number. -/
theorem power {x p : ℕ} {s : Bool} {c : ℕ} (h : Float.Holds .ex2 true [x] p) (hx : Word f32 x s c) (hs : -90 ≤ value f32 x) :
    ∃ S : ℝ, |S - value f32 x| ≤ 1 / 2 ^ 126 ∧ p ≤ top ∧ (∀ T : ℝ, 1 / 2 ^ 100 ≤ T → T ≤ 2 ^ 127 → T ≤ (2 : ℝ) ^ S → T * (1 - 4 / 2 ^ 23) ≤ mag f32 p) ∧ ((2 : ℝ) ^ S ≤ 2 ^ 126 → mag f32 p ≤ (2 : ℝ) ^ S * (1 + 4 / 2 ^ 23)) := by
  obtain ⟨-, h⟩ := h
  simp only [List.map_cons, List.map_nil, ex_flush hx] at h
  by_cases hc : c < 2 ^ 23
  · rw [ite_eq_left hc] at h
    simp only [Fn.special] at h
    rw [show f32.round .rn true false Float.one = some one by decide +kernel] at h
    simp only at h
    subst h
    refine ⟨0, ?_, by decide, fun T _ _ hT => ?_, fun _ => ?_⟩
    · rw [zero_sub, abs_neg, hx.abs o32, ← mag_least.2.1]; exact (mag_strict f32).monotone hc.le
    · rw [Real.rpow_zero] at hT; rw [mag_least.2.2.2.1]; linarith
    · rw [Real.rpow_zero, mag_least.2.2.2.1]; norm_num
  · rw [ite_eq_right hc] at h
    obtain ⟨n, hn⟩ : ∃ n, sig 23 c = n + 1 := ⟨sig 23 c - 1, by unfold sig; split <;> omega⟩
    have hv : ((Ex.num s (n + 1) 1 (last 127 23 c)).toRat : ℝ) = value f32 x := by
      unfold value; rw [hx.ex o32, coded, ← hn]; rfl
    rw [hn] at h
    simp only [Fn.special, Fn.bound, Option.some.injEq, forall_eq', Fn.real, List.map_cons, List.map_nil, hv] at h
    obtain ⟨r', hf, hr⟩ := h
    generalize value f32 x = S at *
    refine ⟨S, by rw [sub_self, abs_zero]; positivity, ?_⟩
    have y0 : (0 : ℝ) < (2 : ℝ) ^ S := by positivity
    have ylo : (1 : ℝ) / 2 ^ 90 ≤ (2 : ℝ) ^ S := by
      have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hs
      refine le_trans (le_of_eq ?_) this
      rw [Real.rpow_neg (by norm_num), show (90 : ℝ) = ((90 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]
    generalize (2 : ℝ) ^ S = y at *
    obtain ⟨c', hc', hm⟩ := stepped hf hr
    obtain ⟨h1, h2, h3⟩ := rounds_pos y0 hc'
    have low := h2 (1 / 2 ^ 90) (by norm_num) ylo
    have hc2 : 2 < c' := by
      by_contra! h
      have := (mag_strict f32).monotone (h.trans (by decide : 2 ≤ 2 ^ 23))
      rw [mag_least.2.1] at this
      have : (1 : ℝ) / 2 ^ 90 * (1 - 1 / 2 ^ 24) - 1 / 2 ^ 150 ≤ 1 / 2 ^ 126 := by linarith
      norm_num at this
    obtain ⟨m, g1, g2, g3, rfl⟩ := hm hc2 h1
    have up := steps le_rfl g2
    have down := steps le_rfl g3
    have big : ¬m < 2 ^ 23 := fun h => by
      have := (mag_strict f32).monotone h.le
      rw [mag_least.2.1] at this
      have : (1 : ℝ) / 2 ^ 90 * (1 - 1 / 2 ^ 24) - 1 / 2 ^ 150 ≤ 1 / 2 ^ 126 * (1 + 5 / 2 ^ 24) + 1 / 2 ^ 147 := by linarith
      norm_num at this
    rw [ite_eq_right big]
    refine ⟨g1, fun T t0 t1 t2 => ?_, fun hy => ?_⟩
    · have := h2 T t1 t2
      norm_num at this down t0 ⊢
      linarith
    · have := h3 (hy.trans (by norm_num))
      norm_num at this up ylo ⊢
      linarith

/-! ## One more -/

theorem round_some (n d : ℕ) (q : ℤ) : ∃ c, f32.round .rn false false (.num false n d q) = some c := by
  unfold Fmt.round
  by_cases hb : (if n = 0 then 0 else f32.mag .rn false false n d q) ≤ f32.maxFin <;> simp [hb, show f32.inf false = some 2139095040 from rfl]

/-- **`1 + p`**, of a power as large as infinity. -/
theorem plus_one {p q : ℕ} (h : Plus one p q) (hp : p ≤ top) :
    q ≤ top ∧ (∀ T : ℝ, T ≤ 2 ^ 127 → T ≤ 1 + mag f32 p → T * (1 - 1 / 2 ^ 24) - 1 / 2 ^ 150 ≤ mag f32 q) ∧ (1 + mag f32 p ≤ 2 ^ 127 → mag f32 q ≤ (1 + mag f32 p) * (1 + 1 / 2 ^ 24) + 1 / 2 ^ 150) := by
  rcases Nat.lt_or_eq_of_le hp with h1 | rfl
  · have w : Word f32 p false p := ⟨by rw [top_eq] at h1; omega, (Nat.zero_add p).symm⟩
    obtain ⟨s, n, k, ex⟩ := numbered (one_word.1.fin o32)
    obtain ⟨t, r, l, ey⟩ := numbered (w.fin o32)
    obtain ⟨u, m, j, e1, e2⟩ := add_num s t n r k l
    have vx := one_word.2
    have vy := w.value o32
    unfold value at vx vy
    rw [ex] at vx; rw [ey] at vy
    simp only [Bool.false_eq_true, ite_false, one_mul] at vy
    rw [vx, vy, num_value] at e2
    have m0 := mag_nonneg f32 p
    have hu : u = false := by
      cases u
      · rfl
      · simp only [ite_true, neg_one_mul] at e2
        have : 0 ≤ (m : ℝ) / (1 : ℕ) * 2 ^ j := by positivity
        linarith
    subst hu
    simp only [Bool.false_eq_true, ite_false, one_mul] at e2
    obtain ⟨c, hc⟩ := round_some m 1 j
    have hq : q = c := flt_word (by simp only [List.map_cons, List.map_nil, Arith.eval, ex, ey]; rw [e1]; exact hc) h
    subst hq
    have := round_pos (by decide) hc
    rwa [e2] at this
  · have hq : q = top := flt_word (by decide +kernel) h
    subst hq
    rw [mag_least.2.2.2.2]
    refine ⟨le_rfl, fun T h1 _ => ?_, fun h => absurd h (by norm_num)⟩
    have h6 := mul_le_mul_of_nonneg_right h1 (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2 ^ 24)
    refine (sub_le_self _ (by positivity)).trans (h6.trans (by norm_num))

/-! ## The reciprocal -/

/-- **`1 / q`** for `q` from a half on, infinity among them: zero where the reciprocal is below the normal numbers. -/
theorem recip {q r : ℕ} (h : Float.Holds .rcp true [q] r) (hq : q ≤ top) (lo : 1 / 2 ≤ mag f32 q) :
    ∃ m, Word f32 r false m ∧ mag f32 m ≤ 1 / mag f32 q * (1 + 4 / 2 ^ 23) + 1 / 2 ^ 146 ∧ (mag f32 q ≤ 2 ^ 100 → 1 / mag f32 q * (1 - 4 / 2 ^ 23) ≤ mag f32 m) ∧ (2 ^ 127 * (7 / 8) ≤ mag f32 q → mag f32 m = 0) := by
  have zero : mag f32 0 = 0 := by unfold mag sig; simp
  obtain ⟨-, h⟩ := h
  rcases Nat.lt_or_eq_of_le hq with h1 | rfl
  · have w : Word f32 q false q := ⟨by rw [top_eq] at h1; omega, (Nat.zero_add q).symm⟩
    have hc : ¬q < 2 ^ 23 := fun h => by
      have := (mag_strict f32).monotone h.le
      rw [mag_least.2.1] at this
      have : (1 : ℝ) / 2 ≤ 1 / 2 ^ 126 := by linarith
      norm_num at this
    simp only [List.map_cons, List.map_nil, ex_flush w, ite_eq_right hc] at h
    obtain ⟨n, hn⟩ : ∃ n, sig 23 q = n + 1 := ⟨sig 23 q - 1, by unfold sig; split <;> omega⟩
    have hv : ((Ex.num false (n + 1) 1 (last 127 23 q)).toRat : ℝ) = mag f32 q := by
      have := coded_value f32 false q
      rw [coded, show sig f32.fracWidth q = n + 1 from hn] at this
      refine Eq.trans this ?_; simp
    rw [hn] at h
    simp only [Fn.special, Ex.finNZ, ite_true, Fn.bound, Option.some.injEq, forall_eq', Fn.real, List.map_cons, List.map_nil, hv] at h
    obtain ⟨r', hf, hr⟩ := h
    have hi : mag f32 q ≤ 2 ^ 128 := by rw [← mag_least.2.2.2.2]; exact (mag_strict f32).monotone h1.le
    rw [one_div (mag f32 q)]
    generalize hQ : mag f32 q = Q at *
    have Q0 : 0 < Q := by linarith
    have y0 : 0 < Q⁻¹ := by positivity
    have ylo : (1 : ℝ) / 2 ^ 128 ≤ Q⁻¹ := by rw [one_div]; exact inv_anti₀ Q0 hi
    have yhi : Q⁻¹ ≤ 2 := by have := inv_anti₀ (by norm_num) lo; norm_num at this; exact this
    have small : Q ≤ 2 ^ 100 → (1 : ℝ) / 2 ^ 100 ≤ Q⁻¹ := fun h => by rw [one_div]; exact inv_anti₀ Q0 h
    have large : 2 ^ 127 * (7 / 8) ≤ Q → Q⁻¹ ≤ 8 / 7 / 2 ^ 127 := fun h => by
      have := inv_anti₀ (by norm_num) h; refine this.trans (le_of_eq ?_); norm_num
    generalize Q⁻¹ = y at *
    obtain ⟨c', hc', hm⟩ := stepped hf hr
    obtain ⟨k1, k2, k3⟩ := rounds_pos y0 hc'
    have low := k2 (1 / 2 ^ 128) (by norm_num) ylo
    have up := k3 (yhi.trans (by norm_num))
    have hc2 : 1 < c' := by
      by_contra! h
      have := (mag_strict f32).monotone h
      rw [mag_least.1] at this
      have : (1 : ℝ) / 2 ^ 128 * (1 - 1 / 2 ^ 24) - 1 / 2 ^ 150 ≤ 1 / 2 ^ 149 := by linarith
      norm_num at this
    obtain ⟨m, g1, g2, g3, rfl⟩ := hm hc2 k1
    have up' := steps (by decide : 1 ≤ 2) g2
    have down := steps (by decide : 1 ≤ 2) g3
    have mup : mag f32 m ≤ y * (1 + 4 / 2 ^ 23) + 1 / 2 ^ 146 := by norm_num at up up' ⊢; linarith
    have fits : m ≤ f32.maxFin := below_top g1 (by norm_num at mup ⊢; linarith)
    by_cases hm : m < 2 ^ 23
    · rw [ite_eq_left hm]
      refine ⟨0, ⟨by decide, by decide⟩, by rw [zero]; positivity, fun h => ?_, fun _ => zero⟩
      exfalso
      have := (mag_strict f32).monotone hm.le
      rw [mag_least.2.1] at this
      have := k2 _ (by norm_num) (small h)
      norm_num at this down
      linarith
    · rw [ite_eq_right hm]
      refine ⟨m, ⟨fits, (Nat.zero_add m).symm⟩, mup, fun h => ?_, fun h => ?_⟩
      · have := k2 y (yhi.trans (by norm_num)) le_rfl
        have := small h
        norm_num at *
        linarith
      · exfalso
        have h2 := large h
        have h3 : mag f32 c' < mag f32 (2 ^ 23 - 1) := by rw [mag_least.2.2.1]; norm_num at up h2 ⊢; linarith
        have := (mag_strict f32).lt_iff_lt.1 h3
        omega
  · have h2 : r = 0 := by
      have e : f32.ex true top = .inf false := by decide +kernel
      simp only [List.map_cons, List.map_nil, e, Fn.special, Ex.finNZ, Bool.false_eq_true, ite_false, Float.one, Ex.div] at h
      rw [show f32.round .rn true false (.num (false != false) 0 1 0) = some 0 by decide +kernel] at h
      exact h
    subst h2
    rw [mag_least.2.2.2.2]
    exact ⟨0, ⟨by decide, by decide⟩, by rw [zero]; positivity, fun h => absurd h (by norm_num), fun _ => zero⟩
end Lachesis.MegaMoeEightGpus.Near
