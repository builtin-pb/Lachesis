import Kernels.MegaMoeEightGpus.NearGate

/-! # The bound: one number between the products, before it is FP8 -/

namespace Lachesis.MegaMoeEightGpus.Near
open Lachesis.Float
open Lachesis.MegaMoeEightGpus.Work (value silu)

set_option maxRecDepth 4096

theorem log2e_word : Word f32 log2e false log2e ∧ value f32 log2e = 12102203 / 2 ^ 23 := by
  have w : Word f32 log2e false log2e := ⟨by decide, by decide⟩
  refine ⟨w, ?_⟩
  rw [w.value o32, show mag f32 log2e = (12102203 : ℕ) * 2 ^ (-23 : ℤ) from rfl]; norm_num

variable {g s p q r b : ℕ}

/-- **The gate times its sigmoid**, by the approximate power and reciprocal: within `2 ^ -19` of itself and one. -/
theorem gated {sg : Bool} {c : ℕ} (hg : Word bf16 g sg c) (hi : value bf16 g ≤ 10) (far : |value bf16 g| ≤ 2 ^ 102)
    (h1 : Times ((2 ^ 16 * g) ^^^ 2 ^ 31) log2e s) (h2 : Float.Holds .ex2 true [s] p) (h3 : Plus one p q) (h4 : Float.Holds .rcp true [q] r) (h5 : Times (2 ^ 16 * g) r b) :
    ∃ sb cb, Word f32 b sb cb ∧ |value f32 b - silu (value bf16 g)| ≤ (|silu (value bf16 g)| + 1) / 2 ^ 19 := by
  obtain ⟨w1, v1, w2, v2⟩ := wide hg
  have hv := silu_small hi
  -- the power's exponent
  obtain ⟨ss, cs, ws, es⟩ := times h1 (w2.fin o32) (log2e_word.1.fin o32) (by
    rw [v2, log2e_word.2, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 12102203 / 2 ^ 23)]; norm_num at far ⊢; linarith)
  rw [v2, log2e_word.2] at es
  set γ := value bf16 g with hγ
  have a0 := abs_nonneg γ
  have es : |value f32 s + γ * (12102203 / 2 ^ 23)| ≤ |γ| * (12102203 / 2 ^ 47) + 1 / 2 ^ 150 := by
    rw [show value f32 s + γ * (12102203 / 2 ^ 23) = value f32 s - -γ * (12102203 / 2 ^ 23) by ring]
    refine es.trans (le_of_eq ?_)
    rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 12102203 / 2 ^ 23)]; ring
  have es1 := abs_le.1 es
  have γ1 := abs_le.1 (le_refl |γ|)
  have ag : |γ| ≤ 10 ∨ |γ| = -γ := by
    rcases abs_cases γ with ⟨h, -⟩ | ⟨h, -⟩
    · exact .inl (by rw [h]; exact hi)
    · exact .inr h
  obtain ⟨S, hS, hp, plo, phi⟩ := power h2 ws (by norm_num at es1 ⊢; rcases ag with h | h <;> linarith)
  have hS1 := abs_le.1 hS
  obtain ⟨hq, qlo, qhi⟩ := plus_one h3 hp
  have p0 := mag_nonneg f32 p
  obtain ⟨m, wr, rhi, rlo, rz⟩ := recip h4 hq (by have := qlo 1 (by norm_num) (by linarith); norm_num at this ⊢; linarith)
  have vr : value f32 r = mag f32 m := by rw [wr.value o32]; simp
  have r0 := mag_nonneg f32 m
  -- the product before its rounding
  have key : |γ * mag f32 m - silu γ| ≤ (5 * |silu γ| + 8) / 2 ^ 23 := by
    by_cases lo : -64 ≤ γ
    · have l1 := Real.log_two_gt_d9
      have l2 := Real.log_two_lt_d9
      have rp : (2 : ℝ) ^ S = Real.exp (-γ + (Real.log 2 * S + γ)) := by rw [Real.rpow_def_of_pos (by norm_num)]; congr 1; ring
      have g64 : |γ| ≤ 64 := abs_le.2 ⟨lo, by linarith⟩
      have hθ : |Real.log 2 * S + γ| ≤ (|γ| + 1) / 2 ^ 23 := by
        have e : Real.log 2 * S + γ = Real.log 2 * (S + γ * (12102203 / 2 ^ 23)) + γ * (1 - Real.log 2 * (12102203 / 2 ^ 23)) := by ring
        have e1 : |S + γ * (12102203 / 2 ^ 23)| ≤ |γ| * (12102203 / 2 ^ 47) + 1 / 2 ^ 125 := by
          rw [abs_le]; norm_num at es1 hS1 ⊢; constructor <;> linarith
        have e2 : |1 - Real.log 2 * (12102203 / 2 ^ 23)| ≤ 1 / 2 ^ 25 := by rw [abs_le]; norm_num; constructor <;> linarith
        rw [e]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < Real.log 2)]
        have e3 := mul_le_mul (show Real.log 2 ≤ 7 / 10 by linarith) e1 (abs_nonneg _) (by norm_num)
        have e4 := mul_le_mul_of_nonneg_left e2 a0
        norm_num at e3 e4 ⊢; linarith
      have s1 : S ≤ 126 := by norm_num at es1 hS1 ⊢; linarith
      have s2 : -100 ≤ S := by norm_num at es1 hS1 ⊢; linarith
      have y1 : (2 : ℝ) ^ S ≤ 2 ^ 126 := by
        have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) s1
        rwa [show (126 : ℝ) = ((126 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
      have y2 : 1 / 2 ^ 100 ≤ (2 : ℝ) ^ S := by
        have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) s2
        rwa [Real.rpow_neg (by norm_num), show (100 : ℝ) = ((100 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← one_div] at this
      have y3 := plo _ y2 (y1.trans (by norm_num)) le_rfl
      have y4 := phi y1
      -- the sum is not large, since the gate is not far below zero
      have y5 : (2 : ℝ) ^ S ≤ 2 ^ 99 := by
        have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (show S ≤ 99 by norm_num at es1 hS1 ⊢; linarith)
        rwa [show (99 : ℝ) = ((99 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
      have q1 := qlo (1 + mag f32 p) (by norm_num at *; linarith) le_rfl
      have q2 := qhi (by norm_num at *; linarith)
      have q3 : mag f32 q ≤ 2 ^ 100 := by norm_num at *; linarith
      have r1 := rlo q3
      have Q0 : 1 / 2 ≤ mag f32 q := by norm_num at *; linarith
      have r2 : 1 / 2 ^ 100 ≤ 1 / mag f32 q := one_div_le_one_div_of_le (by linarith) q3
      refine sigmoid_near lo hi hθ (P := mag f32 p) (Q := mag f32 q) ?_ ?_ ?_
      · rw [← rp, abs_le]; constructor <;> linarith
      · rw [abs_le]; norm_num at *; constructor <;> linarith
      · generalize 1 / mag f32 q = v at *
        rw [abs_le]; norm_num at *; constructor <;> linarith
    · push Not at lo
      have e : |γ| = -γ := abs_of_neg (by linarith)
      have far' := silu_far lo.le
      have hz : |γ| * mag f32 m ≤ 1 / 2 ^ 60 := by
        by_cases h127 : 127 ≤ S
        · have t1 := plo (2 ^ 127) (by norm_num) le_rfl (by
            have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h127
            rwa [show (127 : ℝ) = ((127 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this)
          have t2 := qlo (2 ^ 127 * (1 - 4 / 2 ^ 23)) (by norm_num) (by linarith)
          rw [rz (by norm_num at t2 ⊢; linarith), mul_zero]; positivity
        · push Not at h127
          have t0 : 92 ≤ S := by norm_num at es1 hS1 ⊢; linarith
          have t1 := plo (2 ^ 92) (by norm_num) (by norm_num) (by
            have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) t0
            rwa [show (92 : ℝ) = ((92 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this)
          have t2 := qlo (2 ^ 92 * (1 - 4 / 2 ^ 23)) (by norm_num) (by linarith)
          have t3 : 2 ^ 91 ≤ mag f32 q := by norm_num at t2 ⊢; linarith
          have t4 := one_div_le_one_div_of_le (by positivity) t3
          have t5 : mag f32 m ≤ 1 / 2 ^ 90 := by
            generalize 1 / mag f32 q = v at *
            norm_num at rhi t4 ⊢; linarith
          have t6 : |γ| ≤ 128 := by norm_num at es1 hS1 ⊢; linarith
          exact (mul_le_mul t6 t5 r0 (by norm_num)).trans (by norm_num)
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_nonneg r0]
      have := abs_nonneg (silu γ)
      norm_num at hz far' ⊢; linarith
  have b1 := abs_le.1 key
  have n0 := abs_nonneg (silu γ)
  have b2 : |γ * mag f32 m| ≤ |silu γ| + (5 * |silu γ| + 8) / 2 ^ 23 := by
    have := abs_sub_abs_le_abs_sub (γ * mag f32 m) (silu γ); linarith
  obtain ⟨sb, cb, wb, eb⟩ := times h5 (w1.fin o32) (wr.fin o32) (by rw [v1, vr]; norm_num at b2 ⊢; linarith)
  rw [v1, vr] at eb
  refine ⟨sb, cb, wb, (abs_sub_le _ (γ * mag f32 m) _).trans ?_⟩
  norm_num at eb key b2 ⊢; linarith

/-- **A number between the products**, before FP8: the weight times the gated sigmoid times the held value, up to the last two roundings; the gate and the value as their bf16 gives them. -/
theorem activated {gate val w a : ℕ} (h : Activated gate val w a) (fg : (f32.ex false gate).fin = true) (fv : (f32.ex false val).fin = true) (bg : |value f32 gate| ≤ 2 ^ 101) (bv : |value f32 val| ≤ 2 ^ 101) (fw : (f32.ex false w).fin = true) (bw : |value f32 w| ≤ 2 ^ 20) :
    ∃ γ υ B : ℝ, |γ - value f32 gate| ≤ |value f32 gate| / 2 ^ 8 + 1 / 2 ^ 134 ∧ |υ - value f32 val| ≤ |value f32 val| / 2 ^ 8 + 1 / 2 ^ 134 ∧ |B - silu (min γ 10)| ≤ (|silu (min γ 10)| + 1) / 2 ^ 19 ∧
      (∃ s c, Word f32 a s c) ∧ |value f32 a| ≤ 2 ^ 28 ∧ |value f32 a - value f32 w * (B * max (-10) (min υ 10))| ≤ |value f32 w| * (|B| * |max (-10) (min υ 10)|) / 2 ^ 22 + 1 / 2 ^ 129 := by
  obtain ⟨g₁, g, u₁, u₂, u₃, s, p, q, r, b, c, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  obtain ⟨sg, cg, wg, eg⟩ := narrow h1 fg (bg.trans (by norm_num))
  obtain ⟨su, cu, wu, eu⟩ := narrow h3 fv (bv.trans (by norm_num))
  obtain ⟨sh, ch, wh, vh⟩ := held h2 wg
  obtain ⟨cd, wd, vd⟩ := clipped h4 h5 wu
  have hi : value bf16 g ≤ 10 := by rw [vh]; exact min_le_right _ _
  have bg1 : |value bf16 g₁| ≤ 2 ^ 102 := by
    have := abs_sub_abs_le_abs_sub (value bf16 g₁) (value f32 gate); norm_num at *; linarith
  have far : |value bf16 g| ≤ 2 ^ 102 := by
    rw [vh]
    rcases min_choice (value bf16 g₁) 10 with h | h <;> rw [h]
    · exact bg1
    · norm_num
  obtain ⟨sb, cb, wb, eb⟩ := gated wh hi far h6 h7 h8 h9 h10
  have hs := silu_small hi
  obtain ⟨-, vU, -, -⟩ := wide wd
  have wU := (wide wd).1
  have hU : |max (-10) (min (value bf16 u₁) 10)| ≤ 10 := abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
  rw [vh] at eb hs
  refine ⟨value bf16 g₁, value bf16 u₁, value f32 b, eg, eu, eb, ?_⟩
  rw [vd] at vU
  generalize max (-10) (min (value bf16 u₁) 10) = U at *
  have hB : |value f32 b| ≤ 11 := by
    have := abs_sub_abs_le_abs_sub (value f32 b) (silu (min (value bf16 g₁) 10)); norm_num at *; linarith
  generalize silu (min (value bf16 g₁) 10) = V at *
  have hBU : |value f32 b * U| ≤ 110 := by rw [abs_mul]; exact (mul_le_mul hB hU (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨sc, cc, wc, ec⟩ := times h11 (wb.fin o32) (wU.fin o32) (by rw [vU]; exact hBU.trans (by norm_num))
  rw [vU] at ec
  have hc : |value f32 c| ≤ |value f32 b * U| * (1 + 1 / 2 ^ 24) + 1 / 2 ^ 150 := by
    have := abs_sub_abs_le_abs_sub (value f32 c) (value f32 b * U); linarith
  have w0 := abs_nonneg (value f32 w)
  have hcw : |value f32 c * value f32 w| ≤ |value f32 b * U| * |value f32 w| * (1 + 1 / 2 ^ 24) + 1 / 2 ^ 130 := by
    rw [abs_mul]
    have := mul_le_mul_of_nonneg_right hc w0
    have : (1 : ℝ) / 2 ^ 150 * |value f32 w| ≤ 1 / 2 ^ 130 := (mul_le_mul_of_nonneg_left bw (by positivity)).trans (by norm_num)
    linarith
  have hBW : |value f32 b * U| * |value f32 w| ≤ 110 * 2 ^ 20 := mul_le_mul hBU bw w0 (by norm_num)
  have hBW0 : 0 ≤ |value f32 b * U| * |value f32 w| := by positivity
  obtain ⟨sa, ca, wa, ea⟩ := times h12 (wc.fin o32) fw (by norm_num at hcw hBW ⊢; linarith)
  have hd : |value f32 c * value f32 w - value f32 w * (value f32 b * U)| ≤ |value f32 b * U| * |value f32 w| / 2 ^ 24 + 1 / 2 ^ 130 := by
    rw [show value f32 c * value f32 w - value f32 w * (value f32 b * U) = (value f32 c - value f32 b * U) * value f32 w by ring, abs_mul]
    have := mul_le_mul_of_nonneg_right ec w0
    have : (1 : ℝ) / 2 ^ 150 * |value f32 w| ≤ 1 / 2 ^ 130 := (mul_le_mul_of_nonneg_left bw (by positivity)).trans (by norm_num)
    linarith
  refine ⟨⟨sa, ca, wa⟩, ?_, ?_⟩
  · have := abs_sub_abs_le_abs_sub (value f32 a) (value f32 c * value f32 w); norm_num at *; linarith
  · rw [← abs_mul, mul_comm |value f32 w|]
    refine (abs_sub_le _ (value f32 c * value f32 w) _).trans ?_
    norm_num at *; linarith
end Lachesis.MegaMoeEightGpus.Near
