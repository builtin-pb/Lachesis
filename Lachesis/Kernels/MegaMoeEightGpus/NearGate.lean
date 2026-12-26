import Kernels.MegaMoeEightGpus.NearSigmoid

/-! # The bound: `w · g σ(g) · u` as the kernel reckons it -/

namespace Lachesis.MegaMoeEightGpus.Near
open Lachesis.Float
open Lachesis.MegaMoeEightGpus.Work (value silu)

/-! ## `g σ(g)` -/

/-- **Its slope is below 9/8.** -/
theorem silu_near (a b : ℝ) : |silu a - silu b| ≤ 9 / 8 * |a - b| := by
  have pos : ∀ x : ℝ, 0 < 1 + Real.exp (-x) := fun x => by positivity
  have der : ∀ x ∈ Set.univ, HasDerivWithinAt silu ((1 * (1 + Real.exp (-x)) - x * (0 + Real.exp (-x) * -1)) / (1 + Real.exp (-x)) ^ 2) Set.univ x := fun x _ => by
    have h1 : HasDerivAt (fun x : ℝ => 1 + Real.exp (-x)) (0 + Real.exp (-x) * -1) x := (hasDerivAt_const x 1).add ((hasDerivAt_neg x).exp)
    exact ((hasDerivAt_id x).div h1 (pos x).ne').hasDerivWithinAt
  have bound : ∀ x ∈ Set.univ, ‖(1 * (1 + Real.exp (-x)) - x * (0 + Real.exp (-x) * -1)) / (1 + Real.exp (-x)) ^ 2‖ ≤ 9 / 8 := fun x _ => by
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by have := pos x; positivity : 0 < (1 + Real.exp (-x)) ^ 2), div_le_iff₀ (by have := pos x; positivity)]
    have e0 := Real.exp_pos (-x)
    have h1 := Real.add_one_le_exp (-x)
    -- `8 x ≤ eˣ + 10`
    have h2 : 8 * x ≤ Real.exp x + 10 := by
      have h3 : (8 : ℝ) ≤ Real.exp (9 / 4) := by
        have a1 := Real.exp_one_gt_d9
        have a2 := Real.add_one_le_exp (1 / 4)
        have a3 : Real.exp (9 / 4) = Real.exp 1 * Real.exp 1 * Real.exp (1 / 4) := by rw [← Real.exp_add, ← Real.exp_add]; norm_num
        have a4 : (2.7 : ℝ) * 2.7 ≤ Real.exp 1 * Real.exp 1 := mul_le_mul (by linarith) (by linarith) (by norm_num) (by positivity)
        rw [a3]
        have := mul_le_mul a4 a2 (by norm_num) (by positivity)
        linarith
      have h4 := Real.add_one_le_exp (x - 9 / 4)
      have h5 : Real.exp x = Real.exp (9 / 4) * Real.exp (x - 9 / 4) := by rw [← Real.exp_add]; ring_nf
      by_cases h : x ≤ 5 / 4
      · have := Real.exp_pos x; linarith
      · have := mul_le_mul h3 h4 (by linarith) (by positivity)
        linarith
    have h6 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
    have h7 := mul_le_mul_of_nonneg_right h2 e0.le
    generalize Real.exp (-x) = e at *
    generalize Real.exp x = E at *
    rw [abs_le]
    constructor <;> nlinarith
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le der bound convex_univ (Set.mem_univ b) (Set.mem_univ a)
  simpa [Real.norm_eq_abs] using this

/-- What the errors of a sigmoid cost: `g ^ 2 σ(g) (1 - σ(g))` and `g σ (1 - σ)` are small. -/
theorem bell (g : ℝ) : |g| * (Real.exp (-g) * (1 / (1 + Real.exp (-g))) * (1 / (1 + Real.exp (-g)))) ≤ 1 ∧ |g| ^ 2 * (Real.exp (-g) * (1 / (1 + Real.exp (-g))) * (1 / (1 + Real.exp (-g)))) ≤ 2 := by
  have h0 := Real.exp_pos (-g)
  have key : Real.exp |g| * (Real.exp (-g) * (1 / (1 + Real.exp (-g))) * (1 / (1 + Real.exp (-g)))) ≤ 1 := by
    have e : Real.exp |g| * (Real.exp (-g) * (1 / (1 + Real.exp (-g))) * (1 / (1 + Real.exp (-g)))) = Real.exp |g| * Real.exp (-g) / (1 + Real.exp (-g)) ^ 2 := by field_simp
    rw [e, div_le_one (by positivity)]
    rcases abs_cases g with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    · rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]; nlinarith
    · nlinarith
  have h1 := Real.add_one_le_exp |g|
  have h2 := Real.quadratic_le_exp_of_nonneg (abs_nonneg g)
  have h3 : 0 ≤ Real.exp (-g) * (1 / (1 + Real.exp (-g))) * (1 / (1 + Real.exp (-g))) := by positivity
  generalize Real.exp (-g) * (1 / (1 + Real.exp (-g))) * (1 / (1 + Real.exp (-g))) = z at *
  have a0 := abs_nonneg g
  constructor
  · exact (mul_le_mul_of_nonneg_right (by linarith) h3).trans key
  · have := mul_le_mul_of_nonneg_right (show |g| ^ 2 / 2 ≤ Real.exp |g| by linarith) h3
    linarith

theorem silu_abs (g : ℝ) : |silu g| = |g| * (1 / (1 + Real.exp (-g))) := by
  have : 0 < 1 + Real.exp (-g) := by positivity
  unfold silu; rw [abs_div, abs_of_pos this]; ring
/-- At most the gate, and next to nothing far below zero. -/
theorem silu_small {g : ℝ} (h : g ≤ 10) : |silu g| ≤ 10 := by
  rw [silu_abs]
  have pos := Real.exp_pos (-g)
  rw [mul_one_div, div_le_iff₀ (by positivity)]
  rcases abs_cases g with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
  · linarith
  · have := Real.add_one_le_exp (-g); linarith
theorem silu_far {g : ℝ} (h : g ≤ -64) : |silu g| ≤ 1 / 2 ^ 30 := by
  rw [silu_abs]
  obtain ⟨x, rfl⟩ : ∃ x, g = -x := ⟨-g, by ring⟩
  have hx : 64 ≤ x := by linarith
  rw [neg_neg, abs_neg, abs_of_pos (by linarith), mul_one_div, div_le_iff₀ (by positivity)]
  have h1 := Real.quadratic_le_exp_of_nonneg (show 0 ≤ x / 8 by linarith)
  have h2 : x / 2 ≤ Real.exp (x / 8) := by nlinarith
  have h3 : (x / 2) ^ 8 ≤ Real.exp x := by
    have := pow_le_pow_left₀ (by linarith) h2 8
    rwa [← Real.exp_natCast_mul, show ((8 : ℕ) : ℝ) * (x / 8) = x by push_cast; ring] at this
  have h4 : (32 : ℝ) ^ 7 ≤ (x / 2) ^ 7 := pow_le_pow_left₀ (by norm_num) (by linarith) 7
  have h5 : x / 2 * 32 ^ 7 ≤ (x / 2) ^ 8 := by
    have := mul_le_mul_of_nonneg_left h4 (show 0 ≤ x / 2 by linarith)
    calc _ ≤ _ := this
      _ = _ := by ring
  norm_num at h5 ⊢
  linarith

/-! ## The sigmoid's errors -/

theorem inv_near {a b t : ℝ} (hb : 0 < b) (t0 : 0 ≤ t) (ht : t ≤ 1 / 100) (h : |a - b| ≤ t * b) : 0 < a ∧ |1 / a - 1 / b| ≤ 102 / 100 * t * (1 / b) := by
  have h1 := abs_le.1 h
  have ha : 99 / 100 * b ≤ a := by nlinarith
  have a0 : 0 < a := by linarith
  refine ⟨a0, ?_⟩
  have e : 1 / a - 1 / b = -(a - b) / (a * b) := by field_simp; ring
  rw [e, abs_div, abs_neg, abs_of_pos (mul_pos a0 hb), div_le_iff₀ (mul_pos a0 hb)]
  have e2 : 102 / 100 * t * (1 / b) * (a * b) = 102 / 100 * t * a := by field_simp
  rw [e2]
  refine h.trans ?_
  have := mul_le_mul_of_nonneg_left ha t0
  nlinarith

/-- **From the power to the reciprocal**, for a gate that is not far below zero: `P` the power, `Q` one more, `R` the reciprocal. -/
theorem sigmoid_near {g θ P Q R : ℝ} (lo : -64 ≤ g) (hi : g ≤ 10) (hθ : |θ| ≤ (|g| + 1) / 2 ^ 23) (hP : |P - Real.exp (-g + θ)| ≤ Real.exp (-g + θ) * (4 / 2 ^ 23)) (hQ : |Q - (1 + P)| ≤ (1 + P) * (6 / 2 ^ 24 / 5)) (hR : |R - 1 / Q| ≤ 1 / Q * (41 / 10 / 2 ^ 23)) :
    |g * R - silu g| ≤ (5 * |silu g| + 8) / 2 ^ 23 := by
  have g0 := abs_nonneg g
  have g64 : |g| ≤ 64 := abs_le.2 ⟨lo, by linarith⟩
  have t0 := abs_nonneg θ
  have exp1 := Real.abs_exp_sub_one_sub_id_le (x := θ) (hθ.trans (by norm_num; linarith))
  rw [Real.exp_add] at hP
  obtain ⟨b1, b2⟩ := bell g
  rw [show g * R - silu g = g * (R - 1 / (1 + Real.exp (-g))) by unfold silu; ring, abs_mul, silu_abs]
  have E0 := Real.exp_pos (-g)
  generalize Real.exp (-g) = E at *
  generalize Real.exp θ = X at *
  -- the power is near
  have hX : |X - 1| ≤ 1001 / 1000 * ((|g| + 1) / 2 ^ 23) := by
    have h1 : |X - 1| ≤ θ ^ 2 + |θ| := by simpa using (abs_sub_le (X - 1) θ 0).trans (add_le_add_left exp1 _)
    have h2 : θ ^ 2 ≤ 1 / 1000 * |θ| := by
      rw [← sq_abs, sq]; refine mul_le_mul_of_nonneg_right (hθ.trans ?_) t0; norm_num; linarith
    linarith
  set δ := (102 / 100 * |g| + 51 / 10) / 2 ^ 23 with hδ
  have δ0 : 0 ≤ δ := by positivity
  have δ1 : δ ≤ 1 / 1000 := by rw [hδ]; norm_num; linarith
  have hPE : |P - E| ≤ E * δ := by
    have h1 := abs_le.1 hX
    have h2 := abs_le.1 hP
    have h3 : |P - E * X| ≤ E * (101 / 100 * (4 / 2 ^ 23)) := by
      refine hP.trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ E0.le
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      norm_num at h1 ⊢; linarith
    have h4 : |E * X - E| ≤ E * (1001 / 1000 * ((|g| + 1) / 2 ^ 23)) := by
      rw [show E * X - E = E * (X - 1) by ring, abs_mul, abs_of_pos E0]; exact mul_le_mul_of_nonneg_left hX E0.le
    refine (abs_sub_le _ (E * X) _).trans ((add_le_add h3 h4).trans ?_)
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ E0.le
    rw [hδ]; norm_num; linarith
  -- one more, and its reciprocal
  set σ := 1 / (1 + E) with hσ
  have σ0 : 0 < σ := by positivity
  have hE : E * σ ≤ 1 := by rw [hσ, mul_one_div, div_le_one (by positivity)]; linarith
  have hE0 : 0 < E * σ := by positivity
  obtain ⟨p1, p2⟩ := inv_near (a := 1 + P) (b := 1 + E) (t := E * σ * δ) (by positivity) (by positivity) (by nlinarith) (by
    rw [show 1 + P - (1 + E) = P - E by ring]; refine hPE.trans (le_of_eq ?_); rw [hσ]; field_simp)
  obtain ⟨q1, q2⟩ := inv_near (a := Q) (b := 1 + P) (t := 6 / 2 ^ 24 / 5) p1 (by positivity) (by norm_num) (by rw [mul_comm]; exact hQ)
  rw [← hσ] at p2
  have u0 : 0 < 1 / (1 + P) := by positivity
  generalize 1 / (1 + P) = u at *
  generalize 1 / Q = v at *
  have z0 : 0 ≤ E * σ * σ := by positivity
  have hz : E * σ * δ * σ = E * σ * σ * δ := by ring
  have k1 : E * σ * σ ≤ σ := by nlinarith
  have k2 : E * σ * σ * δ ≤ σ * (1 / 1000) := mul_le_mul k1 δ1 δ0 σ0.le
  have key : |R - σ| ≤ 485 / 100 / 2 ^ 23 * σ + 102 / 100 * (E * σ * σ * δ) := by
    have p2 : |u - σ| ≤ 102 / 100 * (E * σ * σ * δ) := by rw [← hz]; linarith
    have r1 := abs_le.1 hR
    have r2 := abs_le.1 p2
    have r3 := abs_le.1 q2
    rw [abs_le]
    norm_num at *
    constructor <;> linarith
  refine (mul_le_mul_of_nonneg_left key g0).trans ?_
  have e : |g| * (485 / 100 / 2 ^ 23 * σ + 102 / 100 * (E * σ * σ * δ)) = 485 / 100 / 2 ^ 23 * (|g| * σ) + 102 / 100 / 2 ^ 23 * (102 / 100 * (|g| ^ 2 * (E * σ * σ)) + 51 / 10 * (|g| * (E * σ * σ))) := by rw [hδ]; ring
  rw [e]
  have s0 : 0 ≤ |g| * σ := by positivity
  generalize |g| * σ = s at *
  generalize |g| ^ 2 * (E * σ * σ) = b at *
  generalize |g| * (E * σ * σ) = c at *
  norm_num
  linarith
end Lachesis.MegaMoeEightGpus.Near
