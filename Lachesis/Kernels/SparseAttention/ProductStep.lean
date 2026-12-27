import Kernels.SparseAttention.ProductTile

/-! # Transport the numerator to the next center

`Q`, `U` and `S` are the shifted numerator, sum of absolute products and
mass after `t` tiles. The error relative to `U` pays for one bf16 conversion
of each weight and a linear number of rescalings and products. The small
absolute allowance uses the bound `m` on the values. -/

namespace Lachesis.SparseAttention.Product
open Lachesis.Float (f32 bf16)
local notation "f[" x "]" => value f32 x
local notation "b[" x "]" => value bf16 x

structure Bound (t T m Q U S : ℝ) (x : Nat) : Prop where
  fin : (f32.ex false x).fin = true
  raw : |f[x]| ≤ t*2^30
  range : |Q| ≤ U
  size : U ≤ S*m
  mass : S ≤ t*6400
  error : |f[x]-Q| ≤ (0.004 + T/90000 + t*(0.000008 + T/4000000))*U + t/2^19*m

variable {t T m Q U S R : ℝ} {x g c w : Nat}

/-- Before the first selection the factor has no useful relative bound.
The sum of absolute products then vanishes, so its whole contribution
comes from the absolute allowance. -/
private theorem scale (h : Bound t T m Q U S x)
    (ht : 0 ≤ t) (ht' : t ≤ 32) (hT : 0 ≤ T) (hT' : T ≤ 1024)
    (hm : 0 ≤ m) (hr : 0 ≤ R) (hg : |f[g]| ≤ 1.001)
    (he : S ≠ 0 → |f[g]-R| ≤ (0.0000001*T + 0.000001)*R + 1/2^145) :
    |f[x]*f[g]-Q*R| ≤
      (0.004 + T/90000 + t*(0.000008 + T/4000000) + 0.000002 + T/5000000)*(U*R) +
      (t/2^19 + 1/2^23)*m := by
  let δ := 0.004 + T/90000 + t*(0.000008 + T/4000000)
  have hd : 0 ≤ δ := by unfold δ; positivity
  have hd' : δ ≤ 0.025 := by
    unfold δ
    linarith only [ht', hT', mul_le_mul ht' hT' hT (by norm_num)]
  have hu := (abs_nonneg _).trans h.range
  have hs : U ≤ 2^18*m := by
    have hS : S ≤ 2^18 := by linarith only [h.mass, ht']
    exact h.size.trans (mul_le_mul_of_nonneg_right hS hm)
  have hg' : |f[g]-R| * U ≤ (0.0000001*T + 0.000001)*(U*R) + m/2^127 := by
    by_cases h₀ : S = 0
    · have hu' : U = 0 := le_antisymm (by simpa only [h₀, zero_mul] using h.size) hu
      rw [hu', mul_zero, zero_mul, mul_zero, zero_add]
      positivity
    · linarith only [mul_le_mul_of_nonneg_right (he h₀) hu, hs]
  have hf := abs_sub_abs_le_abs_sub f[g] R
  rw [abs_of_nonneg hr] at hf
  have hf' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hf hu) hd
  have hx := h.error
  change |f[x]-Q| ≤ δ*U + t/2^19*m at hx
  have hr' := mul_nonneg hu hr
  have sum := abs_sub_le (f[x]*f[g]) (Q*f[g]) (Q*R)
  rw [← sub_mul, ← mul_sub, abs_mul, abs_mul] at sum
  change |f[x]*f[g]-Q*R| ≤ (δ + 0.000002 + T/5000000)*(U*R) + (t/2^19 + 1/2^23)*m
  linarith only [sum, mul_le_mul_of_nonneg_right hx (abs_nonneg f[g]),
    mul_le_mul_of_nonneg_right h.range (abs_nonneg (f[g]-R)), hg', hf',
    mul_le_mul_of_nonneg_right hd' (mul_nonneg (abs_nonneg (f[g]-R)) hu),
    mul_le_mul_of_nonneg_right hg (mul_nonneg ht hm), mul_le_mul_of_nonneg_right ht' hm,
    hm, hr', mul_nonneg hT hr']

private theorem rescale (h : Bound t T m Q U S x)
    (ht : 0 ≤ t) (ht' : t ≤ 32) (hT : 0 ≤ T) (hT' : T ≤ 1024)
    (hm : 1/2^100 ≤ m) (hr : 0 ≤ R)
    (fg : (f32.ex false g).fin = true) (sg : |f[g]| ≤ 1.001)
    (eg : S ≠ 0 → |f[g]-R| ≤ (0.0000001*T + 0.000001)*R + 1/2^145)
    (hc : G .mul [x,g] c ∨ c = x ∧ (x = 0 ∨ g = one)) :
    (f32.ex false c).fin = true ∧ |f[c]| ≤ t*2^30 + 2^27 ∧
    |f[c]| ≤ 1.04*(U*R) + m/2^12 ∧
    |f[c]-Q*R| ≤
      (0.004 + T/90000 + t*(0.000008 + T/4000000) + 0.000003 + T/5000000)*(U*R) +
      (t/2^19 + 1/2^22)*m := by
  have hm' : 0 ≤ m := by linarith only [hm]
  have sp : |f[x]*f[g]| ≤ t*2^30*1.001 := by
    rw [abs_mul]
    exact mul_le_mul h.raw sg (abs_nonneg _) (by positivity)
  have fp : (f32.ex false c).fin = true ∧
      |f[c]-f[x]*f[g]| ≤ |f[x]*f[g]|/2^24 + 1/2^150 := by
    rcases hc with hc | ⟨rfl, hz⟩
    · obtain ⟨fc, ec, -⟩ := Float.f32_mul hc h.fin fg (sp.trans (by linarith only [ht']))
      exact ⟨fc, ec.trans (max_le_add_of_nonneg (by positivity) (by positivity))⟩
    · refine ⟨h.fin, ?_⟩
      rcases hz with hz | hz
      · rw [hz, show f[0] = 0 from Float.f32_zero, zero_mul, sub_zero, abs_zero]
        positivity
      · rw [hz, show f[one] = 1 from Float.f32_one, mul_one, sub_self, abs_zero]
        positivity
  have ep := scale h ht ht' hT hT' hm' hr sg eg
  have hq : |Q*R| ≤ U*R := by
    rw [abs_mul, abs_of_nonneg hr]
    exact mul_le_mul_of_nonneg_right h.range hr
  have hur := (abs_nonneg _).trans hq
  have hb : |f[x]*f[g]| ≤ 1.03*(U*R) + m/2^13 := by
    linarith only [ep, abs_sub_abs_le_abs_sub (f[x]*f[g]) (Q*R), hq, hur, hm',
      mul_le_mul_of_nonneg_right hT' hur, mul_le_mul_of_nonneg_right ht' hur,
      mul_le_mul_of_nonneg_right (mul_le_mul ht' hT' hT (by norm_num)) hur,
      mul_le_mul_of_nonneg_right ht' hm']
  have he := abs_sub_abs_le_abs_sub f[c] (f[x]*f[g])
  refine ⟨fp.1, ?_, ?_, (abs_sub_le _ (f[x]*f[g]) _).trans ?_⟩
  · linarith only [he, fp.2, sp, ht']
  · linarith only [he, fp.2, hb, hur, hm]
  · linarith only [fp.2, hb, ep, hur, hm]

/-- Rescale the old prefix and append the new sixty-four products. -/
theorem Bound.advance {p a v : Nat → Nat} {Z : Nat → ℝ} (h : Bound t T m Q U S x)
    (ht : 0 ≤ t) (ht' : t ≤ 32) (hT : 0 ≤ T) (hT' : T ≤ 1024)
    (hm : 1/2^100 ≤ m) (hr : 0 ≤ R) (hr' : R ≤ 1)
    (fg : (f32.ex false g).fin = true) (sg : |f[g]| ≤ 1.001)
    (eg : S ≠ 0 → |f[g]-R| ≤ (0.0000001*T + 0.000001)*R + 1/2^145)
    (hc : G .mul [x,g] c ∨ c = x ∧ (x = 0 ∨ g = one))
    (hz : ∀ j < 64, 0 ≤ Z j ∧ Z j ≤ 100)
    (hp : ∀ j < 64, (f32.ex false (p j)).fin = true ∧ |f[p j]| ≤ 100 ∧
      |f[p j]-Z j| ≤ (0.000010*T + 0.0000015)*Z j + 1/2^145)
    (ha : ∀ j < 64, Half (p j) (a j))
    (hv : ∀ j < 64, finiteSmall (v j) ∧ |b[v j]| ≤ m)
    (prod : Chain 4 a v c w) :
    Bound (t+1) T m (Q*R + ∑ j ∈ Finset.range 64, Z j * b[v j])
      (U*R + ∑ j ∈ Finset.range 64, Z j * |b[v j]|) (S*R + ∑ j ∈ Finset.range 64, Z j) w := by
  obtain ⟨fc, sc, sc', ec⟩ := rescale h ht ht' hT hT' hm hr fg sg eg hc
  obtain ⟨fw, sw, hq, hu, hs, ew⟩ := tile hT hT' hm hz hp ha hv
    ⟨fc, sc.trans (by linarith only [ht'])⟩ prod
  have hur := mul_nonneg ((abs_nonneg _).trans h.range) hr
  have hu' := (abs_nonneg _).trans hq
  refine ⟨fw, by linarith only [sw, sc], ?_, ?_, ?_, ?_⟩
  · refine (abs_add_le _ _).trans (add_le_add ?_ hq)
    rw [abs_mul, abs_of_nonneg hr]
    exact mul_le_mul_of_nonneg_right h.range hr
  · linarith only [hu, mul_le_mul_of_nonneg_right h.size hr]
  · linarith only [hs, mul_le_mul h.mass hr' hr (by positivity)]
  · refine (abs_sub_le _ (f[c] + ∑ j ∈ Finset.range 64, Z j * b[v j]) _).trans ?_
    rw [add_sub_add_right_eq_sub]
    linarith only [ec, ew, sc', hur, hu', hm, mul_nonneg hT hur, mul_nonneg ht hu',
      mul_nonneg hT hu', mul_nonneg (mul_nonneg ht hT) hu']

end Lachesis.SparseAttention.Product
