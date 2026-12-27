import Kernels.SparseAttention.Spec
import Kernels.FA4Causal.CloseKit

/-!
# Unflushed powers of two and division

The kernel uses two-step f32 approximations. Keep the error on either
side of the exact answer. In particular a tiny positive power can round
to zero and then move two representable steps below zero.
-/

namespace Lachesis.SparseAttention
open Lachesis.Float (f32)
local notation "v[" x "]" => value f32 x
set_option maxRecDepth 2048

variable {x w : Nat}

private theorem two_steps {z : ℝ} (h : (Float.Err.mk 2 0 0).Holds f32 z w)
    (hz : 0 ≤ z) (hm : z ≤ 2^40) :
    (f32.ex false w).fin = true ∧ |v[w] - z| ≤ 6/2^24 * z + 1/2^145 := by
  obtain ⟨-, y, c, hy, hc, hd⟩ := h
  have hyz : y = z := sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa using hy))
  subst y
  obtain ⟨hf, he, -⟩ := hc.nearest (by rwa [abs_of_nonneg hz])
  change |v[c] - z| ≤ |z| / 2^24 + 1/2^150 at he
  rw [abs_of_nonneg hz] at he
  have hu : |v[c]| ≤ z + (z/2^24 + 1/2^150) := by
    linarith only [abs_sub_abs_le_abs_sub v[c] z, abs_of_nonneg hz, he]
  obtain ⟨hf', he', -⟩ := Float.f32_step_error (k := 2) (r := w) hf
    (show |v[c]| ≤ 2^41 by linarith only [hu, hm]) (by decide) hd
  refine ⟨hf', (abs_sub_le _ v[c] _).trans ?_⟩
  rw [Nat.cast_ofNat] at he'
  change |v[w] - v[c]| ≤ 2 * (2.01/2^24) * |v[c]| + 1/2^147 at he'
  linarith only [hz, hu, he, he']

/-- The same bound handles both live scores and rescaling factors. -/
theorem ex2_error (h : Float.Holds .ex2 false [x] w)
    (hf : (f32.ex false x).fin = true) (hx : v[x] ≤ 8) :
    (f32.ex false w).fin = true ∧
    |v[w] - (2 : ℝ)^v[x]| ≤ 1/2^21 * (2 : ℝ)^v[x] + 1/2^145 := by
  by_cases hs : Float.Fn.special .ex2 [f32.ex false x] = none
  · simp only [Float.Holds, List.map_cons, List.map_nil, hs] at h
    obtain ⟨-, r, rfl, h⟩ := h
    have hp : (0 : ℝ) ≤ 2^v[x] := by positivity
    have hm : (2 : ℝ)^v[x] ≤ 2^40 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hx).trans (by norm_num)
    obtain ⟨hf', he⟩ := two_steps (w := r) (z := 2^v[x]) (h ⟨2, 0, 0⟩ rfl) hp hm
    exact ⟨hf', he.trans (by linarith only [hp])⟩
  · cases he : f32.ex false x with
    | num s n d q =>
      cases n with
      | zero =>
        have hv : v[x] = 0 := by simp [value, he, Float.Ex.toRat]
        simp only [Float.Holds, List.map_cons, List.map_nil, he] at h
        have hw : w = one := h.2
        rw [hv, hw, show v[one] = 1 from Float.f32_one, Real.rpow_zero]
        exact ⟨rfl, by norm_num⟩
      | succ n => exact absurd (by rw [he]; rfl) hs
    | _ => rw [he] at hf; cases hf

/-- On this interval div.approx has its two-step guarantee, and the
absolute residue is small enough to include in the relative error. -/
theorem div_error (h : Float.Holds (.div false) false [one, x] w)
    (hf : (f32.ex false x).fin = true) (hl : 1/2 ≤ v[x]) (hu : v[x] ≤ 2^20) :
    (f32.ex false w).fin = true ∧ 0 < v[w] ∧
    |v[w] - v[x]⁻¹| ≤ 1/2^21 * v[x]⁻¹ := by
  have hp : 0 < v[x] := by linarith only [hl]
  have hl' : (1 : ℚ)/2 ≤ (f32.ex false x).toRat := by
    apply (Rat.cast_le (K := ℝ)).mp
    rw [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    exact hl
  have hu' : (f32.ex false x).toRat ≤ (2 : ℚ)^20 := by unfold value at hu; exact_mod_cast hu
  have hn : (f32.ex false x).finNZ = true := by
    cases he : f32.ex false x with
    | num s n d q =>
      cases n with
      | zero => rw [he] at hl'; norm_num [Float.Ex.toRat] at hl'
      | succ n => rfl
    | _ => rw [he] at hf; cases hf
  have lower : (2 : ℚ)^(-126 : ℤ) ≤ |(f32.ex false x).toRat| :=
    ((by norm_num : (2 : ℚ)^(-126 : ℤ) ≤ 1/2).trans hl').trans (le_abs_self _)
  have upper : |(f32.ex false x).toRat| ≤ (2 : ℚ)^ (126 : ℤ) := by
    rw [abs_of_pos (by linarith only [hl'])]
    exact hu'.trans (by norm_num)
  have hs : Float.Fn.special (.div false) [f32.ex false one, f32.ex false x] = none := by
    rw [Float.Fn.special, ite_eq_right (fun h => not_lt.mpr upper h.2)]
  have hb : Float.Fn.bound (.div false) [f32.ex false one, f32.ex false x] = some ⟨2, 0, 0⟩ := by
    rw [Float.Fn.bound, ite_eq_left ⟨rfl, hn, .inr lower⟩]
  simp only [Float.Holds, List.map_cons, List.map_nil, hs] at h
  obtain ⟨-, r, rfl, h⟩ := h
  have hd := h _ hb
  change (Float.Err.mk 2 0 0).Holds f32 (v[one] / v[x]) r at hd
  rw [show v[one] = 1 from Float.f32_one, one_div] at hd
  have h₀ := one_div_le_one_div_of_le hp hu
  have h₁ := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1/2) hl
  rw [one_div v[x]] at h₀ h₁
  obtain ⟨hw, he⟩ := two_steps hd (inv_pos.mpr hp).le (by linarith only [h₁])
  change (f32.ex false r).fin = true ∧ 0 < v[r] ∧ |v[r] - v[x]⁻¹| ≤ _
  exact ⟨hw, by linarith only [h₀, (abs_le.mp he).1], he.trans (by linarith only [h₀])⟩

end Lachesis.SparseAttention
