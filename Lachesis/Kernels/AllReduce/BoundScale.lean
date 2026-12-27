import Kernels.AllReduce.BoundApprox
import Kernels.AllReduce.BoundFold

/-! # From the sum of squares to the scale applied in each thread -/

namespace Lachesis.AllReduce.Bound
open Lachesis.Float Lachesis.Adam
open Inputs (ε)
set_option maxRecDepth 4096

theorem epsilon_bounds : 0.000000999 ≤ ε ∧ ε ≤ 0.000001001 := by
  unfold Inputs.ε Inputs.value
  rw [show (f32.ex false epsilon).toRat = 8796093/8796093022208 by decide +kernel]
  norm_num

theorem rms_bounds {X : ℝ} (h₀ : 0 ≤ X) (hu : X ≤ 2^115) :
    0.000999 ≤ √(X/7168 + ε) ∧ √(X/7168 + ε) ≤ 2^52 := by
  constructor
  · exact (Real.le_sqrt (by norm_num) (by linarith only [h₀,epsilon_bounds.1])).2
      (by linarith only [h₀,epsilon_bounds.1])
  · exact (Real.sqrt_le_iff).2 ⟨by positivity,by linarith only [hu,epsilon_bounds.2]⟩

private theorem mean {s m e : ℕ} {X : ℝ} (hs : Near 24 (2^20) s X) (hu : X ≤ 2^115)
    (hd : Holds (.div false) true [s,width] m) (hp : Plus m epsilon e) :
    (f32.ex false e).fin = true ∧
    |ftz32 e - (X/7168 + ε)| ≤ 32/2^24 * (X/7168 + ε) := by
  have h₀ := hs.pos
  have h₁ : |ftz32 s / 7168 - X / 7168| ≤ 24/2^24 * (X/7168) + 1/2^110 := by
    rw [← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 7168)]
    linarith only [abs_sub_le (ftz32 s) (real32 s) X,(ftz_input_error hs.fin).2,hs.err]
  have h₂ := abs_sub_abs_le_abs_sub (ftz32 s / 7168) (X / 7168)
  rw [abs_of_nonneg (show 0 ≤ X/7168 by positivity)] at h₂
  obtain ⟨fm,em⟩ := division hd hs.fin (by linarith only [h₁,h₂,hu])
  have h₃ := abs_sub_le (real32 m) (ftz32 s / 7168) (X/7168)
  have h₄ := abs_sub_abs_le_abs_sub (real32 m + ε) (X/7168 + ε)
  rw [add_sub_add_right_eq_sub,abs_of_nonneg (show 0 ≤ X/7168 + ε by linarith only [h₀,epsilon_bounds.1])] at h₄
  have h₅ : |real32 m + ε| ≤ 2^110 := by
    linarith only [h₁,h₂,h₃,h₄,em,hu,epsilon_bounds.2]
  obtain ⟨fe,ee⟩ := add hp fm (by decide +kernel) (h₅.trans (by norm_num))
  have h₆ := abs_sub_le (real32 e) (real32 m + ε) (X/7168 + ε)
  rw [add_sub_add_right_eq_sub] at h₆
  refine ⟨fe,(abs_sub_le _ (real32 e) _).trans ?_⟩
  change |real32 e - (real32 m + ε)| ≤ |real32 m + ε| / _ + _ at ee
  linarith only [h₁,h₂,h₃,h₄,h₆,em,ee,(ftz_input_error fe).2,h₀,epsilon_bounds.1]

private theorem inverse_ratio {x R : ℝ} (hr : 0.000999 ≤ R)
    (h : |x - R^2| ≤ 32/2^24 * R^2) :
    0 < x ∧ (√x)⁻¹ ≤ 2000 ∧ |(√x)⁻¹ * R - 1| ≤ 36/2^24 := by
  obtain ⟨hl,hu⟩ := abs_le.mp h
  have hr₀ : 0 ≤ R := by linarith only [hr]
  have hs : (0.000999:ℝ)^2 ≤ R^2 := by gcongr
  have hx : (0.0005:ℝ)^2 ≤ x := by linarith only [hs,hl]
  have hx' : 0 < x := by linarith only [hx]
  have hm : 0.0005 ≤ √x := (Real.le_sqrt (by norm_num) hx'.le).2 hx
  have hp := Real.sqrt_pos.2 hx'
  have he := Real.sq_sqrt hx'.le
  refine ⟨hx',(inv_le_iff_one_le_mul₀ hp).2 (by linarith only [hm]),?_⟩
  have lo : (1-36/2^24)*√x ≤ R := by
    apply le_of_sq_le_sq _ hr₀
    rw [mul_pow,he]
    linarith only [hu,sq_nonneg R]
  have hi : R ≤ (1+36/2^24)*√x := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,he]
    linarith only [hl,sq_nonneg R]
  rw [inv_mul_eq_div,abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ hp,div_le_iff₀ hp]
  constructor <;> linarith only [lo,hi]

theorem scale {s m e q : ℕ} {X : ℝ} (hs : Near 24 (2^20) s X) (hu : X ≤ 2^115)
    (hd : Holds (.div false) true [s,width] m) (hp : Plus m epsilon e)
    (hi : Holds .rsqrt true [e] q) :
    (f32.ex false q).fin = true ∧ |ftz32 q| ≤ 1003 ∧
    |ftz32 q * √(X/7168 + ε) - 1| ≤ 44/2^24 := by
  let R := √(X/7168 + ε)
  have hr := rms_bounds hs.pos hu
  have hr₀ : 0 ≤ R := Real.sqrt_nonneg _
  have he : R^2 = X/7168 + ε := Real.sq_sqrt (by linarith only [hs.pos,epsilon_bounds.1])
  obtain ⟨fe,ee⟩ := mean hs hu hd hp
  rw [← he] at ee
  obtain ⟨hx,hb,hi'⟩ := inverse_ratio hr.1 ee
  obtain ⟨fq,eq⟩ := inverse_root hi fe hx hb
  have h : |ftz32 q * R - 1| ≤ 44/2^24 := by
    refine (abs_sub_le _ ((√(ftz32 e))⁻¹ * R) _).trans ?_
    rw [← sub_mul,abs_mul,abs_of_nonneg hr₀]
    linarith only [hi', (abs_le.mp hi').2, mul_le_mul_of_nonneg_right eq hr₀,hr.2]
  refine ⟨fq,?_,h⟩
  have hb := abs_sub_abs_le_abs_sub (ftz32 q * R) 1
  rw [abs_mul,abs_of_nonneg hr₀,abs_one] at hb
  linarith only [hb,h,mul_le_mul_of_nonneg_left hr.1 (abs_nonneg (ftz32 q))]

end Lachesis.AllReduce.Bound
