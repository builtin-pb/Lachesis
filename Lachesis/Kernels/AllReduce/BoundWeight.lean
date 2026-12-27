import Kernels.AllReduce.BoundProduct
import Kernels.AllReduce.BoundScale

/-! # Weighting and final rounding, at a fixed row of FTZ operands -/

namespace Lachesis.AllReduce.Bound
open Lachesis.Float Lachesis.Adam
open Inputs (value ε)
set_option maxRecDepth 4096

private theorem numerator {a g b c : ℕ} {γ z : ℝ}
    (ha : (f32.ex false a).fin = true) (ea : real32 a = γ)
    (hb : (f32.ex false b).fin = true) (eb : ftz32 b = z)
    (hp : Plus 0 a g) (ht : Times g b c) (hγ : |γ| ≤ 2^50) (hz : |z| ≤ 2^51) :
    (f32.ex false c).fin = true ∧ |ftz32 c| ≤ 2^104 ∧
      |ftz32 c - γ * z| ≤ 2.1/2^24 * |γ * z| + (7.1 * |z| + 3)/2^126 := by
  obtain ⟨fg,eg⟩ := add hp zero.1 ha (by rw [zero.2,zero_add,ea]; linarith only [hγ])
  rw [zero.2,zero_add,ea] at eg
  have h₁ : |ftz32 g - γ| ≤ |γ| / 2^24 + 7.01/2^126 := by
    exact (abs_sub_le _ (real32 g) _).trans (by linarith only [eg,(ftz_input_error fg).2])
  have h₂ : |ftz32 g| ≤ 2^51 := by
    linarith only [abs_sub_abs_le_abs_sub (ftz32 g) γ,h₁,hγ]
  have h₃ : |ftz32 g * ftz32 b| ≤ 2^102 := by
    rw [eb,abs_mul]
    exact (mul_le_mul h₂ hz (abs_nonneg _) (by positivity)).trans (by norm_num)
  obtain ⟨fc,ec⟩ := product ht fg hb (h₃.trans (by norm_num))
  rw [eb] at h₃ ec
  refine ⟨fc,?_,(abs_sub_le _ (ftz32 g * z) _).trans ?_⟩
  · linarith only [ec,h₃,abs_sub_abs_le_abs_sub (ftz32 c) (ftz32 g * z)]
  · have h := abs_sub_abs_le_abs_sub (ftz32 g * z) (γ * z)
    rw [← sub_mul,abs_mul (ftz32 g - γ),abs_mul γ] at h ⊢
    linarith only [ec,h,mul_le_mul_of_nonneg_right h₁ (abs_nonneg z),
      mul_nonneg (abs_nonneg γ) (abs_nonneg z),abs_nonneg z]

private theorem scaled {c γ z q R : ℝ}
    (ec : |c - γ * z| ≤ 2.1/2^24 * |γ * z| + (7.1 * |z| + 3)/2^126)
    (hq : |q| ≤ 1003) (eq : |q * R - 1| ≤ 44/2^24)
    (hr : 0 < R) (hz : |z| ≤ 85*R) :
    |q * c - γ*z/R| ≤ 47/2^24 * |γ*z/R| + 3700/2^126 := by
  let u := γ*z/R
  have hu : R * u = γ*z := by unfold u; field_simp
  have hu₀ := abs_nonneg u
  have h₁ : |q| * R ≤ 1 + 44/2^24 := by
    have h := abs_sub_abs_le_abs_sub (q*R) 1
    rw [abs_mul,abs_of_pos hr,abs_one] at h
    linarith only [eq,h]
  have h₂ : |q| * |z| ≤ 86 := by
    linarith only [h₁,mul_le_mul_of_nonneg_left hz (abs_nonneg q)]
  have h₃ : |q| * |γ*z| ≤ (1 + 44/2^24) * |u| := by
    rw [← hu,abs_mul,abs_of_pos hr,← mul_assoc]
    exact mul_le_mul_of_nonneg_right h₁ hu₀
  have h₄ : |q * (γ*z) - u| ≤ 44/2^24 * |u| := by
    rw [← hu,← mul_assoc,← sub_one_mul,abs_mul]
    exact mul_le_mul_of_nonneg_right eq hu₀
  refine (abs_sub_le _ (q * (γ*z)) _).trans ?_
  rw [← mul_sub,abs_mul]
  linarith only [h₂,h₃,h₄,hq,mul_le_mul_of_nonneg_left ec (abs_nonneg q),hu₀]

private theorem final_round {q c d w : ℕ} {u : ℝ}
    (ht : Times q c d) (hn : Narrow d w)
    (fq : (f32.ex false q).fin = true) (fc : (f32.ex false c).fin = true)
    (hq : |ftz32 q| ≤ 1003) (hc : |ftz32 c| ≤ 2^104)
    (he : |ftz32 q * ftz32 c - u| ≤ 47/2^24 * |u| + 3700/2^126) :
    (bf16.ex false w).fin = true ∧
    |value bf16 w - u| ≤ |u| * (1/2^8 + 1/2^18) + 1/2^114 := by
  have hm : |ftz32 q * ftz32 c| ≤ 2^120 := by
    rw [abs_mul]
    exact (mul_le_mul hq hc (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨fd,ed⟩ := mul_ftz ht fq fc hm
  have h₁ := abs_sub_abs_le_abs_sub (real32 d) (ftz32 q * ftz32 c)
  have h₂ := abs_sub_abs_le_abs_sub (ftz32 q * ftz32 c) u
  obtain ⟨fw,ew⟩ := narrow hn fd (by linarith only [ed,hm,h₁])
  refine ⟨fw,(abs_sub_le _ (real32 d) _).trans ?_⟩
  linarith only [ew,h₁,h₂,he,ed,abs_nonneg u,abs_sub_le (real32 d) (ftz32 q * ftz32 c) u]

theorem weighted {s y γ w : ℕ} {X : ℝ}
    (hs : Near 24 (2^20) s X) (hu : X ≤ 2^115)
    (hy : (bf16.ex false y).fin = true) (my : |value bf16 y| ≤ 2^51)
    (hg : (bf16.ex false γ).fin = true) (mg : |value bf16 γ| ≤ 2^50)
    (hz : |operand y| ≤ 2^51) (hz' : operand y ^ 2 ≤ X) (hn : Normed s y γ w) :
    let u := value bf16 γ * operand y / √(X/7168 + ε)
    (bf16.ex false w).fin = true ∧
    |value bf16 w - u| ≤ |u| * (1/2^8 + 1/2^18) + 1/2^114 := by
  obtain ⟨m,e,q,a,g,b,c,d,hd,hp,hi,wa,pg,wb,tc,td,nd⟩ := hn
  obtain ⟨fq,hq,eq⟩ := scale hs hu hd hp hi
  obtain ⟨fa,ea,-⟩ := wide wa hg (mg.trans (by norm_num))
  obtain ⟨fb,-,eb⟩ := wide wb hy (my.trans (by norm_num))
  obtain ⟨fc,hc,ec⟩ := numerator fa ea fb eb pg tc mg hz
  have hr : 0 < X/7168 + ε := by linarith only [hs.pos,epsilon_bounds.1]
  apply final_round td nd fq fc hq hc
  apply scaled ec hq eq (Real.sqrt_pos.2 hr)
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,Real.sq_sqrt hr.le]
  linarith only [hz',hs.pos,epsilon_bounds.1]

end Lachesis.AllReduce.Bound
