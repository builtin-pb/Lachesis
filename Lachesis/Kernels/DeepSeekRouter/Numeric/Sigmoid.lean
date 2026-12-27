import Kernels.DeepSeekRouter.Numeric.Half

/-! # The tanh implementation of sigmoid

Include all results of the PTX approximation, including rounding a real on
the boundary of the permitted interval. -/

namespace Lachesis.Router.Numeric
open Lachesis.Float Lachesis.Adam

set_option maxRecDepth 4096

private theorem tanh_error {a z : Nat} (hf : (f32.ex false a).fin = true)
    (h : Holds .tanh false [a] z) :
    (f32.ex false z).fin = true ∧ |value z - Real.tanh (value a)| ≤ 1/2048 + 1/2^22 := by
  obtain ⟨t,ht⟩ := Fmt.decode_fin hf
  obtain ⟨s,n,q,he⟩ : ∃ s n q, f32.ex false a = .num s n 1 q := by
    rw [Fmt.ex,ht]
    exact ⟨_,_,_,rfl⟩
  cases n with
  | zero =>
    have hz : z = f32.sign s := by
      simpa [Holds,he,Fn.special,Fmt.round,show f32.low = 0 from rfl] using h.2
    have hs : f32.ex false (f32.sign s) = .num s 0 1 (-149) := by cases s <;> rfl
    rw [hz,hs,value,value,hs,he]
    norm_num [Ex.toRat,Ex.fin]
  | succ n =>
    have hspecial : Fn.special .tanh [f32.ex false a] = none := by simp [Fn.special,he]
    have htp : tp (-11) = 1 / 2048 := by
      unfold tp
      rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
      norm_num
    have hbound : Fn.bound .tanh [f32.ex false a] = some ⟨0,0,1/2048⟩ := by
      simp [Fn.bound,htp]
    simp only [Holds,List.map_cons,List.map_nil,hspecial,Fmt.flush,Bool.false_eq_true,↓reduceIte] at h
    obtain ⟨r,heq,hr⟩ := h.2
    subst z
    obtain ⟨-,y,c,hy,hc,hd⟩ := hr _ hbound
    let v := Real.tanh (value a)
    change |y - v| ≤ 0 + 1/2048 * |v| at hy
    have hv : |v| < 1 := Real.abs_tanh_lt_one _
    have hm : |y| ≤ 2 := by linarith only [hy,hv,abs_sub_abs_le_abs_sub y v]
    obtain ⟨hc',he',-⟩ := hc.nearest (by linarith only [hm])
    change |value c - y| ≤ _ at he'
    obtain ⟨hf',he'',-⟩ := f32_step_error hc'
      (show |value c| ≤ 2^41 by linarith only [he',hm,abs_sub_abs_le_abs_sub (value c) y])
      (k:=0) (by decide) hd
    change |value r - value c| ≤ (0:Nat) * _ * |value c| + _ at he''
    refine ⟨hf',(abs_sub_le _ (value c) _).trans ?_⟩
    norm_num at he''
    linarith only [he'',he',hm,abs_sub_le (value c) y v,hy,hv]

private theorem logistic_half {a x : ℝ} (ha : a = x / 2 ∨ a = 0 ∧ |x| ≤ 1/2^125) :
    |Real.tanh a * (1/2) + 1/2 - 1/(1+Real.exp (-x))| ≤ 1/2^30 := by
  rcases ha with rfl | ⟨rfl,hx⟩
  · rw [Real.tanh_eq,show -x = -(x/2) + -(x/2) by ring,Real.exp_add,Real.exp_neg]
    have hz := Real.exp_pos (x/2)
    have eq : (Real.exp (x/2) - (Real.exp (x/2))⁻¹) /
        (Real.exp (x/2) + (Real.exp (x/2))⁻¹) * (1/2) + 1/2 =
        1/(1+(Real.exp (x/2))⁻¹*(Real.exp (x/2))⁻¹) := by
      field_simp
      ring
    rw [eq,sub_self,abs_zero]
    positivity
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  have hn : 1/(1+Real.exp (-x)) ≤ 1/2 + 1/2^30 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [hu,Real.add_one_le_exp (-x)]
  have hp : 1/2 - 1/2^30 ≤ 1/(1+Real.exp (-x)) := by
    rw [Real.exp_neg,show 1/(1+(Real.exp x)⁻¹) = Real.exp x / (Real.exp x + 1) by
      have h := Real.exp_pos x
      field_simp]
    rw [le_div_iff₀ (by positivity)]
    linarith only [hl,Real.add_one_le_exp x]
  rw [Real.tanh_zero,zero_mul,zero_add]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem sigmoid {x a z v : Nat} (hx : (f32.ex false x).fin = true)
    (ha : Times x 0x3f000000 a) (hz : Holds .tanh false [a] z)
    (hv : (AluOp.flt .fma f32 1 .rn true false).gives [z, 0x3f000000, 0x3f000000] v) :
    (f32.ex false v).fin = true ∧ |value v| ≤ 2 ∧
      |value v - 1 / (1 + Real.exp (-value x))| ≤ 245/1000000 := by
  obtain ⟨haf,hah⟩ := half ha hx
  obtain ⟨hzf,hze⟩ := tanh_error haf hz
  have hf : |ftz32 z - value z| ≤ 1/2^126 := (ftz_input_error hzf).2
  have hhalf : ftz32 0x3f000000 = 1/2 := by
    rw [ftz32,show f32.ex true 0x3f000000 = .num false (2^23) 1 (-24) from rfl,num_value]
    norm_num
  have hm : |ftz32 z * ftz32 0x3f000000 + ftz32 0x3f000000| ≤ 3/2 := by
    rw [hhalf]
    obtain ⟨h₁,h₂⟩ := abs_le.mp hf
    obtain ⟨h₃,h₄⟩ := abs_le.mp hze
    obtain ⟨h₅,h₆⟩ := abs_lt.mp (Real.abs_tanh_lt_one (value a))
    apply abs_le.mpr
    constructor <;> linarith only [h₁,h₂,h₃,h₄,h₅,h₆]
  obtain ⟨hvf,hve⟩ := fma_ftz hv hzf rfl rfl (hm.trans (by norm_num))
  change |value v - _| ≤ _ at hve
  refine ⟨hvf,?_,?_⟩
  · linarith only [hm,(abs_sub_abs_le_abs_sub (value v) _).trans hve]
  rw [hhalf] at hve hm
  obtain ⟨h₁,h₂⟩ := abs_le.mp hf
  obtain ⟨h₃,h₄⟩ := abs_le.mp hze
  obtain ⟨h₅,h₆⟩ := abs_le.mp (logistic_half hah)
  obtain ⟨h₇,h₈⟩ := abs_le.mp hve
  apply abs_le.mpr
  constructor <;> linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,hm]

end Lachesis.Router.Numeric
