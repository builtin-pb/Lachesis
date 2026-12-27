import Kernels.DeepSeekRouter.Spec
import Kernels.Adam.Output.Round

/-! # A uniform error bound for correction biases

For magnitudes below 16, the BF16 quantization step is at most 1/16.
At 16 the step doubles, but the value is exactly representable. -/

namespace Lachesis.Router.Numeric
open Lachesis.Float

private theorem bias_grid {r : Nat} {x : ℝ} {L : ℤ} (hx : x ≤ 16)
    (lo : -126 < L → (2:ℝ)^L ≤ x) (hr : |(r:ℝ) - x * 2^(7-L)| ≤ 1/2) :
    |(r:ℝ) * 2^(L-7) - x| ≤ 1/32 := by
  by_cases h : L ≤ 3
  · have hu := mul_le_mul_of_nonneg_right hr (by positivity : (0:ℝ) ≤ 2^(L-7))
    rw [← abs_of_pos (by positivity : (0:ℝ) < 2^(L-7)),← abs_mul,sub_mul,mul_assoc,
      ← zpow_add₀ two_ne_zero,sub_add_sub_cancel,sub_self,zpow_zero,mul_one,
      abs_of_pos (by positivity : (0:ℝ) < 2^(L-7))] at hu
    have ht : (2:ℝ)^(L-7) ≤ 2^(-4:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    norm_num at ht
    linarith only [hu,ht]
  have hl := lo (by omega)
  have he : L = 4 := by
    by_contra hne
    have : (2:ℝ)^(5:ℤ) ≤ x := (zpow_le_zpow_right₀ (by norm_num) (by omega)).trans hl
    norm_num at this
    linarith
  subst L
  norm_num at hl
  have : x = 16 := le_antisymm hx hl
  subst x
  norm_num at hr
  obtain ⟨h₁,h₂⟩ := abs_le.mp hr
  have h₃ : 127 < r := by exact_mod_cast (by linarith : (127:ℝ) < r)
  have h₄ : r < 129 := by exact_mod_cast (by linarith : (r:ℝ) < 129)
  norm_num [show r = 128 by omega]

set_option maxRecDepth 4096 in
theorem bias_error {x b : Nat} (hf : (f32.ex false x).fin = true) (hx : |value x| ≤ 16)
    (h : Narrow x b) : |((bf16.ex false b).toRat : ℝ) - value x| ≤ 1/32 := by
  obtain ⟨t,ht⟩ := Fmt.decode_fin hf
  obtain ⟨s,n,q,ex⟩ : ∃ s n q, f32.ex false x = .num s n 1 q := by
    rw [Fmt.ex,ht]
    exact ⟨_,_,_,rfl⟩
  rw [value,ex,num_abs] at hx
  have hb : (n:ℝ)/↑(1:Nat) * 2^q ≤
      (2*2^bf16.fracWidth-1) * 2^((bf16.exponentBias:ℤ)-bf16.fracWidth) :=
    hx.trans (by norm_num [show bf16.fracWidth = 7 from rfl,show bf16.exponentBias = 127 from rfl])
  obtain ⟨L,hl,hi,lo,r,hr,he⟩ := bf16.grid_rn s n (by decide : 0 < (1:Nat)) q
  obtain ⟨hu,hn,hm⟩ := Fmt.rn_fits (.inr (.inl rfl)) hb hl hi lo hr
  obtain ⟨-,hv⟩ := Fmt.ex_place (.inr (.inl rfl)) s hl hu hn hm
  let w := bf16.sign s + ((L+bf16.exponentBias-1)*2^bf16.fracWidth+r).toNat
  have hw : bf16.round .rn false false (f32.ex false x) = some w := by
    rw [ex,Fmt.round,he,ite_eq_left hm]
    simp [show bf16.low = 0 from rfl,w]
  have heq : b = w := by
    simpa [Narrow,AluOp.gives,AluOp.apply,AluOp.unspec,AluOp.lanes,CvtSrc.ex,cvtFtz,hw] using h
  rw [heq,hv,value,ex,num_value,mul_assoc,← mul_sub,abs_mul]
  rw [show |if s then (-1:ℝ) else 1| = 1 by cases s <;> simp,one_mul]
  exact bias_grid hx lo hr

end Lachesis.Router.Numeric
