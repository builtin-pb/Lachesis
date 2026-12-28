import Kernels.SpeculativeTree.FPUnsigned

/-! # Consecutive positive encodings

Measure the gap on the predecessor's grid. That grid still represents
the upper endpoint when it crosses a power of two, using a significand
of 2²⁴. The half-gaps increase monotonically, including at 0. -/

namespace Lachesis.SpeculativeTree
open Lachesis.Float

set_option maxRecDepth 4096

variable {p q r : Nat}

theorem neighbors (h : p+1 < 0x7f800000) :
    let E : ℤ := (max (p / 2^23) 1 : Nat) - (127:ℤ)
    ∃ k : Nat, -126 ≤ E ∧ k < 2^24 ∧ (-126 < E → 2^23 ≤ k) ∧
      p = ((E+126)*2^23 + k).toNat ∧
      value p = k * (2:ℝ)^(E-23) ∧ value (p+1) = (k+1:Nat) * (2:ℝ)^(E-23) := by
  intro E
  let k := p%2^23 + if p < 2^23 then 0 else 2^23
  have hl : -126 ≤ E := by unfold E; omega
  have hk : k < 2^24 := by unfold k; split <;> omega
  have hn : -126 < E → 2^23 ≤ k := by unfold E k; split <;> omega
  have he : p = ((E+126)*2^23 + k).toNat := by unfold E k; split <;> omega
  have bound (j : Nat) (hj : k ≤ j) (hj' : j ≤ k+1) :
      value (((E+126)*2^23 + j).toNat) = j * (2:ℝ)^(E-23) := by
    have ht : ((E+126)*2^23 + j).toNat ≤ 2139095039 := by omega
    have hz := Fmt.ex_place (f := f32) (.inr (.inr rfl)) false (L := E) (r := j)
      (by change 1-(127:ℤ) ≤ E; omega)
      (by change j ≤ 2*2^23; omega)
      (by change 1-(127:ℤ) < E → 2^23 ≤ j; omega)
      (by change ((E+127-1)*2^23+j).toNat ≤ 2139095039; omega)
    have hr := hz.2
    simp only [show f32.sign false = 0 from rfl,show f32.exponentBias = 127 from rfl,
      show f32.fracWidth = 23 from rfl,Nat.cast_ofNat,zero_add,show E+127-1 = E+126 by ring,
      Bool.false_eq_true,↓reduceIte,one_mul] at hr
    exact hr
  refine ⟨k,hl,hk,hn,he,?_,?_⟩
  · rw [he]
    exact bound k le_rfl (by omega)
  · rw [show p+1 = ((E+126)*2^23+((k+1:Nat):ℤ)).toNat by omega]
    exact bound _ (by omega) le_rfl

noncomputable def halfGap (q : Nat) : ℝ := (value q - value (q-1)) / 2

theorem halfGap_zero : halfGap 0 = 0 := by simp [halfGap]

theorem halfGap_succ (h : p+1 < 0x7f800000) :
    halfGap (p+1) = (2:ℝ)^(((max (p/2^23) 1:Nat):ℤ) - 127 - 23) / 2 := by
  obtain ⟨k,_,_,_,_,hp,hq⟩ := neighbors h
  rw [halfGap,Nat.add_sub_cancel,hq,hp]
  push_cast
  ring

theorem halfGap_bound (hq : q < 0x7f800000) :
    0 ≤ halfGap q ∧ halfGap q ≤ value q / 2^24 + 1 / 2^150 := by
  cases q with
  | zero => rw [halfGap_zero, show value 0 = 0 from f32_zero]; norm_num
  | succ p =>
    obtain ⟨k,hl,_,hn,_,_,hv⟩ := neighbors hq
    rw [halfGap_succ hq,hv]
    refine ⟨by positivity,?_⟩
    rcases hl.eq_or_lt with h|h
    · rw [← h]
      norm_num
      positivity
    · have hk : (2:ℝ)^23 ≤ (k+1:Nat) := by
        exact_mod_cast Nat.le_succ_of_le (hn h)
      have ht := mul_le_mul_of_nonneg_right hk
        (show (0:ℝ) ≤ 2^(((max (p/2^23) 1:Nat):ℤ) - 127 - 23) by positivity)
      linarith

theorem halfGap_mono (hq : q < 0x7f800000) (hr : r < 0x7f800000) (h : value q ≤ value r) :
    halfGap q ≤ halfGap r := by
  have h' := (value_le_iff hq hr).mp h
  cases q with
  | zero => rw [halfGap_zero]; exact (halfGap_bound hr).1
  | succ q =>
    cases r with
    | zero => omega
    | succ r =>
      rw [halfGap_succ hq,halfGap_succ hr]
      exact div_le_div_of_nonneg_right
        (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by norm_num)

end Lachesis.SpeculativeTree
