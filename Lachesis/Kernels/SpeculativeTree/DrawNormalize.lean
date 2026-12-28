import Kernels.SpeculativeTree.DrawChunk

/-! # Scale a residual estimate by the exact probability of stopping

Work in mass units until the last division by the original row mass S.
Changing T·P to R·P and clipping at one cost at most |T−R| plus
(R−1)₊. A short row has no excess over one and can instead spend δ
to move the half-support cutoff from 1/2 to S/2. -/

namespace Lachesis.SpeculativeTree.Draw

variable {R S T P d δ k : ℝ}

private theorem change_scale (hT : |T-R| ≤ d) (hP : 0 ≤ P) (hu : P ≤ 1) :
    (R-T)*P + (T - min T 1) ≤ d + (R - min R 1) := by
  obtain ⟨hl,hr⟩ := abs_le.mp hT
  have hn := (abs_nonneg (T-R)).trans hT
  rcases le_total T R with h|h
  · have h' := mul_le_of_le_one_right (sub_nonneg.mpr h) hu
    rw [min_def,min_def]
    split_ifs <;> linarith
  · have h' := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hP
    rw [min_def,min_def]
    split_ifs <;> linarith

private theorem half_support (hR : 0 ≤ R) (hrs : R ≤ S) (hS : |S-1| ≤ δ)
    (hδ : δ ≤ 1/2) (hk : 0 ≤ k) (hk' : k ≤ 1/8) :
    k * min R (1/2) + (R - min R 1) ≤ k * min R (S/2) + δ*R := by
  obtain ⟨hl,hr⟩ := abs_le.mp hS
  have hn : 0 ≤ δ := (abs_nonneg _).trans hS
  rcases le_total R 1 with h|h
  · rw [min_eq_left h]
    have hmid : min R (1/2) ≤ min R (S/2) + δ*R := by
      rw [← sub_le_iff_le_add,le_min_iff]
      constructor
      · linarith [min_le_left R (1/2),mul_nonneg hn hR]
      · linarith [mul_le_mul_of_nonneg_left (min_le_left R (1/2)) hn,
          mul_le_mul_of_nonneg_left (min_le_right R (1/2)) (show 0 ≤ 1-δ by linarith)]
    linarith [mul_le_mul_of_nonneg_left hmid hk,
      mul_le_of_le_one_left (mul_nonneg hn hR) (show k ≤ 1 by linarith)]
  · rw [min_eq_right h]
    have hmid : min R (1/2) ≤ min R (S/2) :=
      min_le_min le_rfl (by linarith)
    linarith [mul_le_mul_of_nonneg_left hmid hk,le_mul_of_one_le_right hn h]

private theorem step_bounds (hR : 0 ≤ R) (hrs : R ≤ S) (hS : |S-1| ≤ δ)
    (hδ : δ ≤ 1/2) (hT : |T-R| ≤ d) (hP : 0 ≤ P) (hP' : P ≤ 1)
    (hk : 0 ≤ k) (hk' : k ≤ 1/8) :
    (R-T)*P + k*T ≤ k*R + 1.125*d ∧
    (R-T)*P + k * min (min T 1) (1/2) + (T-min T 1) ≤
      k * min R (S/2) + δ*R + 1.125*d := by
  have h₀ := (abs_nonneg (T-R)).trans hT
  have hd := mul_le_mul_of_nonneg_right hk' h₀
  have he := change_scale hT hP hP'
  have hT' := (abs_le.mp hT).2
  constructor
  · have hv : (R-T)*P ≤ d := by
      rcases le_total T R with h|h
      · linarith [mul_le_of_le_one_right (sub_nonneg.mpr h) hP',(abs_le.mp hT).1]
      · linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hP]
    linarith [mul_le_mul_of_nonneg_left hT' hk]
  · have hv : min (min T 1) (1/2) ≤ min R (1/2) + d := by
      rw [← sub_le_iff_le_add,le_min_iff]
      have h₁ := (min_le_left (min T 1) (1/2)).trans (min_le_left T 1)
      constructor <;> linarith [min_le_right (min T 1) (1/2)]
    linarith [mul_le_mul_of_nonneg_left hv hk,half_support hR hrs hS hδ hk hk']

variable {K v m : Nat}

private theorem fixed_terms (hR : 0 ≤ R) (hm : m ≤ 512)
    (hT : |T-R| ≤ ((m:ℝ)+39)/2^24 * R) :
    shared K / 2^24 * R + ((m:ℝ)+1) * T / 2^24 + 1.125 * (((m:ℝ)+39)/2^24 * R) ≤
    ((min K 4096 + min K 1024 + 3*m + 165:Nat):ℝ)/2^24 * R := by
  have h₁ : (m:ℝ) ≤ 512 := by exact_mod_cast hm
  have h₂ : (min K 4096:Nat) ≤ (4096:ℝ) := by exact_mod_cast min_le_right K 4096
  have h₃ : (min K 1024:Nat) ≤ (1024:ℝ) := by exact_mod_cast min_le_right K 1024
  have h₄ : T ≤ 1.001 * R := by
    linarith [(abs_le.mp hT).2,mul_le_mul_of_nonneg_right h₁ hR]
  have h₅ := mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ (m:ℝ)+1)
  have h₆ : 0 ≤ (m:ℝ)*R := by positivity
  unfold shared
  push_cast at h₂ h₃ ⊢
  linarith only [hR,h₅,h₆,mul_le_mul_of_nonneg_right h₂ hR,mul_le_mul_of_nonneg_right h₃ hR]

theorem normalize {Q : ℝ} (hR : 0 ≤ R) (hrs : R ≤ S) (hS : |S-1| ≤ δ)
    (hδ : δ ≤ 1/2) (hP : 0 ≤ P) (hP' : P ≤ 1)
    (hm : m ≤ 512) (hv : v ≤ 2097152)
    (hT : |T-R| ≤ ((m:ℝ)+39)/2^24 * R)
    (h₁ : T*P ≤ Q + (min K v:Nat) * (T/2^24) + shared K/2^24 * R +
      ((m:ℝ)+1)*T/2^24 + (T-T) + 1/2^150)
    (h₂ : T*P ≤ Q + (min K v:Nat) * (min (min T 1) (1/2)/2^24) + shared K/2^24 * R +
      ((m:ℝ)+1)*T/2^24 + (T-min T 1) + 1/2^150) :
    let ρ := R/S
    let h := ((min K 4096 + min K 1024 + 3*m + 165:Nat):ℝ)/2^24
    ρ * P - Q/S ≤ ρ * (h + (K:ℝ)/2^24) + 1/2^140 ∧
    ρ * P - Q/S ≤ ρ * (h + δ) + min ρ (1/2) * ((K:ℝ)/2^24) + 1/2^140 := by
  have hs : 0 < S := by linarith [(abs_le.mp hS).1]
  have htiny : 1/2^150 ≤ S * (1/2^140) := by linarith [(abs_le.mp hS).1]
  have hkv : ((min K v:Nat):ℝ) ≤ 2097152 := by exact_mod_cast (min_le_right K v).trans hv
  have hk : ((min K v:Nat):ℝ)/2^24 ≤ 1/8 := by linarith
  obtain ⟨hA,hB⟩ := step_bounds hR hrs hS hδ hT hP hP' (by positivity) hk
  have hfix := fixed_terms (K := K) hR hm hT
  have hₖ : ((min K v:Nat):ℝ) ≤ K := by exact_mod_cast min_le_left K v
  have hₖ' := mul_le_mul_of_nonneg_right hₖ hR
  have hₖ'' := mul_le_mul_of_nonneg_right hₖ (show 0 ≤ min R (S/2) by positivity)
  dsimp only
  have he : min (R/S) (1/2) = min R (S/2) / S := by
    rw [← min_div_div_right hs.le]
    congr 1
    field_simp
  rw [he]
  constructor
  · field_simp
    linarith only [h₁,hfix,htiny,hA,hₖ']
  · field_simp
    linarith only [h₂,hfix,htiny,hB,hₖ'']

end Lachesis.SpeculativeTree.Draw
