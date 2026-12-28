import Kernels.SpeculativeTree.FPGaps

/-! # Rounding on an open interval between adjacent words

The exponent picked by RN on the open interval is the predecessor's.
On that grid there is only one ambiguity, the exact tie. -/

namespace Lachesis.SpeculativeTree
open Lachesis.Float

set_option maxRecDepth 4096

variable {p : Nat} {x : ℚ}

private theorem same_place {k : Nat} {E L : ℤ}
    (hl : -126 ≤ E) (hk : k < 2^24) (hn : -126 < E → 2^23 ≤ k)
    (hlo : k * (2:ℝ)^(E-23) < x) (hhi : (k+1:Nat) * (2:ℝ)^(E-23) > x)
    (hl' : -126 ≤ L) (hi : (x:ℝ) < 2^(L+1)) (lo : -126 < L → (2:ℝ)^L ≤ x) :
    L = E := by
  rcases lt_trichotomy L E with h|h|h
  · have h' : (2:ℝ)^(23:ℤ) ≤ k := by exact_mod_cast hn (by omega)
    have hb := mul_le_mul_of_nonneg_right h' (by positivity : (0:ℝ) ≤ 2^(E-23))
    rw [← zpow_add₀ two_ne_zero,show 23+(E-23) = E by ring] at hb
    have hh := (hb.trans_lt hlo).trans hi
    exact ((zpow_le_zpow_right₀ (by norm_num) (show L+1 ≤ E by omega)).not_gt hh).elim
  · exact h
  · have h' : ((k+1:Nat):ℝ) ≤ (2:ℝ)^(24:ℤ) := by exact_mod_cast (show k+1 ≤ 2^24 by omega)
    have hb := mul_le_mul_of_nonneg_right h' (by positivity : (0:ℝ) ≤ 2^(E-23))
    rw [← zpow_add₀ two_ne_zero,show 24+(E-23) = E+1 by ring] at hb
    have hh := ((lo (by omega)).trans_lt hhi).trans_le hb
    exact ((zpow_le_zpow_right₀ (by norm_num) (show E+1 ≤ L by omega)).not_gt hh).elim

theorem round_between (hp : p+1 < 0x7f800000)
    (hlo : value p < (x:ℝ)) (hhi : (x:ℝ) < value (p+1)) :
    ((x:ℝ) < value (p+1) - halfGap (p+1) →
      f32.round .rn false false (ofRat x) = some p) ∧
    (value (p+1) - halfGap (p+1) < (x:ℝ) →
      f32.round .rn false false (ofRat x) = some (p+1)) := by
  have hx : 0 ≤ x := Rat.cast_nonneg (K := ℝ) |>.mp
    ((unsigned_fin (a := p) (by omega)).2.trans hlo.le)
  obtain ⟨k,hl,hk,hn,he,hv,hw⟩ := neighbors hp
  rw [hv] at hlo
  rw [hw] at hhi
  obtain ⟨L,hl',hi,lo,r,hr,hm⟩ := f32.grid_rn false x.num.natAbs x.den_pos 0
  rw [mag_rat hx, zpow_zero, mul_one] at hi lo hr
  have eq := same_place hl hk hn hlo hhi hl' hi lo
  subst L
  rw [hw,halfGap_succ hp]
  generalize ((max (p / 2^23) 1 : Nat):ℤ) - 127 = E at *
  have hg : (0:ℝ) < 2^(E-23) := by positivity
  have h := mul_le_mul_of_nonneg_right hr hg.le
  rw [show f32.fracWidth = 23 from rfl,Nat.cast_ofNat,
    ← abs_of_pos hg,← abs_mul,sub_mul,mul_assoc,← zpow_add₀ two_ne_zero,
    sub_add_sub_cancel,sub_self,zpow_zero,mul_one,abs_of_pos hg,abs_le] at h
  have hr₁ : k ≤ r ∧ r ≤ k + 1 := by
    constructor
    · by_contra! h'
      have a : (r:ℝ)+1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt h'
      linarith [mul_le_mul_of_nonneg_right a hg.le]
    · by_contra! h'
      have a : ((k+1:Nat):ℝ) + 1 ≤ r := by exact_mod_cast Nat.succ_le_of_lt h'
      linarith [mul_le_mul_of_nonneg_right a hg.le]
  have hr₂ : ((E+127-1)*2^23 + (r:ℤ)).toNat ≤ 2139095039 := by omega
  have hv' : f32.round .rn false false (ofRat x) =
      some ((E+127-1)*2^23 + (r:ℤ)).toNat := by
    simp only [ofRat,decide_eq_false hx.not_gt,Fmt.round,hm]
    simp only [show f32.maxFin = 2139095039 from rfl,show f32.exponentBias = 127 from rfl,
      show f32.fracWidth = 23 from rfl,Nat.cast_ofNat]
    rw [ite_eq_left hr₂]
    simp [show f32.sign false = 0 from rfl,show f32.low = 0 from rfl]
  rw [hv']
  constructor
  · intro hy
    have heq : r = k := by
      by_contra! h'
      rw [show r = k+1 by omega] at h
      linarith
    congr 1; omega
  · intro hy
    have heq : r = k+1 := by
      by_contra! h'
      rw [show r = k by omega] at h
      push_cast at hy
      linarith
    congr 1; omega

end Lachesis.SpeculativeTree
