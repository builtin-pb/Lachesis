import Model.Approx

/-!
# Rounding to nearest into `.f32` is monotone

`RoundMono f32`: rounding to nearest without `.ftz` (`Fmt.round .rn false false`) maps a smaller rational to a value no
larger in `f32`'s order (`Fmt.ord`). The decided programs with approximate `.f32` instructions rest on this one fact.

The proof follows the rounding. Without `.ftz`, `Fmt.mag` in `.rn` is the round-to-nearest-even integer (`rne`) of the
linear interpolation `(L + 126) · 2^23 + x · 2^(23 − L)` at the leading place `L`. The interpolation is monotone in `x`
across places, since a carry lands on the next place's encoding, and `rne` is monotone. `Fmt.round` then takes the
magnitude, capped at infinity's, with the sign of the rational.

This is a tool module: nothing in the model depends on it.
-/

namespace Lachesis.Float

open FloatLib.Floats.Formats.BinaryInterchange

set_option maxHeartbeats 400000

/-- `Fmt.round .rn false false` into `f` is monotone: rounding a `≤`-smaller rational lands at an `≤`-smaller place
(`Fmt.ord`). -/
def RoundMono (f : Fmt) : Prop := ∀ (a b : ℚ) (c c' : Nat), a ≤ b →
    f.round .rn false false (ofRat a) = some c → f.round .rn false false (ofRat b) = some c' → f.ord c ≤ f.ord c'

/-- Round to the nearest integer, ties to even. -/
def rne (u : ℚ) : ℤ := ⌊u⌋ + if 1 / 2 < Int.fract u ∨ (Int.fract u = 1 / 2 ∧ ⌊u⌋ % 2 = 1) then 1 else 0

theorem rne_mono {u w : ℚ} (h : u ≤ w) : rne u ≤ rne w := by
  unfold rne
  have hf : ⌊u⌋ ≤ ⌊w⌋ := Int.floor_mono h
  rcases lt_or_eq_of_le hf with hlt | heq
  · split_ifs <;> omega
  · have hfr : Int.fract u ≤ Int.fract w := by
      unfold Int.fract; rw [heq]; linarith
    rw [heq]
    split_ifs with h1 h2
    · omega
    · exfalso; apply h2
      rcases h1 with h1 | ⟨h1, h1'⟩
      · left; linarith
      · rcases lt_or_eq_of_le (h1 ▸ hfr : (1 / 2 : ℚ) ≤ Int.fract w) with h3 | h3
        · left; exact h3
        · right; exact ⟨h3.symm, heq ▸ h1'⟩
    · omega
    · omega

theorem rne_div (N D : ℕ) (hD : 0 < D) (c : ℤ) (hc : c % 2 = 0) :
    rne ((c : ℚ) + (N : ℚ) / D) =
      c + (N / D : ℕ) + (if D < 2 * (N % D) ∨ (2 * (N % D) = D ∧ N / D % 2 = 1) then 1 else 0) := by
  have hDq : (0 : ℚ) < D := by exact_mod_cast hD
  have ht0 : (0 : ℚ) ≤ ((N % D : ℕ) : ℚ) / D := by positivity
  have ht1 : ((N % D : ℕ) : ℚ) / D < 1 := by
    rw [div_lt_one hDq]; exact_mod_cast Nat.mod_lt N hD
  have hs : (c : ℚ) + (N : ℚ) / D = ((c + (N / D : ℕ) : ℤ) : ℚ) + ((N % D : ℕ) : ℚ) / D := by
    have : (N : ℚ) = D * ((N / D : ℕ) : ℚ) + ((N % D : ℕ) : ℚ) := by
      exact_mod_cast (Nat.div_add_mod N D).symm
    rw [this, Int.cast_add, Int.cast_natCast]; field_simp; ring
  have hfl : ⌊(c : ℚ) + (N : ℚ) / D⌋ = c + (N / D : ℕ) := by
    rw [hs, Int.floor_intCast_add, Int.floor_eq_zero_iff.mpr ⟨ht0, ht1⟩, add_zero]
  have hfr : Int.fract ((c : ℚ) + (N : ℚ) / D) = ((N % D : ℕ) : ℚ) / D := by
    rw [hs, Int.fract_intCast_add, Int.fract_eq_self.mpr ⟨ht0, ht1⟩]
  have e1 : (1 / 2 : ℚ) < ((N % D : ℕ) : ℚ) / D ↔ D < 2 * (N % D) := by
    rw [lt_div_iff₀ hDq]
    constructor
    · intro h; have : (D : ℚ) < 2 * ((N % D : ℕ) : ℚ) := by linarith
      exact_mod_cast this
    · intro h; have : (D : ℚ) < 2 * ((N % D : ℕ) : ℚ) := by exact_mod_cast h
      linarith
  have e2 : ((N % D : ℕ) : ℚ) / D = 1 / 2 ↔ 2 * (N % D) = D := by
    rw [div_eq_iff hDq.ne']
    constructor
    · intro h; have : 2 * ((N % D : ℕ) : ℚ) = D := by linarith
      exact_mod_cast this
    · intro h; have : 2 * ((N % D : ℕ) : ℚ) = D := by exact_mod_cast h
      linarith
  have e3 : (c + (N / D : ℕ)) % 2 = 1 ↔ N / D % 2 = 1 := by
    generalize N / D = r; omega
  unfold rne
  rw [hfl, hfr]
  simp only [e1, e2, e3]

/-- The leading place of `n / d`. -/
theorem bracket (n d a b : ℕ) (e : ℤ) (he0 : (a : ℤ) - b - (if n * 2 ^ b < d * 2 ^ a then 1 else 0) = e)
    (hd : 0 < d) (ha1 : 2 ^ a ≤ n) (ha2 : n < 2 ^ (a + 1)) (hb1 : 2 ^ b ≤ d) (hb2 : d < 2 ^ (b + 1)) :
    (2 : ℚ) ^ e ≤ (n : ℚ) / d ∧ (n : ℚ) / d < 2 ^ (e + 1) := by
  have hdq : (0 : ℚ) < d := by exact_mod_cast hd
  have h2a : (0 : ℚ) < 2 ^ a := by positivity
  have h2b : (0 : ℚ) < 2 ^ b := by positivity
  by_cases hs : n * 2 ^ b < d * 2 ^ a
  · have he : e = (a : ℤ) - b - 1 := by rw [← he0]; simp [hs]
    have hz1 : (2 : ℚ) ^ e = 2 ^ a / (2 ^ b * 2) := by
      rw [he, zpow_sub₀ two_ne_zero, zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast, zpow_one, div_div]
    have hz2 : (2 : ℚ) ^ (e + 1) = 2 ^ a / 2 ^ b := by
      rw [he, sub_add_cancel, zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast]
    rw [hz1, hz2, div_le_div_iff₀ (by positivity) hdq, div_lt_div_iff₀ hdq h2b]
    constructor
    · have : 2 ^ a * d ≤ n * (2 ^ b * 2) := by
        have : d * 2 ^ a < 2 ^ (b + 1) * 2 ^ a := Nat.mul_lt_mul_of_pos_right hb2 (by positivity)
        have h3 : 2 ^ (b + 1) * 2 ^ a ≤ 2 ^ (b + 1) * n := Nat.mul_le_mul_left _ ha1
        rw [pow_succ] at this h3; nlinarith
      exact_mod_cast this
    · have : n * 2 ^ b < 2 ^ a * d := by rw [Nat.mul_comm (2 ^ a)]; exact hs
      exact_mod_cast this
  · have he : e = (a : ℤ) - b := by rw [← he0]; simp [hs]
    have hz1 : (2 : ℚ) ^ e = 2 ^ a / 2 ^ b := by
      rw [he, zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast]
    have hz2 : (2 : ℚ) ^ (e + 1) = 2 ^ a * 2 / 2 ^ b := by
      rw [he, sub_add_eq_add_sub, zpow_sub₀ two_ne_zero, zpow_add₀ two_ne_zero, zpow_natCast, zpow_natCast,
        zpow_one]
    rw [hz1, hz2, div_le_div_iff₀ h2b hdq, div_lt_div_iff₀ hdq h2b]
    constructor
    · have : 2 ^ a * d ≤ n * 2 ^ b := by rw [not_lt] at hs; linarith
      exact_mod_cast this
    · have : n * 2 ^ b < 2 ^ a * 2 * d := by
        have h3 : n * 2 ^ b < 2 ^ (a + 1) * 2 ^ b := Nat.mul_lt_mul_of_pos_right ha2 (by positivity)
        have h4 : 2 ^ (a + 1) * 2 ^ b ≤ 2 ^ (a + 1) * d := Nat.mul_le_mul_left _ hb1
        rw [pow_succ] at h3 h4; omega
      exact_mod_cast this

theorem up_eq (N D : ℕ) (hD : 0 < D) :
    (N % D != 0 && (decide (D < 2 * (N % D)) || (2 * (N % D) == D && N / D % 2 == 1))).toNat =
      if D < 2 * (N % D) ∨ (2 * (N % D) = D ∧ N / D % 2 = 1) then 1 else 0 := by
  by_cases h1 : D < 2 * (N % D) <;> by_cases h2 : 2 * (N % D) = D <;> by_cases h3 : N / D % 2 = 1 <;>
    simp [h1, h2, h3] <;> omega

theorem mag_spec (neg : Bool) (n d : ℕ) (hn : 0 < n) (hd : 0 < d) :
    ∃ L : ℤ, -126 ≤ L ∧ (n : ℚ) / d < 2 ^ (L + 1) ∧ (-126 < L → (2 : ℚ) ^ L ≤ n / d) ∧
      ((f32.mag .rn neg false n d 0 : ℕ) : ℤ) =
        rne ((((L + 126) * 2 ^ 23 : ℤ) : ℚ) + (n : ℚ) / d * 2 ^ (23 - L)) := by
  have hb : f32.exponentBias = 127 := rfl
  have hf : f32.fracWidth = 23 := rfl
  obtain ⟨h1, h2⟩ := bracket n d n.log2 d.log2 _ rfl hd (Nat.log2_self_le hn.ne') Nat.lt_log2_self
    (Nat.log2_self_le hd.ne') Nat.lt_log2_self
  unfold Fmt.mag Mode.rint
  simp only [hb, hf, Bool.false_and, Bool.false_eq_true, ↓reduceIte, add_zero, Nat.cast_ofNat, zero_sub]
  generalize ((n.log2 : ℤ) - d.log2 - if n * 2 ^ d.log2 < d * 2 ^ n.log2 then 1 else 0) = e at h1 h2 ⊢
  generalize hL : max e (1 - 127) = L
  have hL1 : -126 ≤ L := by omega
  refine ⟨L, hL1, h2.trans_le (zpow_le_zpow_right₀ (by norm_num) (by omega)), fun h => ?_, ?_⟩
  · rw [show L = e by omega]; exact h1
  generalize hk : -L + 23 = k
  generalize hN : n * 2 ^ k.toNat = N
  generalize hD : d * 2 ^ (-k).toNat = D
  have hDpos : 0 < D := by rw [← hD]; positivity
  have hND : (n : ℚ) / d * 2 ^ (23 - L) = (N : ℚ) / D := by
    rw [show (23 : ℤ) - L = k by omega, ← hN, ← hD]
    push_cast
    rw [mul_div_mul_comm, ← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ two_ne_zero, Int.toNat_sub_toNat_neg]
  rw [up_eq N D hDpos, hND, rne_div N D hDpos _ (by simp only [show (2 : ℤ) ^ 23 = 8388608 by norm_num]; omega)]
  rw [Int.toNat_of_nonneg (add_nonneg (mul_nonneg (by omega) (by positivity)) (Nat.cast_nonneg _))]
  split_ifs <;> push_cast <;> ring

theorem mag_mono (s t : Bool) (n d n' d' : ℕ) (hn : 0 < n) (hd : 0 < d) (hn' : 0 < n') (hd' : 0 < d')
    (hxy : (n : ℚ) / d ≤ (n' : ℚ) / d') : f32.mag .rn s false n d 0 ≤ f32.mag .rn t false n' d' 0 := by
  obtain ⟨L1, hL1, hx1, hx2, hv1⟩ := mag_spec s n d hn hd
  obtain ⟨L2, hL2, hy1, hy2, hv2⟩ := mag_spec t n' d' hn' hd'
  have : ((f32.mag .rn s false n d 0 : ℕ) : ℤ) ≤ f32.mag .rn t false n' d' 0 := by
    rw [hv1, hv2]; apply rne_mono
    generalize (n : ℚ) / d = x at *
    generalize (n' : ℚ) / d' = y at *
    rcases lt_trichotomy L1 L2 with hlt | heq | hgt
    · have hA : x * 2 ^ (23 - L1) < 2 ^ 24 := by
        calc x * 2 ^ (23 - L1) < 2 ^ (L1 + 1) * 2 ^ (23 - L1) := mul_lt_mul_of_pos_right hx1 (by positivity)
          _ = 2 ^ 24 := by rw [← zpow_add₀ two_ne_zero, show L1 + 1 + (23 - L1) = (24 : ℤ) by ring]; norm_num
      have hB : (2 : ℚ) ^ 23 ≤ y * 2 ^ (23 - L2) := by
        calc (2 : ℚ) ^ 23 = 2 ^ L2 * 2 ^ (23 - L2) := by
              rw [← zpow_add₀ two_ne_zero, show L2 + (23 - L2) = (23 : ℤ) by ring]; norm_num
          _ ≤ y * 2 ^ (23 - L2) := mul_le_mul_of_nonneg_right (hy2 (by omega)) (by positivity)
      have hC : (L1 + 126) * 2 ^ 23 + 2 ^ 24 ≤ (L2 + 126) * 2 ^ 23 + (2 : ℤ) ^ 23 := by
        simp only [show (2 : ℤ) ^ 23 = 8388608 by norm_num, show (2 : ℤ) ^ 24 = 16777216 by norm_num]; omega
      have hC' : (((L1 + 126) * 2 ^ 23 : ℤ) : ℚ) + 2 ^ 24 ≤ (((L2 + 126) * 2 ^ 23 : ℤ) : ℚ) + 2 ^ 23 := by
        exact_mod_cast hC
      linarith
    · subst heq
      have := mul_le_mul_of_nonneg_right hxy (by positivity : (0 : ℚ) ≤ 2 ^ (23 - L1))
      linarith
    · exfalso
      have h3 := hx2 (by omega)
      have h4 : (2 : ℚ) ^ (L2 + 1) ≤ 2 ^ L1 := zpow_le_zpow_right₀ (by norm_num) (by omega)
      linarith
  exact_mod_cast this

theorem natAbs_div_den (q : ℚ) : ((q.num.natAbs : ℕ) : ℚ) / (q.den : ℚ) = |q| := by
  rw [Rat.abs_def, Rat.divInt_eq_div, Int.cast_natCast, Int.cast_natCast]

/-- The magnitude `Fmt.round` takes for `ofRat x`, monotone in `|x|` (the sign argument plays no part in `.rn`). -/
theorem magq_mono (x y : ℚ) (s t : Bool) (hxy : |x| ≤ |y|) :
    (if x.num.natAbs = 0 then 0 else f32.mag .rn s false x.num.natAbs x.den 0) ≤
      (if y.num.natAbs = 0 then 0 else f32.mag .rn t false y.num.natAbs y.den 0) := by
  by_cases hx : x.num.natAbs = 0
  · simp only [hx, ↓reduceIte]; exact Nat.zero_le _
  have hxp : (0 : ℚ) < |x| := by
    rw [← natAbs_div_den]; exact div_pos (by exact_mod_cast Nat.pos_of_ne_zero hx) (by exact_mod_cast x.den_pos)
  have hy : y.num.natAbs ≠ 0 := by
    intro hy; rw [← natAbs_div_den y, hy, Nat.cast_zero, zero_div] at hxy; linarith
  simp only [hx, hy, ↓reduceIte]
  apply mag_mono s t _ _ _ _ (Nat.pos_of_ne_zero hx) x.den_pos (Nat.pos_of_ne_zero hy) y.den_pos
  rw [natAbs_div_den, natAbs_div_den]; exact hxy

/-- The place of the word `.rn` gives for a rational is the magnitude, capped at infinity's, with the rational's sign.
`Fmt.ord` reads the sign from the encoding's sign bit, `r / signMaskNat % 2`, which agrees with the model's `signBit` on
the 32-bit words `Fmt.round` returns. -/
theorem round_ord (a : ℚ) (w : ℕ) (h : f32.round .rn false false (ofRat a) = some w) :
    f32.ord w = if a < 0 then
        -((min (if a.num.natAbs = 0 then 0 else f32.mag .rn true false a.num.natAbs a.den 0) 0x7f800000 : ℕ) : ℤ)
      else ((min (if a.num.natAbs = 0 then 0 else f32.mag .rn false false a.num.natAbs a.den 0) 0x7f800000 : ℕ) : ℤ) := by
  have hmax : f32.maxFin = 0x7f7fffff := rfl
  have hsm : f32.signMaskNat = 2147483648 := rfl
  have hi0 : f32.inf false = some 0x7f800000 := rfl
  have hi1 : f32.inf true = some 0xff800000 := rfl
  have hlow : f32.low = 0 := rfl
  unfold Fmt.round ofRat at h
  by_cases hneg : a < 0
  · simp only [hneg, decide_true, ite_true] at h ⊢
    generalize (if a.num.natAbs = 0 then 0 else f32.mag .rn true false a.num.natAbs a.den 0) = b at h ⊢
    by_cases hb : b ≤ 2139095039
    · have h' : w = 2147483648 + b := by simp [hmax, hb, Fmt.sign, hsm, hlow] at h; omega
      subst h'
      simp only [Fmt.ord, hsm]; omega
    · have h' : w = 4286578688 := by simp [hmax, hb, hi1, hlow] at h; omega
      subst h'
      have hmin : min b 2139095040 = 2139095040 := by omega
      rw [hmin]; decide +kernel
  · simp only [hneg, decide_false, ite_false] at h ⊢
    generalize (if a.num.natAbs = 0 then 0 else f32.mag .rn false false a.num.natAbs a.den 0) = b at h ⊢
    by_cases hb : b ≤ 2139095039
    · have h' : w = b := by simp [hmax, hb, Fmt.sign, hlow] at h; omega
      subst h'
      simp only [Fmt.ord, hsm]; omega
    · have h' : w = 2139095040 := by simp [hmax, hb, hi0, hlow] at h; omega
      subst h'
      simp only [Fmt.ord, hsm]; omega

theorem roundMono_f32 : RoundMono f32 := by
  intro a b c c' hab ha hb
  rw [round_ord a c ha, round_ord b c' hb]
  by_cases ha0 : a < 0 <;> by_cases hb0 : b < 0 <;> simp only [ha0, hb0, ite_true, ite_false]
  · exact neg_le_neg (Nat.cast_le.mpr (min_le_min_right _
      (magq_mono b a true true (by rw [abs_of_neg ha0, abs_of_neg hb0]; linarith))))
  · exact (neg_nonpos.mpr (Nat.cast_nonneg _)).trans (Nat.cast_nonneg _)
  · exact absurd (lt_of_le_of_lt hab hb0) ha0
  · exact Nat.cast_le.mpr (min_le_min_right _ (magq_mono a b false false
      (by rw [abs_of_nonneg (not_lt.mp ha0), abs_of_nonneg (not_lt.mp hb0)]; exact hab)))

#print axioms Lachesis.Float.roundMono_f32

end Lachesis.Float
