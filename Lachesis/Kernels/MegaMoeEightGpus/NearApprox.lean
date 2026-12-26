import Kernels.MegaMoeEightGpus.NearStep

/-! # The bound: the approximate power and reciprocal

Both results lie a step or two from the correct rounding. The codes of the positive numbers count them in order, up to infinity's, `top`, whose magnitude we read as `2 ^ 128`: so a step moves a normal number by at most `2 ^ -23` of itself, and an overflow is a large number like others. -/

namespace Lachesis.MegaMoeEightGpus.Near
open Lachesis.Float FloatLib.Floats.Formats.BinaryInterchange
open Lachesis.MegaMoeEightGpus.Work (value)

set_option maxRecDepth 4096

/-- Infinity's code. -/
def top : ℕ := 255 * 2 ^ 23
theorem top_eq : top = f32.maxFin + 1 := by decide

/-! ## Rounding a positive number, and steps -/

theorem round_pos {n d : ℕ} {q : ℤ} (hd : 0 < d) {c : ℕ} (h : f32.round .rn false false (.num false n d q) = some c) :
    c ≤ top ∧ (∀ T : ℝ, T ≤ 2 ^ 127 → T ≤ (n : ℝ) / d * 2 ^ q → T * (1 - 1 / 2 ^ 24) - 1 / 2 ^ 150 ≤ mag f32 c) ∧ ((n : ℝ) / d * 2 ^ q ≤ 2 ^ 127 → mag f32 c ≤ (n : ℝ) / d * 2 ^ q * (1 + 1 / 2 ^ 24) + 1 / 2 ^ 150) := by
  by_cases hb : (n : ℝ) / d * 2 ^ q ≤ 2 ^ 127
  · obtain ⟨c', h1, h2, h3, -⟩ := nearest o32 false false hd ((hb.trans max32.2).trans_lt (lt_add_of_pos_right _ (by positivity)))
    rw [h2] at h
    obtain rfl : c' = c := by have := Option.some.inj h; rw [← this]; exact (Nat.zero_add c').symm
    have x0 : 0 ≤ (n : ℝ) / d * 2 ^ q := by positivity
    generalize (n : ℝ) / d * 2 ^ q = x at *
    have h4 : |mag f32 c' - x| ≤ x / 2 ^ 24 + 1 / 2 ^ 150 := by
      refine h3.trans (max_le (le_add_of_nonneg_right (by positivity)) ?_)
      have := low32
      rw [show (-(f32.exponentBias : ℤ) - (f32.fracWidth : ℤ)) = -127 - (f32.fracWidth : ℤ) from rfl, this]
      exact le_add_of_nonneg_left (by positivity)
    have h5 := abs_le.1 h4
    refine ⟨by rw [top_eq]; omega, fun T _ hT => ?_, fun _ => ?_⟩
    · have := mul_le_mul_of_nonneg_right hT (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2 ^ 24)
      linarith
    · linarith
  · push Not at hb
    obtain ⟨h1, h2⟩ := round_big hd hb.le h
    refine ⟨h2, fun T hT _ => ?_, fun h => absurd h hb.not_ge⟩
    have h3 := (mag_strict f32).monotone h1
    have h4 : mag f32 (254 * 2 ^ 23) = (8388608 : ℕ) * 2 ^ (104 : ℤ) := rfl
    have h5 : (2 : ℝ) ^ 127 ≤ mag f32 (254 * 2 ^ 23) := by rw [h4]; norm_num
    have h6 := mul_le_mul_of_nonneg_right hT (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2 ^ 24)
    have h7 : (0 : ℝ) < 1 / 2 ^ 150 := by positivity
    have h8 : (2 : ℝ) ^ 127 * (1 - 1 / 2 ^ 24) ≤ 2 ^ 127 := by norm_num
    linarith

/-- The same for the correct rounding of a positive real. -/
theorem rounds_pos {y : ℝ} (hy : 0 < y) {c : ℕ} (h : Rounds f32 y c) :
    c ≤ top ∧ (∀ T : ℝ, T ≤ 2 ^ 127 → T ≤ y → T * (1 - 1 / 2 ^ 24) - 1 / 2 ^ 150 ≤ mag f32 c) ∧ (y ≤ 2 ^ 127 → mag f32 c ≤ y * (1 + 1 / 2 ^ 24) + 1 / 2 ^ 150) := by
  obtain ⟨a, b, ha, hb, ra, rb⟩ := h
  have val : ∀ r : ℚ, 0 ≤ r → ofRat r = .num false r.num.natAbs r.den 0 ∧ ((r.num.natAbs : ℕ) : ℝ) / (r.den : ℕ) * 2 ^ (0 : ℤ) = r := fun r hr => by
    refine ⟨by simp [ofRat, hr.not_gt], ?_⟩
    have := natAbs_div_den r
    rw [abs_of_nonneg hr] at this
    rw [zpow_zero, mul_one]
    have := congrArg (Rat.cast (K := ℝ)) this
    simpa only [Rat.cast_div, Rat.cast_natCast] using this
  have b0 : 0 ≤ b := by exact_mod_cast (hy.trans_le hb).le
  obtain ⟨eb, vb⟩ := val b b0
  rw [eb] at rb
  obtain ⟨h1, h2, -⟩ := round_pos b.den_pos rb
  rw [vb] at h2
  refine ⟨h1, fun T h3 h4 => h2 T h3 (h4.trans hb), fun hle => ?_⟩
  by_cases a0 : 0 ≤ a
  · obtain ⟨ea, va⟩ := val a a0
    rw [ea] at ra
    obtain ⟨-, -, h3⟩ := round_pos a.den_pos ra
    rw [va] at h3
    have := h3 (ha.trans hle)
    have := mul_le_mul_of_nonneg_right ha (by norm_num : (0 : ℝ) ≤ 1 + 1 / 2 ^ 24)
    linarith
  · exfalso
    push Not at a0
    have e : ofRat a = .num true a.num.natAbs a.den 0 := by simp [ofRat, a0]
    rw [e] at ra
    -- a negative number's word has the sign's bit
    have : 2 ^ 31 ≤ c := by
      simp only [Fmt.round, show f32.low = 0 from rfl, pow_zero, Nat.mul_one, Option.map_id', show f32.sign true = 2 ^ 31 from rfl, show f32.inf true = some 4286578688 from rfl] at ra
      split at ra
      · cases ra; omega
      · split at ra <;> cases ra <;> omega
    unfold top at h1; omega

/-- A step up from a normal number. -/
theorem step_up (c : ℕ) : mag f32 (c + 1) ≤ mag f32 c * (1 + 1 / 2 ^ 23) + 1 / 2 ^ 149 := by
  rw [mag_succ]
  have := last_le f32 c
  rw [show (2 : ℝ) ^ (1 - (f32.exponentBias : ℤ) - f32.fracWidth) = 1 / 2 ^ 149 by change (2 : ℝ) ^ (-149 : ℤ) = _; norm_num, show f32.fracWidth = 23 from rfl] at this
  rw [show f32.fracWidth = 23 from rfl]
  linarith

theorem steps {c m k : ℕ} (hk : k ≤ 2) (h : m ≤ c + k) : mag f32 m ≤ mag f32 c * (1 + 5 / 2 ^ 24) + 1 / 2 ^ 147 := by
  have h1 := (mag_strict f32).monotone (h.trans (show c + k ≤ c + 1 + 1 by omega))
  have h2 := step_up (c + 1)
  have h3 := step_up c
  have h4 := mul_le_mul_of_nonneg_right h3 (by norm_num : (0 : ℝ) ≤ 1 + 1 / 2 ^ 23)
  have h5 := mag_nonneg f32 c
  have h6 : (mag f32 c * (1 + 1 / 2 ^ 23) + 1 / 2 ^ 149) * (1 + 1 / 2 ^ 23) = mag f32 c * ((1 + 1 / 2 ^ 23) * (1 + 1 / 2 ^ 23)) + 1 / 2 ^ 149 * (1 + 1 / 2 ^ 23) := by ring
  have h7 : mag f32 c * ((1 + 1 / 2 ^ 23) * (1 + 1 / 2 ^ 23)) ≤ mag f32 c * (1 + 5 / 2 ^ 24) := mul_le_mul_of_nonneg_left (by norm_num) h5
  have h8 : (1 : ℝ) / 2 ^ 149 * (1 + 1 / 2 ^ 23) + 1 / 2 ^ 149 ≤ 1 / 2 ^ 147 := by norm_num
  linarith

/-! ## Flushing -/

/-- A subnormal source is read as a zero. -/
theorem ex_flush {x : ℕ} {s : Bool} {c : ℕ} (hx : Word f32 x s c) : f32.ex true x = .num s (if c < 2 ^ 23 then 0 else sig 23 c) 1 (last 127 23 c) := by
  have h := hx.ex o32
  obtain ⟨t, ht⟩ := Fmt.decode_fin (hx.fin o32)
  have hf := (Fmt.decode_place ht).1
  rw [Fmt.ex, ht] at h ⊢
  simp only [Bool.false_and, Bool.false_eq_true, ite_false, coded, Ex.num.injEq, true_and] at h
  obtain ⟨h1, h2, h3⟩ := h
  simp only [Bool.true_and, h1, h2, hf]
  change Ex.num s (if decide (sig 23 c < 2 ^ 23) = true then 0 else sig 23 c) 1 (t.exp - (f32.fracWidth : ℕ)) = _
  rw [← hf, h3]
  have : sig 23 c < 2 ^ 23 ↔ c < 2 ^ 23 := by unfold sig; split <;> omega
  simp only [decide_eq_true_eq, this]; rfl

theorem round_flush (s : Bool) {c : ℕ} (hc : c ≤ f32.maxFin) : f32.round .rn true false (coded f32 s c) = some (f32.sign s + if c < 2 ^ 23 then 0 else c) := by
  change c ≤ 2139095039 at hc
  have key : (if sig 23 c = 0 then 0 else f32.mag .rn s true (sig 23 c) 1 (last 127 23 c)) = if c < 2 ^ 23 then 0 else c := by
    by_cases h0 : sig 23 c = 0
    · rw [ite_eq_left h0]; unfold sig at h0; split at h0 <;> split <;> omega
    rw [ite_eq_right h0]
    have hl := Nat.log2_self_le h0
    have hu : sig 23 c < 2 ^ ((sig 23 c).log2 + 1) := Nat.lt_log2_self
    have lt : sig 23 c < 2 ^ 24 := by unfold sig; split <;> omega
    have l23 : (sig 23 c).log2 ≤ 23 := by
      by_contra! h
      have := (Nat.pow_le_pow_right (by decide : 0 < 2) h).trans hl
      omega
    unfold Fmt.mag Mode.rint
    simp only [show f32.fracWidth = 23 from rfl, show f32.exponentBias = 127 from rfl, show (1 : ℕ).log2 = 0 from rfl, Nat.cast_zero, pow_zero, mul_one, one_mul, hl.not_gt, sub_zero, ite_true, ite_false, Bool.true_and]
    generalize hk : (sig 23 c).log2 = k at *
    obtain ⟨j, hj⟩ : ∃ j, k + j = 23 := ⟨23 - k, by omega⟩
    rw [show last 127 23 c - ((k : ℤ) + last 127 23 c) + (23 : ℕ) = j by push_cast; omega, show (-(j : ℤ)).toNat = 0 by omega, show (j : ℤ).toNat = j by omega]
    simp only [pow_zero, Nat.div_one, Nat.mod_one, bne_self_eq_false, Bool.false_and, Bool.toNat_false, Nat.add_zero]
    by_cases h : c < 2 ^ 23
    · have e1 : sig 23 c = c := by unfold sig; rw [ite_eq_left (by omega)]; omega
      have e2 : last 127 23 c = -149 := by unfold last; rw [show c / 2 ^ 23 = 0 by omega]; rfl
      have hk' : k ≤ 22 := by
        by_contra! h'
        have := (Nat.pow_le_pow_right (by decide : 0 < 2) (show 23 ≤ k by omega)).trans hl
        omega
      have h2 : sig 23 c * 2 ^ j < 2 ^ 24 := by
        have := Nat.mul_lt_mul_of_pos_right hu (Nat.two_pow_pos j)
        rwa [← Nat.pow_add, show k + 1 + j = 24 by omega] at this
      rw [ite_eq_left h, e2]
      generalize sig 23 c * 2 ^ j = Z at h2 ⊢
      rw [ite_eq_left]
      simp only [decide_eq_true_eq]; push_cast; omega
    · obtain rfl : k = 23 := by
        have : 2 ^ 23 ≤ sig 23 c := by unfold sig; split <;> omega
        by_contra! h'
        have := (Nat.pow_le_pow_right (by decide : 0 < 2) (show k + 1 ≤ 23 by omega))
        omega
      obtain rfl : j = 0 := by omega
      have e1 : sig 23 c = 2 ^ 23 + c % 2 ^ 23 := by unfold sig; rw [ite_eq_right (by omega)]
      have e2 : last 127 23 c = (c / 2 ^ 23 : ℕ) - 150 := by unfold last; rw [max_eq_left (by omega)]; push_cast; ring
      rw [ite_eq_right h, e1, e2, ite_eq_right]
      · push_cast; omega
      · simp only [decide_eq_true_eq]; push_cast; omega
  unfold Fmt.round coded
  change Option.map _ (if (if sig 23 c = 0 then 0 else f32.mag .rn s true (sig 23 c) 1 (last 127 23 c)) ≤ f32.maxFin then some (f32.sign s + (if sig 23 c = 0 then 0 else f32.mag .rn s true (sig 23 c) 1 (last 127 23 c))) else _) = _
  rw [key, ite_eq_left (by change _ ≤ 2139095039; split <;> omega)]
  simp [show f32.low = 0 from rfl]

/-- A word above infinity's code is a NaN. -/
theorem is_nan {r m : ℕ} (hr : r % 2 ^ 32 = m) (h1 : top < m) (h2 : m < 2 ^ 31) : (f32.model r).isNaN = true := by
  have hv : (f32.model r).toNatBits = r % 2 ^ 32 := by change r / 2 ^ 0 % 2 ^ 32 = _; rw [pow_zero, Nat.div_one]
  have e : (f32.model r).expField = 255 ∧ (f32.model r).fracField = m % 2 ^ 23 := by
    rw [Model.expField_eq_internal_apply, Model.fracField_eq_internal_apply, Model.Internal.expField, Model.Internal.fracField, hv, hr, Nat.shiftRight_eq_div_pow, show f32.expAllOnesNat = 2 ^ 8 - 1 from rfl, show f32.fracMaskNat = 2 ^ 23 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
    unfold top at h1
    exact ⟨show m / 2 ^ 23 % 2 ^ 8 = 255 by omega, rfl⟩
  change ((f32.model r).expField == 255 && (f32.model r).fracField != 0) = true
  unfold top at h1
  rw [e.1, e.2]; simp; omega

theorem ord_code {c : ℕ} (hc : c ≤ top) : f32.ord c = c := by
  unfold top at hc
  unfold Fmt.ord; rw [show f32.signMaskNat = 2 ^ 31 from rfl, ite_eq_right (by omega), Nat.mod_eq_of_lt (by omega)]

theorem ord_steps {r c k : ℕ} (h : |f32.ord r - c| ≤ (k : ℤ)) (hk : k < c) : r / 2 ^ 31 % 2 = 0 ∧ r % 2 ^ 31 ≤ c + k ∧ c ≤ r % 2 ^ 31 + k := by
  unfold Fmt.ord at h
  rw [show f32.signMaskNat = 2 ^ 31 from rfl] at h
  have h := abs_le.1 h
  split at h <;> omega

theorem flush_code {r m : ℕ} (hr : r % 2 ^ 32 = m) (hm : m ≤ top) : f32.flush true r = if m < 2 ^ 23 then 0 else m := by
  rw [Fmt.flush, ite_eq_left rfl]
  rcases Nat.lt_or_eq_of_le hm with h8 | h8
  · have h9 : m ≤ f32.maxFin := by rw [top_eq] at h8; omega
    have e : f32.ex false r = coded f32 false m := by
      have h9' : m ≤ 2139095039 := h9
      refine Fmt.ex_fields (f := f32) (.inr (.inr rfl)) (show m / 2 ^ 23 < 255 by omega) (show m % 2 ^ 23 < 2 ^ 23 by omega) ?_
      rw [show f32.sign false = 0 from rfl, show f32.bits = 32 from rfl, show f32.fracWidth = 23 from rfl, hr, Nat.div_add_mod', Nat.zero_add]
    rw [e, round_flush false h9, Option.getD_some]; exact Nat.zero_add _
  · have inf : f32.ex false r = .inf false := by
      have a1 : f32.model (r % 2 ^ 32) = f32.model r := by
        simp only [Fmt.model, show f32.low = 0 from rfl, pow_zero, Nat.div_one]
        exact Model.ofNatBits_toNatBits (Model.ofNatBits (fmt := f32.toFloatFormat) r)
      have a2 : f32.ex false top = .inf false := by decide +kernel
      rw [← a2, ← h8, ← hr]; simp only [Fmt.ex, Fmt.decode, a1]
    have a3 : f32.round .rn true false (.inf false) = some top := by decide +kernel
    rw [inf, a3, h8, Option.getD_some, ite_eq_right (by decide)]

/-- **A result some steps from a positive rounding**, flushed: its code is as many steps from the rounding's, or it is zero, where that code is below the normal numbers'. -/
theorem stepped {k : ℕ} {y : ℝ} {r' r : ℕ} (hf : f32.flush true r' = r) (h : (⟨k, 0, 0⟩ : Err).Holds f32 y r') : ∃ c, Rounds f32 y c ∧ (k < c → c ≤ top → ∃ m ≤ top, m ≤ c + k ∧ c ≤ m + k ∧ r = if m < 2 ^ 23 then 0 else m) := by
  obtain ⟨hn, z, c, hz, hc, hs⟩ := h
  obtain rfl : z = y := by simpa [sub_eq_zero] using hz
  refine ⟨c, hc, fun h1 h2 => ?_⟩
  rw [ord_code h2] at hs
  obtain ⟨h3, h4, h5⟩ := ord_steps hs h1
  have h6 : r' % 2 ^ 32 = r' % 2 ^ 31 := by omega
  have h7 : r' % 2 ^ 31 ≤ top := by
    by_contra! h; rw [is_nan h6 h (Nat.mod_lt _ (Nat.two_pow_pos _))] at hn; cases hn
  exact ⟨_, h7, h4, h5, by rw [← hf]; exact flush_code h6 h7⟩
end Lachesis.MegaMoeEightGpus.Near
