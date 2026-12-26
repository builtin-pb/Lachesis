import Kernels.MegaMoeEightGpus.Layer
import Proofs.Kit.Value.Round.Nearest
import Proofs.Kit.Value.Dot.Decode

/-! # The bound: codes, their numbers, and rounding to the nearest

A finite word of a format is a sign and a code, and the code counts the format's magnitudes in order (`mag`). Rounding to the nearest gives a word whose magnitude is near the number's, for the three formats the kernel rounds to: f32, bf16 and FP8 e4m3. -/

namespace Lachesis.MegaMoeEightGpus.Near
open Lachesis.Float FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 4096

/-! ## Codes -/

/-- The significand of code `c`, with `p` bits after the leading one, and the exponent of its last place. -/
def sig (p c : ℕ) : ℕ := (if c / 2 ^ p = 0 then 0 else 2 ^ p) + c % 2 ^ p
def last (b p c : ℕ) : ℤ := (max (c / 2 ^ p) 1 : ℕ) - (b : ℤ) - p
/-- The magnitude that code `c` of format `f` stands for; past the largest finite one, what it would be if the format went on. -/
noncomputable def mag (f : Fmt) (c : ℕ) : ℝ := sig f.fracWidth c * 2 ^ last f.exponentBias f.fracWidth c

/-- The three formats. -/
def Ours (f : Fmt) : Prop := f = f32 ∨ f = bf16 ∨ f = e4m3

theorem mag_nonneg (f : Fmt) (c : ℕ) : 0 ≤ mag f c := by unfold mag; positivity

theorem mag_succ (f : Fmt) (c : ℕ) : mag f (c + 1) = mag f c + 2 ^ last f.exponentBias f.fracWidth c := by
  unfold mag sig last
  generalize f.exponentBias = b
  have pos : 0 < 2 ^ f.fracWidth := Nat.two_pow_pos _
  generalize (f.fracWidth : ℤ) = p
  generalize 2 ^ f.fracWidth = K at pos ⊢
  have h := Nat.div_add_mod c K
  have lt := Nat.mod_lt c pos
  generalize hq : c / K = q at h ⊢
  generalize hr : c % K = r at h lt ⊢
  by_cases hc : r + 1 < K
  · have e1 : (c + 1) / K = q := by rw [← h, Nat.add_assoc, Nat.mul_add_div pos, Nat.div_eq_of_lt hc, Nat.add_zero]
    have e2 : (c + 1) % K = r + 1 := by rw [← h, Nat.add_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
    rw [e1, e2]; push_cast; ring
  · obtain rfl : K = r + 1 := by omega
    have e1 : (c + 1) / (r + 1) = q + 1 := by rw [← h, Nat.add_assoc, ← Nat.mul_succ, Nat.mul_div_cancel_left _ pos]
    have e2 : (c + 1) % (r + 1) = 0 := by rw [← h, Nat.add_assoc, ← Nat.mul_succ, Nat.mul_mod_right]
    rw [e1, e2, ite_eq_right (Nat.succ_ne_zero q)]
    rcases Nat.eq_zero_or_pos q with rfl | h0
    · simp only [ite_true, Nat.zero_add, max_self, show max 0 1 = 1 from rfl]; push_cast; ring
    · rw [ite_eq_right h0.ne', max_eq_left (by omega : 1 ≤ q + 1), max_eq_left h0, show ((q + 1 : ℕ) : ℤ) - b - p = (q - b - p) + 1 by push_cast; ring, zpow_add_one₀ two_ne_zero]
      push_cast; ring

theorem mag_strict (f : Fmt) : StrictMono (mag f) := strictMono_nat_of_lt_succ fun c => by rw [mag_succ]; exact lt_add_of_pos_right _ (by positivity)

theorem last_le (f : Fmt) (c : ℕ) : (2 : ℝ) ^ last f.exponentBias f.fracWidth c ≤ mag f c / 2 ^ f.fracWidth + 2 ^ (1 - (f.exponentBias : ℤ) - f.fracWidth) := by
  unfold mag sig last
  have pos : (0 : ℝ) < 2 ^ f.fracWidth := by positivity
  by_cases h : c / 2 ^ f.fracWidth = 0
  · rw [h]; exact le_add_of_nonneg_left (by positivity)
  · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    rw [ite_eq_right h, le_div_iff₀ pos, mul_comm]
    exact mul_le_mul_of_nonneg_right (by push_cast; exact le_add_of_nonneg_right (by positivity)) (by positivity)

/-- The magnitude at a place `2 ^ L`, `r` in units of the last place kept. -/
theorem mag_place (f : Fmt) {L : ℤ} {r : ℕ} (hl : 1 - (f.exponentBias : ℤ) ≤ L) (hr : r ≤ 2 * 2 ^ f.fracWidth) (hn : 1 - (f.exponentBias : ℤ) < L → 2 ^ f.fracWidth ≤ r) :
    mag f ((L + f.exponentBias - 1) * 2 ^ f.fracWidth + r).toNat = r * 2 ^ (L - f.fracWidth) := by
  unfold mag sig last
  generalize f.exponentBias = b at *
  have pos : 0 < 2 ^ f.fracWidth := Nat.two_pow_pos _
  have cast : ((2 : ℤ) ^ f.fracWidth) = ((2 ^ f.fracWidth : ℕ) : ℤ) := by push_cast; rfl
  rw [cast]
  generalize (f.fracWidth : ℤ) = p
  generalize 2 ^ f.fracWidth = K at *
  obtain ⟨e, he⟩ : ∃ e : ℕ, L + b - 1 = e := ⟨(L + b - 1).toNat, by omega⟩
  rw [he, show ((e : ℤ) * K + r).toNat = K * e + r by rw [show (e : ℤ) * K + r = ((K * e + r : ℕ) : ℤ) by push_cast; ring]; rfl, Nat.mul_add_div pos, Nat.mul_add_mod]
  have eL : L = e + 1 - b := by omega
  by_cases h1 : r < K
  · obtain rfl : e = 0 := by by_contra h0; have := hn (by omega); omega
    rw [Nat.div_eq_of_lt h1, Nat.mod_eq_of_lt h1, eL]; simp
  · by_cases h2 : r = 2 * K
    · subst h2
      rw [Nat.mul_div_cancel _ pos, Nat.mul_mod_left, ite_eq_right (by omega), max_eq_left (by omega), eL, show ((e + 2 : ℕ) : ℤ) - b - p = ((e : ℤ) + 1 - b - p) + 1 by push_cast; ring, zpow_add_one₀ two_ne_zero]
      push_cast; ring
    · obtain ⟨m, rfl⟩ : ∃ m, r = K + m := ⟨r - K, by omega⟩
      have hm : m < K := by omega
      rw [Nat.add_div_left _ pos, Nat.add_mod_left, Nat.div_eq_of_lt hm, Nat.mod_eq_of_lt hm, ite_eq_right (by omega), max_eq_left (by omega), eL]
      push_cast; ring

/-! ## Words -/

private theorem bf_fields {x : ℕ} {s : Bool} {e r : ℕ} (he : e < 256) (hr : r < 128) (hx : x = (if s then 2 ^ 15 else 0) + (e * 2 ^ 7 + r)) :
    (bf16.model x).signBit = s ∧ (bf16.model x).expField = e ∧ (bf16.model x).fracField = r := by
  have hv : (bf16.model x).toNatBits = x := by
    change x / 2 ^ 0 % 2 ^ 16 = _; rw [pow_zero, Nat.div_one, Nat.mod_eq_of_lt]; subst hx; split <;> omega
  rw [Model.expField_eq_internal_apply, Model.fracField_eq_internal_apply, Model.Internal.expField, Model.Internal.fracField, hv, Nat.shiftRight_eq_div_pow, show bf16.expAllOnesNat = 2 ^ 8 - 1 from rfl, show bf16.fracMaskNat = 2 ^ 7 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
  have hs := Model.signBit_eq_true_iff_signMaskNat_le (bf16.model x)
  rw [hv] at hs
  change _ ↔ 2 ^ 15 ≤ x at hs
  change _ ∧ x / 2 ^ 7 % 2 ^ 8 = e ∧ x % 2 ^ 7 = r
  cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] at hx <;> constructor
  · exact Bool.eq_false_iff.mpr (fun ht => by have := hs.mp ht; omega)
  · omega
  · exact hs.mpr (by omega)
  · omega

/-- The number of a sign and a code. -/
def coded (f : Fmt) (s : Bool) (c : ℕ) : Ex := .num s (sig f.fracWidth c) 1 (last f.exponentBias f.fracWidth c)

/-- **A sign and a finite code read as their number.** -/
theorem ex_code {f : Fmt} (hf : Ours f) (s : Bool) {c : ℕ} (hc : c ≤ f.maxFin) : f.ex false (f.sign s + c) = coded f s c := by
  rcases hf with rfl | rfl | rfl
  · change c ≤ 2139095039 at hc
    refine Fmt.ex_fields (f := f32) (.inr (.inr rfl)) (show c / 2 ^ 23 < 255 by omega) (show c % 2 ^ 23 < 2 ^ 23 by omega) ?_
    change ((if s then 2 ^ 31 else 0) + c) % 2 ^ 32 = (if s then 2 ^ 31 else 0) + (c / 2 ^ 23 * 2 ^ 23 + c % 2 ^ 23)
    split <;> omega
  · change c ≤ 32639 at hc
    generalize hx : bf16.sign s + c = x
    obtain ⟨h1, h2, h3⟩ := bf_fields (x := x) (s := s) (e := c / 2 ^ 7) (r := c % 2 ^ 7) (by omega) (by omega) (by rw [Nat.div_add_mod', ← hx]; rfl)
    have nan : (bf16.model x).isNaN = ((bf16.model x).expField == 255 && (bf16.model x).fracField != 0) := rfl
    have inf : (bf16.model x).isInfinite = ((bf16.model x).expField == 255 && (bf16.model x).fracField == 0) := rfl
    rw [h2, h3] at nan inf
    have hfin : ((bf16.model x).isNaN || (bf16.model x).isInfinite) = false := by rw [nan, inf, beq_eq_false_iff_ne.2 (show c / 2 ^ 7 ≠ 255 by omega)]; rfl
    simp only [Fmt.ex, Fmt.decode, hfin, Bool.false_eq_true, ↓reduceIte, h1, h2, h3, Bool.false_and, beq_iff_eq, coded, sig, last, Ex.num.injEq, true_and, show bf16.fracWidth = 7 from rfl, show bf16.exponentBias = 127 from rfl]
    clear nan inf hfin
    generalize c / 2 ^ 7 = e at h2 ⊢
    generalize c % 2 ^ 7 = r at h3 ⊢
    refine ⟨?_, trivial⟩
    split_ifs <;> norm_cast <;> omega
  · have all : ∀ s : Bool, ∀ c < 127, e4m3.ex false (e4m3.sign s + c) = coded e4m3 s c := by decide +kernel
    exact all s c (by change c ≤ 126 at hc; omega)

theorem coded_value (f : Fmt) (s : Bool) (c : ℕ) : ((coded f s c).toRat : ℝ) = (if s then -1 else 1) * mag f c := by
  unfold coded mag; rw [num_value, Nat.cast_one, div_one]
theorem value_code {f : Fmt} (hf : Ours f) (s : Bool) {c : ℕ} (hc : c ≤ f.maxFin) : (f.ex false (f.sign s + c)).fin = true ∧ Work.value f (f.sign s + c) = (if s then -1 else 1) * mag f c := by
  unfold Work.value; rw [ex_code hf s hc]; exact ⟨rfl, coded_value f s c⟩
/-- A finite word's number, as the rounding takes it. -/
theorem numbered {f : Fmt} {x : ℕ} (hx : (f.ex false x).fin = true) : ∃ s n q, f.ex false x = .num s n 1 q := by
  obtain ⟨t, ht⟩ := Fmt.decode_fin hx
  rw [Fmt.ex, ht]; exact ⟨_, _, _, rfl⟩

/-! ## Rounding -/

/-- **To the nearest**: a number that is less than half a step above the largest finite one. The distance is at most half of the last place kept, and at most the number itself. -/
theorem nearest {f : Fmt} (hf : Ours f) (sf s : Bool) {n d : ℕ} {q : ℤ} (hd : 0 < d) (hb : (n : ℝ) / d * 2 ^ q < mag f f.maxFin + 2 ^ last f.exponentBias f.fracWidth f.maxFin / 2) :
    ∃ c ≤ f.maxFin, f.round .rn false sf (.num s n d q) = some (f.sign s + c) ∧ |mag f c - (n : ℝ) / d * 2 ^ q| ≤ max ((n : ℝ) / d * 2 ^ q / 2 ^ (f.fracWidth + 1)) (2 ^ (-(f.exponentBias : ℤ) - f.fracWidth)) ∧ |mag f c - (n : ℝ) / d * 2 ^ q| ≤ (n : ℝ) / d * 2 ^ q ∧ ∀ e, (n : ℝ) / d * 2 ^ q = mag f e → c = e := by
  obtain ⟨L, hl, hi, lo, r, hr, he⟩ := f.grid_rn s n hd q
  have x0 : 0 ≤ (n : ℝ) / d * 2 ^ q := by positivity
  generalize (n : ℝ) / d * 2 ^ q = x at *
  have hs := abs_le.1 hr
  have hu : r ≤ 2 * 2 ^ f.fracWidth := by
    have h := mul_lt_mul_of_pos_right hi (by positivity : (0 : ℝ) < 2 ^ ((f.fracWidth : ℤ) - L))
    rw [← zpow_add₀ two_ne_zero, show L + 1 + ((f.fracWidth : ℤ) - L) = (f.fracWidth : ℤ) + 1 by ring, zpow_add₀ two_ne_zero, zpow_natCast, zpow_one] at h
    by_contra! hh
    have : (2 : ℝ) * 2 ^ f.fracWidth + 1 ≤ r := by exact_mod_cast (Nat.succ_le_of_lt hh)
    linarith
  have hn : 1 - (f.exponentBias : ℤ) < L → 2 ^ f.fracWidth ≤ r := fun h => by
    have ht := mul_le_mul_of_nonneg_right (lo h) (by positivity : (0 : ℝ) ≤ 2 ^ ((f.fracWidth : ℤ) - L))
    rw [← zpow_add₀ two_ne_zero, add_sub_cancel, zpow_natCast] at ht
    by_contra! hh
    have : (r : ℝ) + 1 ≤ 2 ^ f.fracWidth := by exact_mod_cast (Nat.succ_le_of_lt hh)
    linarith
  have hm := mag_place f hl hu hn
  set c := ((L + f.exponentBias - 1) * 2 ^ f.fracWidth + r).toNat with hc
  have half : (1 : ℝ) / 2 * 2 ^ (L - f.fracWidth) = 2 ^ (L - 1 - f.fracWidth) := by
    rw [show L - 1 - (f.fracWidth : ℤ) = L - f.fracWidth - 1 by ring, zpow_sub₀ two_ne_zero (L - f.fracWidth) 1, zpow_one]; ring
  have back : ((r : ℝ) - x * 2 ^ ((f.fracWidth : ℤ) - L)) * 2 ^ (L - f.fracWidth) = mag f c - x := by
    rw [hm, sub_mul, mul_assoc x, ← zpow_add₀ two_ne_zero, sub_add_sub_cancel, sub_self, zpow_zero, mul_one]
  have pow : (0 : ℝ) < 2 ^ (L - f.fracWidth) := by positivity
  have err : |mag f c - x| ≤ 2 ^ (L - 1 - f.fracWidth) := by
    rw [← back, abs_mul, abs_of_pos pow, ← half]; exact mul_le_mul_of_nonneg_right hr pow.le
  have fits : c ≤ f.maxFin := by
    by_contra! h
    have h1 := (mag_strict f).monotone (Nat.succ_le_of_lt h)
    rw [Nat.succ_eq_add_one, mag_succ] at h1
    have h2 : L ≤ last f.exponentBias f.fracWidth f.maxFin + f.fracWidth := by
      rcases hl.eq_or_lt with h0 | h0
      · unfold last; omega
      have h3 := (lo h0).trans_lt hb
      have h4 : mag f f.maxFin + 2 ^ last f.exponentBias f.fracWidth f.maxFin / 2 ≤ 2 ^ (last f.exponentBias f.fracWidth f.maxFin + f.fracWidth + 1) := by
        have h5 : sig f.fracWidth f.maxFin + 1 ≤ 2 ^ f.fracWidth * 2 := by
          unfold sig; have := Nat.mod_lt f.maxFin (Nat.two_pow_pos f.fracWidth); split <;> omega
        have h6 : (sig f.fracWidth f.maxFin : ℝ) + 1 ≤ 2 ^ f.fracWidth * 2 := by exact_mod_cast h5
        rw [zpow_add_one₀ two_ne_zero, zpow_add₀ two_ne_zero, zpow_natCast]
        unfold mag
        have p : (0 : ℝ) < 2 ^ last f.exponentBias f.fracWidth f.maxFin := by positivity
        generalize (2 : ℝ) ^ last f.exponentBias f.fracWidth f.maxFin = u at p ⊢
        nlinarith
      have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (h3.trans_le h4)
      omega
    have h7 : (2 : ℝ) ^ (L - 1 - f.fracWidth) ≤ 2 ^ last f.exponentBias f.fracWidth f.maxFin / 2 := by
      rw [← half]
      have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show L - f.fracWidth ≤ last f.exponentBias f.fracWidth f.maxFin by omega)
      linarith
    have := (abs_le.1 err).2
    linarith
  refine ⟨c, fits, ?_, err.trans ?_, ?_, ?_⟩
  · rw [Fmt.round, he, ite_eq_left fits]
    simp [show f.low = 0 by rcases hf with rfl | rfl | rfl <;> rfl]
  · rcases hl.eq_or_lt with h | h
    · refine le_trans (le_of_eq ?_) (le_max_right _ _); congr 1; omega
    · refine le_trans ?_ (le_max_left _ _)
      rw [show L - 1 - (f.fracWidth : ℤ) = L - ((f.fracWidth + 1 : ℕ) : ℤ) by push_cast; ring, zpow_sub₀ two_ne_zero, zpow_natCast]
      exact div_le_div_of_nonneg_right (lo h) (by positivity)
  · rw [← back, abs_mul, abs_of_pos pow]
    have t : x * 2 ^ ((f.fracWidth : ℤ) - L) * 2 ^ (L - f.fracWidth) = x := by rw [mul_assoc, ← zpow_add₀ two_ne_zero, sub_add_sub_cancel, sub_self, zpow_zero, mul_one]
    refine (mul_le_mul_of_nonneg_right ?_ pow.le).trans_eq t
    have t0 : 0 ≤ x * 2 ^ ((f.fracWidth : ℤ) - L) := by positivity
    rcases Nat.eq_zero_or_pos r with rfl | h0
    · rw [Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg t0]
    · have : (1 : ℝ) ≤ r := by exact_mod_cast h0
      exact hr.trans (by linarith)
  · -- a magnitude of the format lies on the grid already
    intro e he
    have le : L - f.fracWidth ≤ last f.exponentBias f.fracWidth e := by
      rcases hl.eq_or_lt with h0 | h0
      · unfold last; omega
      have h5 : sig f.fracWidth e < 2 ^ f.fracWidth * 2 := by
        unfold sig; have := Nat.mod_lt e (Nat.two_pow_pos f.fracWidth); split <;> omega
      have h6 : mag f e < 2 ^ (last f.exponentBias f.fracWidth e + f.fracWidth + 1) := by
        rw [zpow_add_one₀ two_ne_zero, zpow_add₀ two_ne_zero, zpow_natCast, mul_assoc, mul_comm]
        exact mul_lt_mul_of_pos_right (by exact_mod_cast h5) (by positivity)
      have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 ((lo h0).trans_lt (he ▸ h6))
      omega
    obtain ⟨k, hk⟩ : ∃ k : ℕ, last f.exponentBias f.fracWidth e = L - f.fracWidth + k := ⟨(last f.exponentBias f.fracWidth e - (L - f.fracWidth)).toNat, by omega⟩
    have hx : x = ((sig f.fracWidth e * 2 ^ k : ℕ) : ℝ) * 2 ^ (L - f.fracWidth) := by
      rw [he, mag, hk, zpow_add₀ two_ne_zero, zpow_natCast]; push_cast; ring
    have ht : x * 2 ^ ((f.fracWidth : ℤ) - L) = ((sig f.fracWidth e * 2 ^ k : ℕ) : ℝ) := by
      rw [hx, mul_assoc, ← zpow_add₀ two_ne_zero, sub_add_sub_cancel, sub_self, zpow_zero, mul_one]
    rw [ht] at hr
    have hr : r = sig f.fracWidth e * 2 ^ k := by
      have h1 := abs_le.1 hr
      rcases lt_trichotomy r (sig f.fracWidth e * 2 ^ k) with h | h | h
      · have : (r : ℝ) + 1 ≤ ((sig f.fracWidth e * 2 ^ k : ℕ) : ℝ) := by exact_mod_cast h
        linarith
      · exact h
      · have : ((sig f.fracWidth e * 2 ^ k : ℕ) : ℝ) + 1 ≤ r := by exact_mod_cast h
        linarith
    exact (mag_strict f).injective (by rw [hm, ← he, hx, hr])

theorem max32 : f32.maxFin = 2139095039 ∧ (2 : ℝ) ^ 127 ≤ mag f32 f32.maxFin := by
  refine ⟨rfl, ?_⟩
  have : mag f32 f32.maxFin = (16777215 : ℕ) * 2 ^ (104 : ℤ) := rfl
  rw [this]; norm_num
theorem max16 : bf16.maxFin = 32639 ∧ (2 : ℝ) ^ 127 ≤ mag bf16 bf16.maxFin := by
  refine ⟨rfl, ?_⟩
  have : mag bf16 bf16.maxFin = (255 : ℕ) * 2 ^ (120 : ℤ) := rfl
  rw [this]; norm_num
theorem max8 : e4m3.maxFin = 126 ∧ mag e4m3 e4m3.maxFin + 2 ^ last e4m3.exponentBias e4m3.fracWidth e4m3.maxFin / 2 = 464 := by
  refine ⟨rfl, ?_⟩
  have : mag e4m3 e4m3.maxFin = (14 : ℕ) * 2 ^ (5 : ℤ) := rfl
  rw [this, show last e4m3.exponentBias e4m3.fracWidth e4m3.maxFin = 5 from rfl]; norm_num

/-- **A number of the format is its own rounding.** -/
theorem round_code {f : Fmt} (hf : Ours f) (s : Bool) {c : ℕ} (hc : c ≤ f.maxFin) : f.round .rn false false (coded f s c) = some (f.sign s + c) := by
  have e : ((sig f.fracWidth c : ℕ) : ℝ) / (1 : ℕ) * 2 ^ last f.exponentBias f.fracWidth c = mag f c := by rw [Nat.cast_one, div_one]; rfl
  obtain ⟨c', -, h, -, -, eq⟩ := nearest hf false s (n := sig f.fracWidth c) (d := 1) (q := last f.exponentBias f.fracWidth c) (by decide) (by rw [e]; exact ((mag_strict f).monotone hc).trans_lt (lt_add_of_pos_right _ (by positivity)))
  rw [eq c e] at h; exact h

/-- What a rounding to f32 or bf16 gives, in signed numbers. -/
theorem rounded {f : Fmt} (hf : f = f32 ∨ f = bf16) (s : Bool) {n d : ℕ} {q : ℤ} (hd : 0 < d) (hb : |((Ex.num s n d q).toRat : ℝ)| ≤ 2 ^ 127) :
    ∃ c ≤ f.maxFin, f.round .rn false false (.num s n d q) = some (f.sign s + c) ∧ |Work.value f (f.sign s + c) - ((Ex.num s n d q).toRat : ℝ)| ≤ |((Ex.num s n d q).toRat : ℝ)| / 2 ^ (f.fracWidth + 1) + 2 ^ (-127 - (f.fracWidth : ℤ)) := by
  rw [num_abs] at hb ⊢
  have ho : Ours f := by rcases hf with h | h <;> simp [Ours, h]
  have big : (2 : ℝ) ^ 127 ≤ mag f f.maxFin := by rcases hf with rfl | rfl <;> [exact max32.2; exact max16.2]
  obtain ⟨c, h1, h2, h3, -, -⟩ := nearest ho false s hd ((hb.trans big).trans_lt (lt_add_of_pos_right _ (by positivity)))
  refine ⟨c, h1, h2, ?_⟩
  rw [(value_code ho s h1).2, num_value, ← mul_sub, abs_mul, show |if s then (-1 : ℝ) else 1| = 1 by cases s <;> simp, one_mul]
  refine h3.trans (max_le (le_add_of_nonneg_right (by positivity)) ?_)
  rw [show (-(f.exponentBias : ℤ) - f.fracWidth) = -127 - (f.fracWidth : ℤ) by rcases hf with rfl | rfl <;> rfl]
  exact le_add_of_nonneg_left (by positivity)

/-- A number from `2 ^ 127` on gives a code from `2 ^ 127`'s on, infinity's at most. -/
theorem round_big {n d : ℕ} {q : ℤ} (hd : 0 < d) (hb : (2 : ℝ) ^ 127 ≤ (n : ℝ) / d * 2 ^ q) {y : ℕ} (h : f32.round .rn false false (.num false n d q) = some y) : 254 * 2 ^ 23 ≤ y ∧ y ≤ 255 * 2 ^ 23 := by
  obtain ⟨L, hl, hi, lo, r, hr, he⟩ := f32.grid_rn false n hd q
  have hL : 127 ≤ L := by
    have h1 : (2 : ℝ) ^ (127 : ℤ) < 2 ^ (L + 1) := lt_of_le_of_lt (by exact_mod_cast hb) hi
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h1
    omega
  have hn : 2 ^ 23 ≤ r := by
    have ht := mul_le_mul_of_nonneg_right (lo (by change (1 : ℤ) - 127 < L; omega)) (by positivity : (0 : ℝ) ≤ 2 ^ ((f32.fracWidth : ℤ) - L))
    rw [← zpow_add₀ two_ne_zero, add_sub_cancel, zpow_natCast, show f32.fracWidth = 23 from rfl] at ht
    have hs := (abs_le.1 hr).1
    rw [show f32.fracWidth = 23 from rfl] at hs
    by_contra! hh
    have : (r : ℝ) + 1 ≤ 2 ^ 23 := by exact_mod_cast (Nat.succ_le_of_lt hh)
    linarith
  rw [Fmt.round, he] at h
  simp only [show f32.low = 0 from rfl, pow_zero, Nat.mul_one, Option.map_id', show f32.maxFin = 2139095039 from rfl, show f32.exponentBias = 127 from rfl, show f32.fracWidth = 23 from rfl, show f32.sign false = 0 from rfl, show f32.inf false = some 2139095040 from rfl, Bool.false_eq_true, ite_false, Bool.false_or, Nat.zero_add] at h
  have big : 254 * 2 ^ 23 ≤ ((L + (127 : ℕ) - 1) * 2 ^ 23 + (r : ℤ)).toNat := by omega
  split at h
  · cases h; omega
  · rw [ite_eq_right (by decide)] at h; cases h; decide
end Lachesis.MegaMoeEightGpus.Near
