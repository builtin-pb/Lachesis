import Proofs.Kit.Value.Round.Word
import Mathlib.Algebra.Order.Floor.Semifield

/-! # Decoding the magnitudes in a half-precision dot product

The raw exponent and significand below are the ones `Fmt.decode` returns. Magnitudes use their actual product, so a subnormal has no implicit leading bit.
-/

namespace Lachesis.Float

open FloatLib.Floats.Formats.BinaryInterchange

variable {f : Fmt} {t : Term} {x : Nat}

theorem Fmt.decode_fin (h : (f.ex false x).fin = true) : ∃ t, f.decode x = some t := by
  cases he : f.decode x with
  | none => simp only [Fmt.ex,he] at h; split at h <;> contradiction
  | some t => exact ⟨_,rfl⟩

theorem Fmt.signed_decode (h : f.decode x = some t) :
    ((f.ex false x).toRat : ℝ) = (t.sig : ℝ) * 2 ^ (t.exp - t.frac : ℤ) := by
  simp only [Fmt.ex,h,Bool.false_and,Bool.false_eq_true,↓reduceIte,Ex.toRat]
  have hs : (if (f.model x).signBit then (-1 : ℤ) else 1) * t.sig.natAbs = t.sig := by
    rw [Fmt.decode] at h
    dsimp only at h
    split at h
    · contradiction
    obtain rfl := Option.some.inj h
    dsimp only
    have : (0:ℤ) ≤ 2 ^ f.fracWidth := by positivity
    split_ifs <;> omega
  have he := congrArg (fun n : ℤ => (n : ℝ)) hs
  simp only [Int.cast_mul,Int.cast_natCast] at he
  rw [← he]
  cases (f.model x).signBit <;> simp [Rat.cast_zpow]

theorem Fmt.abs_decode (h : f.decode x = some t) :
    (f.ex false x).fin = true ∧ |((f.ex false x).toRat : ℝ)| =
      (t.sig.natAbs : ℝ) * 2 ^ (t.exp - t.frac : ℤ) := by
  simp only [Fmt.ex,h,Bool.false_and,Bool.false_eq_true,↓reduceIte,Ex.fin,true_and,Ex.toRat]
  cases (f.model x).signBit <;>
    simp [Rat.cast_zpow, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 ^ (t.exp - t.frac : ℤ) by positivity)]

/-- A normal number pays for its raw leading place. At the minimum
exponent a subnormal pays for the same place as the smallest normal. -/
theorem Fmt.decode_place (h : f.decode x = some t) :
    t.frac = f.fracWidth ∧ 1 - (f.exponentBias : ℤ) ≤ t.exp ∧
    (2 : ℝ) ^ t.exp ≤ max |((f.ex false x).toRat : ℝ)| (2 ^ (1 - (f.exponentBias : ℤ))) := by
  rw [(Fmt.abs_decode h).2]
  have h' : t.frac = f.fracWidth ∧ 1 - (f.exponentBias : ℤ) ≤ t.exp ∧
      (1 - (f.exponentBias : ℤ) < t.exp → 2 ^ t.frac ≤ t.sig.natAbs) := by
    rw [Fmt.decode] at h
    dsimp only at h
    split at h
    · contradiction
    obtain rfl := Option.some.inj h
    refine ⟨rfl,by dsimp; omega,?_⟩
    dsimp only
    intro he
    have h₀ : (f.model x).expField ≠ 0 := by omega
    rw [beq_eq_false_iff_ne.mpr h₀]
    simp only [Bool.false_eq_true,↓reduceIte]
    split <;> rw [← Int.ofNat_le] <;> push_cast <;>
      simp only [abs_neg,abs_of_nonneg (by positivity :
      (0:ℤ) ≤ 2 ^ f.fracWidth + ((f.model x).fracField : ℤ))] <;> omega
  refine ⟨h'.1,h'.2.1,?_⟩
  rcases lt_or_eq_of_le h'.2.1 with hl|hl
  · apply le_max_of_le_left
    have hn : (2 : ℝ) ^ t.frac ≤ t.sig.natAbs := by exact_mod_cast h'.2.2 hl
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hn (by positivity))
    rw [← zpow_natCast,← zpow_add₀ two_ne_zero,add_sub_cancel]
  · exact le_max_of_le_right (by rw [hl])

theorem f16_abs (h : f16.decode x = some t) :
    (t.sig.natAbs : ℝ) * 2 ^ (t.exp - t.frac : ℤ) ≤ 2 ^ 16 := by
  let v := f16.model x
  have hf : v.fracField < 2^10 := v.fracField_lt_pow2
  have he : v.expField < 2^5 := v.expField_lt_pow2
  rw [Fmt.decode] at h
  dsimp only at h
  split at h
  · contradiction
  next hv =>
    have hn : v.expField ≠ 31 := by
      change ¬ ((v.expField == 31 && v.fracField != 0) || (v.expField == 31 && v.fracField == 0)) = true at hv
      intro hx
      by_cases hz : v.fracField = 0 <;> simp [hx,hz] at hv
    obtain rfl := Option.some.inj h
    have hsig : ((if v.signBit then -((if v.expField == 0 then 0 else 2^10) + (v.fracField : ℤ))
        else (if v.expField == 0 then 0 else 2^10) + (v.fracField : ℤ)).natAbs : ℝ) ≤ 2^11 := by
      norm_cast; split_ifs <;> omega
    refine (mul_le_mul hsig (show (2 : ℝ) ^ ((max v.expField 1 : Nat) - (15 : ℤ) - 10) ≤
      2 ^ (5 : ℤ) from zpow_le_zpow_right₀ (by norm_num) (by omega)) (by positivity) (by positivity)).trans ?_
    norm_num

/-- A finite single is a 24-bit number of units of a place no lower than the least subnormal's. -/
theorem f32_units (h : f32.decode x = some t) :
    t.sig.natAbs < 2^24 ∧ (-149 : ℤ) ≤ t.exp - t.frac := by
  let v := f32.model x
  have hf : v.fracField < 2^23 := v.fracField_lt_pow2
  rw [Fmt.decode] at h
  dsimp only at h
  split at h
  · contradiction
  obtain rfl := Option.some.inj h
  constructor
  · change (if v.signBit then -((if v.expField == 0 then 0 else 2^23) + (v.fracField : ℤ))
        else (if v.expField == 0 then 0 else 2^23) + (v.fracField : ℤ)).natAbs < 2^24
    split_ifs <;> omega
  · change (-149:ℤ) ≤ (max v.expField 1 : Nat) - (127 : ℤ) - 23
    omega

/-- Place `L` and significand `r`, in units of the place's ulp, decode at their exact magnitude. The bottom place covers both subnormals and the smallest normal binade. -/
theorem f32_abs_place (neg : Bool) {L : ℤ} {r : Nat}
    (hl : -126 ≤ L) (hu : L ≤ 127) (hr : r < 2^24) (hn : -126 < L → 2^23 ≤ r) :
    let b := ((L+126)*2^23 + r).toNat
    let w := f32.sign neg + b
    (f32.ex false w).fin = true ∧ |((f32.ex false w).toRat : ℝ)| = (r : ℝ) * 2 ^ (L - 23) := by
  obtain ⟨hf,hs⟩ := f32_signed_place neg hl hu hr hn
  refine ⟨hf,?_⟩
  rw [hs]
  cases neg <;> simp [abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 ^ (L-23))]

end Lachesis.Float
