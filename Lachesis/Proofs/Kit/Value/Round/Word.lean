import Model.Approx
import FloatLib.Floats.Formats.BinaryInterchange.Model.Fields.Optimized
import FloatLib.Floats.Formats.BinaryInterchange.Model.Lean
import FloatLib.Numerics.Bitwise

/-!
# Decoding a rounded significand

A magnitude is affine in the significand within a binade. At the
least normal exponent the same affine map covers subnormals and zero.
A carry gives the first point of the next binade. The model supplies
the fields and the sign, including for the two encodings of zero.
-/

namespace Lachesis.Float

open FloatLib.Floats.Formats.BinaryInterchange

/-- FloatLib's `Model.signBit_eq_true_iff_signMaskNat_le`; the module that has it there imports all of Lean. -/
theorem signBit_iff {f : FloatFormat} (x : Model f) : x.signBit = true ↔ f.signMaskNat ≤ x.toNatBits := by
  have h := x.toNatBits_lt_two_pow
  rw [show f.bitWidth = f.expWidth + f.fracWidth + 1 by unfold FloatFormat.bitWidth; omega] at h
  rw [Model.signBit_eq_internal_apply, Model.Internal.signBit, FloatFormat.signMaskNat_eq_two_pow,
    Nat.testBit_eq_true_iff_two_pow_le_of_lt h]

variable {f : Fmt}

private theorem fields {x : Nat} {s : Bool} {e r : Nat}
    (hf : f = f16 ∨ f = bf16 ∨ f = f32) (he : e < 2^f.expWidth) (hr : r < 2^f.fracWidth)
    (hx : x % 2^f.bits = f.sign s + (e*2^f.fracWidth + r)) :
    (f.model x).signBit = s ∧ (f.model x).expField = e ∧ (f.model x).fracField = r := by
  have hv : (f.model x).toNatBits = x % 2^f.bits := by
    change x / 2^f.low % 2^f.bitWidth = x % 2^f.bits
    rw [Fmt.bits,show f.low = 0 by rcases hf with rfl | rfl | rfl <;> rfl,show f.high = 0 by rcases hf with rfl | rfl | rfl <;> rfl,
      pow_zero,Nat.div_one,add_zero,add_zero]
  rw [Model.expField_eq_internal_apply,Model.fracField_eq_internal_apply,
    Model.Internal.expField,Model.Internal.fracField,hv,
    Nat.shiftRight_eq_div_pow,show f.expAllOnesNat = 2^f.expWidth-1 from rfl,
    show f.fracMaskNat = 2^f.fracWidth-1 from rfl,Nat.and_two_pow_sub_one_eq_mod,Nat.and_two_pow_sub_one_eq_mod]
  have hs := signBit_iff (f.model x)
  rw [hv] at hs
  rcases hf with rfl | rfl | rfl
  · change e < 2^5 at he
    change r < 2^10 at hr
    change x % 2^16 = (if s then 2^15 else 0) + (e*2^10+r) at hx
    change _ ↔ 2^15 ≤ x % 2^16 at hs
    change _ ∧ x % 2^16 / 2^10 % 2^5 = e ∧ x % 2^16 % 2^10 = r
    cases s <;> simp only [Bool.false_eq_true,↓reduceIte] at hx <;> constructor
    · exact Bool.eq_false_iff.mpr (fun ht => by have := hs.mp ht; omega)
    · omega
    · exact hs.mpr (by omega)
    · omega
  · change e < 2^8 at he
    change r < 2^7 at hr
    change x % 2^16 = (if s then 2^15 else 0) + (e*2^7+r) at hx
    change _ ↔ 2^15 ≤ x % 2^16 at hs
    change _ ∧ x % 2^16 / 2^7 % 2^8 = e ∧ x % 2^16 % 2^7 = r
    cases s <;> simp only [Bool.false_eq_true,↓reduceIte] at hx <;> constructor
    · exact Bool.eq_false_iff.mpr (fun ht => by have := hs.mp ht; omega)
    · omega
    · exact hs.mpr (by omega)
    · omega
  · change e < 2^8 at he
    change r < 2^23 at hr
    change x % 2^32 = (if s then 2^31 else 0) + (e*2^23+r) at hx
    change _ ↔ 2^31 ≤ x % 2^32 at hs
    change _ ∧ x % 2^32 / 2^23 % 2^8 = e ∧ x % 2^32 % 2^23 = r
    cases s <;> simp only [Bool.false_eq_true,↓reduceIte] at hx <;> constructor
    · exact Bool.eq_false_iff.mpr (fun ht => by have := hs.mp ht; omega)
    · omega
    · exact hs.mpr (by omega)
    · omega

/-- Interpret a finite IEEE word. The exponent argument is the unsigned field. -/
theorem Fmt.ex_fields {x : Nat} {s : Bool} {e r : Nat} (hf : f = f16 ∨ f = bf16 ∨ f = f32)
    (he : e < 2^f.expWidth-1) (hr : r < 2^f.fracWidth)
    (hx : x % 2^f.bits = f.sign s + (e*2^f.fracWidth + r)) :
    f.ex false x = .num s ((if e = 0 then 0 else 2^f.fracWidth) + r) 1
      ((max e 1 : Nat) - (f.exponentBias : ℤ) - f.fracWidth) := by
  obtain ⟨hs,he',hr'⟩ := fields hf (by omega : e < 2^f.expWidth) hr hx
  have hfinite : ((f.model x).isNaN || (f.model x).isInfinite) = false := by
    let v := f.model x
    rcases hf with rfl|rfl|rfl <;>
      change ((v.expField == 2^_ - 1 && v.fracField != 0) ||
        (v.expField == 2^_ - 1 && v.fracField == 0)) = false <;>
      simp [v,he',he.ne]
  simp only [Fmt.ex,Fmt.decode,hfinite,Bool.false_eq_true,↓reduceIte,hs,he',hr',Bool.false_and,
    beq_iff_eq,Ex.num.injEq,true_and,and_true]
  split_ifs <;> norm_cast <;> omega

/-- The affine expression also covers the carry into the next binade.
The upper bound is precisely the end of the finite encoding. -/
theorem Fmt.ex_place (hf : f = f16 ∨ f = bf16 ∨ f = f32) (s : Bool) {L : ℤ} {r : Nat}
    (hl : 1-(f.exponentBias : ℤ) ≤ L) (hr : r ≤ 2*2^f.fracWidth)
    (hn : 1-(f.exponentBias : ℤ) < L → 2^f.fracWidth ≤ r)
    (hb : ((L+f.exponentBias-1)*2^f.fracWidth+r).toNat ≤ f.maxFin) :
    let w := f.sign s + ((L+f.exponentBias-1)*2^f.fracWidth+r).toNat
    (f.ex false w).fin = true ∧ ((f.ex false w).toRat : ℝ) =
      (if s then -1 else 1) * (r : ℝ) * 2 ^ (L - f.fracWidth) := by
  let b := ((L+f.exponentBias-1)*2^f.fracWidth+r).toNat
  let e := b / 2^f.fracWidth
  let a := b % 2^f.fracWidth
  have ha : a < 2^f.fracWidth := Nat.mod_lt _ (by positivity)
  have hw : f.sign s + b < 2^f.bits ∧ e < 2^f.expWidth-1 := by
    change b ≤ f.maxFin at hb
    dsimp only [e]
    rcases hf with rfl | rfl | rfl
    · change b ≤ 31743 at hb
      change (if s then 2^15 else 0) + b < 2^16 ∧ b / 2^10 < 31
      split <;> omega
    · change b ≤ 32639 at hb
      change (if s then 2^15 else 0) + b < 2^16 ∧ b / 2^7 < 255
      split <;> omega
    · change b ≤ 2139095039 at hb
      change (if s then 2^31 else 0) + b < 2^32 ∧ b / 2^23 < 255
      split <;> omega
  have hx := Fmt.ex_fields (x := f.sign s + b) (s := s) hf hw.2 ha
    (by rw [Nat.mod_eq_of_lt hw.1,show e*2^f.fracWidth+a = b from Nat.div_add_mod' ..])
  let d : ℤ := if r = 2*2^f.fracWidth then 1 else 0
  have hh : ((if e = 0 then 0 else 2^f.fracWidth) + a : Nat) * 2^d.toNat = r ∧
      ((max e 1 : Nat) - (f.exponentBias : ℤ)) = L + d := by
    dsimp only [e,a,b,d]
    clear hx ha hw hb
    rcases hf with rfl|rfl|rfl <;>
      simp only [show f16.fracWidth = 10 from rfl,show f16.exponentBias = 15 from rfl,
        show bf16.fracWidth = 7 from rfl,show bf16.exponentBias = 127 from rfl,
        show f32.fracWidth = 23 from rfl,show f32.exponentBias = 127 from rfl] at * <;>
      split_ifs <;> norm_num <;> omega
  change (f.ex false (f.sign s + b)).fin = true ∧ ((f.ex false (f.sign s + b)).toRat : ℝ) = _
  rw [hx]
  refine ⟨rfl,?_⟩
  rw [Ex.toRat,hh.2,show L+d-f.fracWidth = d+(L-f.fracWidth) by ring, zpow_add₀ two_ne_zero]
  have hd : (d.toNat : ℤ) = d := Int.toNat_of_nonneg (by unfold d; split <;> decide)
  rw [← hd,zpow_natCast,← hh.1]
  cases s <;> simp only [Rat.cast_mul, Rat.cast_pow,Rat.cast_zpow,Rat.cast_div,Rat.cast_natCast,
    Rat.cast_ofNat,Rat.cast_one,Rat.cast_neg,Nat.cast_one,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    Bool.false_eq_true,↓reduceIte] <;> ring

theorem f32_signed_place (neg : Bool) {L : ℤ} {r : Nat}
    (hl : -126 ≤ L) (hu : L ≤ 127) (hr : r < 2^24) (hn : -126 < L → 2^23 ≤ r) :
    let b := ((L+126)*2^23 + r).toNat
    let w := f32.sign neg + b
    (f32.ex false w).fin = true ∧ ((f32.ex false w).toRat : ℝ) =
      (if neg then -1 else 1) * (r : ℝ) * 2 ^ (L - 23) := by
  have hb : ((L+127-1)*2^23+r).toNat ≤ f32.maxFin := by change _ ≤ 2139095039; omega
  rw [show L+126 = L+127-1 by omega]
  exact Fmt.ex_place (f := f32) (.inr (.inr rfl)) neg (r := r) (L := L) hl hr.le hn hb

#print axioms f32_signed_place

end Lachesis.Float
