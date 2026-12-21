import Proofs.Kit.Value.Dot.Decode
import FloatLib.Floats.Formats.BinaryInterchange.Model.Fields.Proof

/-!
# Exact transport through a single-precision result

A selected input survives the result rounding unchanged, down to the
sign of a zero. Use FloatLib's field projections. For a normal number
the top bit fixes the leading place, and at the bottom the exponent
floor keeps the unit of a subnormal.
-/

namespace Lachesis.Float

open FloatLib.Floats.Formats.BinaryInterchange

variable {x : Nat}

private theorem fields (hx : x < 2^32) :
    let v := f32.model x
    f32.sign v.signBit + (v.expField*2^23 + v.fracField) = x := by
  intro v
  have hv : v.toNatBits = x := by
    change x / 2 ^ 0 % 2^32 = x
    simpa only [pow_zero,Nat.div_one] using (Nat.mod_eq_of_lt hx)
  have hs : v.signBit = true ↔ 2^31 ≤ x := by
    rw [Model.signBit_eq_true_iff_signMaskNat_le,hv]
    rfl
  rw [Model.expField_eq_internal_apply,Model.fracField_eq_internal_apply,
    Model.Internal.expField,Model.Internal.fracField,hv]
  change (if v.signBit then 2^31 else 0) +
    (((x >>> 23) &&& (2^8-1))*2^23 + (x &&& (2^23-1))) = x
  rw [Nat.shiftRight_eq_div_pow,Nat.and_two_pow_sub_one_eq_mod,Nat.and_two_pow_sub_one_eq_mod]
  rw [if_congr hs rfl rfl]
  split <;> omega

private theorem raw_mag (m : Mode) (s : Bool) {e r : Nat} (hr : r < 2^23) :
    let n := (if e = 0 then 0 else 2^23) + r
    let q : ℤ := (max e 1 : Nat) - (127 : ℤ) - 23
    (if n = 0 then 0 else f32.mag m s false n 1 q) = e*2^23 + r := by
  intro n q
  by_cases hn : n = 0
  · rw [ite_eq_left hn]
    unfold n at hn
    split at hn <;> omega
  have hl := Nat.log2_self_le hn
  have hu : n.log2 < 24 := by
    by_contra! h
    have ht := (Nat.le_log2 hn).mp h
    unfold n at ht
    split at ht <;> omega
  have hlead : max ((n.log2 : ℤ) + q) (-126) = q + 23 := by
    by_cases he : e = 0
    · unfold q; omega
    have : 23 ≤ n.log2 := (Nat.le_log2 hn).mpr (by unfold n; rw [ite_eq_right he]; omega)
    unfold q; omega
  have hk : q - (q + 23) + 23 = 0 := by omega
  simp only [hn,↓reduceIte,Fmt.mag,Mode.rint,show f32.fracWidth = 23 from rfl,
    show f32.exponentBias = 127 from rfl,show (1 : Nat).log2 = 0 from rfl,
    Nat.cast_ofNat,Nat.cast_zero,pow_zero,mul_one,one_mul,hl.not_gt,sub_zero,
    Bool.false_eq_true,Bool.false_and,show (1 : ℤ) - 127 = -126 from rfl,hlead,hk,
    neg_zero,Int.toNat_zero,Nat.div_one,Nat.mod_one,bne_self_eq_false,
    Bool.toNat_false,add_zero]
  unfold q n
  split <;> omega

theorem f32_round_ex (m : Mode) (hx : x < 2^32) (hf : (f32.ex false x).fin = true) :
    f32.round m false false (f32.ex false x) = some x := by
  let v := f32.model x
  have hr : v.fracField < 2^23 := v.fracField_lt_pow2
  have he : v.expField < 2^8 := v.expField_lt_pow2
  obtain ⟨t,ht⟩ := Fmt.decode_fin hf
  rw [Fmt.decode] at ht
  dsimp only at ht
  split at ht
  · contradiction
  next hv =>
    have hn : v.expField ≠ 255 := by
      change ¬ ((v.expField == 255 && v.fracField != 0) || (v.expField == 255 && v.fracField == 0)) = true at hv
      intro h
      by_cases hz : v.fracField = 0 <;> simp [h,hz] at hv
    have hb : v.expField*2^23 + v.fracField ≤ f32.maxFin := by
      change _ ≤ 2139095039
      omega
    dsimp only [v] at *
    simp only [Fmt.ex,Fmt.decode,hv,↓reduceIte,Bool.false_and,Bool.false_eq_true,
      show f32.fracWidth = 23 from rfl,show f32.exponentBias = 127 from rfl,
      Nat.cast_ofNat,beq_iff_eq,Fmt.round,show f32.low = 0 from rfl,pow_zero,mul_one,Option.map_id']
    have hsig (s : Bool) (e r : Nat) :
        (if s then -((if e = 0 then 0 else 2^23) + (r : ℤ))
          else (if e = 0 then 0 else 2^23) + (r : ℤ)).natAbs =
        (if e = 0 then 0 else 2^23) + r := by split_ifs <;> omega
    rw [hsig,raw_mag m _ hr,ite_eq_left hb,fields hx]

#print axioms f32_round_ex

end Lachesis.Float
