import Proofs.SealKV.Code

/-! The piece guard skips precisely the binary32 negative-infinity encoding. -/

namespace Lachesis.SealKV

open Lachesis.Float
open FloatLib.Floats.Formats.BinaryInterchange

private theorem negInf_word {w : Nat} (hw : w < 2^32) (h : f32.ex false w = .inf true) :
    w = maskedWord := by
  unfold Fmt.ex at h
  cases hd : f32.decode w with
  | some t => simp [hd] at h
  | none =>
    simp only [hd] at h
    have hnan : (f32.model w).isNaN = false := by
      by_contra hh
      have hn := Bool.eq_true_of_not_eq_false hh
      simp [hn] at h
    have hsign : (f32.model w).signBit = true := by simpa [hnan] using h
    have hinf : (f32.model w).isInfinite = true := by
      unfold Fmt.decode at hd
      simp only [hnan,Bool.false_or] at hd
      cases hi : (f32.model w).isInfinite
      · simp [hi] at hd
      · rfl
    have hmsb : 2^31 ≤ w := by
      rw [Model.signBit_eq_msb,BitVec.msb_eq_decide] at hsign
      change decide (2^31 ≤ (BitVec.ofNat 32 (w / 2^0)).toNat) = true at hsign
      rw [Nat.pow_zero,Nat.div_one,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hw] at hsign
      exact of_decide_eq_true hsign
    change (((f32.model w).expField == 255) && ((f32.model w).fracField == 0)) = true at hinf
    obtain ⟨he,hf⟩ := Bool.and_eq_true_iff.mp hinf
    have hexp : (f32.model w).expField = w / 2^23 % 2^8 := by
      change (((BitVec.ofNat 32 (w / 2^0) >>> (23 : Nat)) &&& (255#32)).toNat) = _
      rw [BitVec.toNat_and,BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,Nat.pow_zero,Nat.div_one,Nat.mod_eq_of_lt hw]
      change (w >>> 23) &&& (2^8-1) = _
      rw [Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow]
    have hfrac : (f32.model w).fracField = w % 2^23 := by
      change ((BitVec.ofNat 32 (w / 2^0) &&& (8388607#32)).toNat) = _
      rw [BitVec.toNat_and,BitVec.toNat_ofNat,Nat.pow_zero,Nat.div_one,Nat.mod_eq_of_lt hw]
      change w &&& (2^23-1) = _
      exact Nat.and_two_pow_sub_one_eq_mod w 23
    have he' := beq_iff_eq.mp he
    have hf' := beq_iff_eq.mp hf
    rw [hexp] at he'
    rw [hfrac] at hf'
    unfold maskedWord
    omega

theorem mask_apply {w : Nat} (hw : w < 2^32) :
    maskTest.apply [w,maskedWord] = (decide (w = maskedWord)).toNat := by
  have hneg : f32.ex false maskedWord = .inf true := by decide +kernel
  change (if (Rel.holds ⟨false,true,false,false⟩ ((f32.ex false w).cmp (f32.ex false maskedWord))) then 1 else 0) =
    (decide (w = maskedWord)).toNat
  rw [hneg]
  by_cases h : w = maskedWord
  · subst w
    simp [hneg,Ex.cmp,Rel.holds]
  · have h' : f32.ex false w ≠ .inf true := fun he => h (negInf_word hw he)
    cases he : f32.ex false w with
    | num s n d q => cases s <;> simp [Ex.cmp,Rel.holds,h]
    | nan c => simp [Ex.cmp,Rel.holds,h]
    | inf s => cases s <;> simp_all [Ex.cmp,Rel.holds]

end Lachesis.SealKV
