import Kernels.SparseAttention.SoftVote
import Proofs.Kit.Flow.Arith
import FloatLib.Floats.Formats.BinaryInterchange.Model.Fields.Proof

/-! # The negative-infinity sentinel and the compiler's log reduction -/

namespace Lachesis.SparseAttention.Soft
open Front Lachesis.Flow
open Lachesis.Float (f32)
open FloatLib.Floats.Formats.BinaryInterchange

theorem infFlag (x : Nat) :
    cmp ⟨false,true,false,false⟩ x negInf = true ↔ x%2^32 = negInf := by
  constructor
  · intro h
    have inf : f32.ex false x = .inf true := by
      unfold cmp at h
      rw [show f32.ex false negInf = .inf true from rfl] at h
      cases e : f32.ex false x with
      | nan => rw [e] at h; contradiction
      | num => rw [e] at h; contradiction
      | inf s => cases s <;> first | rfl | rw [e] at h; contradiction
    let v := f32.model x
    have both : v.isInfinite = true ∧ v.signBit = true := by
      cases hn : (f32.model x).isNaN <;> cases hi : (f32.model x).isInfinite <;>
        cases hs : (f32.model x).signBit <;>
        simp [Float.Fmt.ex,Float.Fmt.decode,hn,hi,hs] at inf ⊢
    obtain ⟨hi,hs⟩ := both
    have hv : v.toNatBits = x%2^32 := by
      change x / 2^0 % 2^32 = _
      simp
    rw [Model.signBit_eq_true_iff_signMaskNat_le,hv] at hs
    change 2^31 ≤ x%2^32 at hs
    change ((v.expField == 2^8-1) && (v.fracField == 0)) = true at hi
    rw [Bool.and_eq_true,beq_iff_eq,beq_iff_eq,Model.expField_eq_internal_apply,
      Model.fracField_eq_internal_apply,Model.Internal.expField,Model.Internal.fracField,hv] at hi
    change ((x%2^32) >>> 23) &&& (2^8-1) = 2^8-1 ∧ (x%2^32) &&& (2^23-1) = 0 at hi
    rw [Nat.shiftRight_eq_div_pow,Nat.and_two_pow_sub_one_eq_mod,Nat.and_two_pow_sub_one_eq_mod] at hi
    unfold negInf; omega
  · intro h
    unfold cmp
    rw [← Float.f32_ex_mod x false,h]
    rfl

theorem selectFlag (x y : Nat) (flag : Bool) :
    AluOp.apply .selp [x,y,flag.toNat] = if flag then x else y := by
  cases flag <;> rfl

theorem selectInf (x y z : Nat) :
    AluOp.apply .selp [x,y,(cmp ⟨false,true,false,false⟩ z negInf).toNat] =
      if z%2^32 = negInf then x else y := by
  simp only [selectFlag,infFlag]

theorem logAdd (x : Nat) :
    AluOp.apply (.add 32) [x,3235206485] = AluOp.apply (.sub 32) [x,1059760811] := by
  rw [a_add,a_sub]; unfold ofInt; omega

theorem logAnd (x : Nat) :
    AluOp.apply (.and 32) [x,4286578688] = x &&& 0xff800000 :=
  a_and (Nat.lt_of_le_of_lt Nat.and_le_right (by decide))

end Lachesis.SparseAttention.Soft
