import Kernels.SparseAttention.MaskRoleBits
import Kernels.SparseAttention.Spec

/-! # Reading four consecutive mask bytes in one word

The low bit of each byte controls a nonzero test. Bits 1 through 6
use equality, and the high bit is a signed comparison with −1.
In the middle two bytes the sign comes through bfe.s32. -/

namespace Lachesis.SparseAttention
open Front Flow

def maskWord (k : KLaunch) (r j : Nat) : Nat :=
  ofBits 32 fun i => selected k r (j+i)

namespace MaskUse
variable {k : KLaunch} {r j : Nat}

/-- As for ballots in Dispatch. -/
private theorem spec (f : Nat → Bool) : ∀ n,
    ofBits n f < 2^n ∧ ∀ i < n, (ofBits n f).testBit i = f i
  | 0 => ⟨by simp [ofBits], by omega⟩
  | n+1 => by
    obtain ⟨bound,prev⟩ := spec f n
    have step : ofBits (n+1) f = if f n then 2^n + ofBits n f else ofBits n f := by
      unfold ofBits
      rw [List.range_succ,List.foldl_append]
      cases h : f n <;> simp [h,Nat.add_comm]
    rw [step]
    split
    · refine ⟨by rw [Nat.pow_succ]; omega, fun i hi => ?_⟩
      by_cases hv : i = n
      · subst i; rw [Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow bound]; simp_all
      · rw [Nat.testBit_two_pow_add_gt (by omega),prev i (by omega)]
    · refine ⟨by rw [Nat.pow_succ]; omega, fun i hi => ?_⟩
      by_cases hv : i = n
      · subst i; rw [Nat.testBit_lt_two_pow bound]; simp_all
      · exact prev _ (by omega)

theorem bound (k : KLaunch) (r j : Nat) : maskWord k r j < 2^32 := (spec _ _).1

theorem bit {i : Nat} (hi : i < 32) :
    (maskWord k r j).testBit i = selected k r (j+i) := (spec _ 32).2 i hi

theorem byte {u : Nat} (hu : u < 4) :
    bits (maskWord k r j) (8*u) 8 = maskByte k r (j+8*u) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [bits,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow]
  by_cases hi : i < 8
  · rw [decide_eq_true hi,Bool.true_and,bit (by omega),MaskRole.tested _ _ _ hi]
    congr 1; omega
  · have h : maskByte k r (j+8*u) < 2^8 := (spec _ _).1
    rw [decide_eq_false hi,Bool.false_and,Nat.testBit_lt_two_pow
      (lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (show 8 ≤ i by omega)))]

theorem first (x w : Nat) :
    AluOp.apply .selp [x,negInf,AluOp.apply (.setp .ne 32 false)
      [AluOp.apply (.and 32) [w,1],0]] = if w.testBit 0 then x else negInf := by
  rw [a_low (y := 1) (k := 1) rfl (by decide),a_ne,a_sel_ind,Nat.testBit_eq_decide_div_mod_eq]
  simp only [decide_eq_true_eq]
  exact if_congr (by omega) rfl rfl

theorem middle (x w : Nat) {i : Nat} (hi : i < 16) :
    AluOp.apply .selp [negInf,x,AluOp.apply (.setp .eq 16 false)
      [AluOp.apply (.and 16) [w,2^i],0]] = if w.testBit i then x else negInf := by
  have h : 2^i < 2^16 := Nat.pow_lt_pow_right (by decide) hi
  rw [a_bit rfl hi,a_eq,a_sel_ind,Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (w / 2^i) with e|e
  · simp [e]
  · rw [e,one_mul,Nat.mod_eq_of_lt h]; simp

theorem sign (x w : Nat) :
    AluOp.apply .selp [negInf,x,AluOp.apply (.setp .gt 16 true)
      [AluOp.apply (.cvt 16 8 true) [w],65535]] = if w.testBit 7 then x else negInf := by
  rw [a_gts,a_sel_ind,Nat.testBit_eq_decide_div_mod_eq]
  change (if (-1 : Int) < toInt 16 (ofInt 16 (toInt 8 w)) then negInf else x) = _
  simp only [decide_eq_true_eq,toInt,ofInt]
  split_ifs <;> omega

theorem last (x w : Nat) :
    AluOp.apply .selp [negInf,x,AluOp.apply (.setp .gt 32 true)
      [w,4294967295]] = if w.testBit 31 then x else negInf := by
  rw [a_gts,a_sel_ind,Nat.testBit_eq_decide_div_mod_eq]
  change (if (-1 : Int) < toInt 32 w then negInf else x) = _
  simp only [decide_eq_true_eq,toInt]
  split_ifs <;> omega

theorem bfe (w : Nat) {s : Nat} (hs : s < 25) :
    (AluOp.apply (.bfe 32 true) [w,s,8]).testBit 7 = w.testBit (s+7) := by
  simp only [AluOp.apply,(spec _ 32).2 7 (by decide)]
  rw [Nat.mod_eq_of_lt (by omega : s < 256)]
  exact ite_eq_left (by omega)

end MaskUse
end Lachesis.SparseAttention
