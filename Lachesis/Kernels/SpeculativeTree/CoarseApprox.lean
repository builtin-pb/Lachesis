import Kernels.SpeculativeTree.FPUnsigned

/-! # Error along a path in a nonnegative FP32 reduction

There are at most 38 additions within a chunk and at most 512
afterwards. Charging each addition 1.00004 times the unit roundoff
per unit exact mass covers earlier errors in its two operands. -/

namespace Lachesis.SpeculativeTree

structure Approx (w : Nat) (m : ℝ) (d : Nat) : Prop where
  word : w < 0x7f800000
  nonneg : 0 ≤ m
  err : |value w - m| ≤ (d:ℝ)*1.00004/2^24*m

variable {a b d d' : Nat} {A B : ℝ}

theorem Approx.exact (hw : a < 0x7f800000) : Approx a (value a) d := by
  have hp := (unsigned_fin hw).2
  exact ⟨hw,hp,by rw [sub_self,abs_zero]; positivity⟩

theorem Approx.mono (ha : Approx a A d) (hd : d ≤ d') : Approx a A d' := by
  have := ha.nonneg
  refine ⟨ha.word,ha.nonneg,ha.err.trans ?_⟩
  gcongr

theorem Approx.factor (ha : Approx a A d) (hd : d ≤ 550) :
    value a ≤ 1.00004*A := by
  have hd' : (d:ℝ) ≤ 550 := by exact_mod_cast hd
  linarith only [ha.nonneg,(abs_le.mp ha.err).2,mul_le_mul_of_nonneg_right hd' ha.nonneg]

theorem Approx.upper (ha : Approx a A d) (hs : A ≤ 3/2) (hd : d ≤ 550) :
    value a ≤ 2 := by linarith only [ha.factor hd,hs]

private theorem Approx.fits (ha : Approx a A d) (hb : Approx b B d)
    (hs : A+B ≤ 3/2) (hd : d ≤ 550) : value a + value b ≤ 2^120 := by
  linarith only [ha.factor hd,hb.factor hd,hs]

theorem Approx.add (ha : Approx a A d) (hb : Approx b B d)
    (hs : A+B ≤ 3/2) (hd : d < 550) : Approx (fp .add a b) (A+B) (d+1) := by
  have fit := ha.fits hb hs hd.le
  refine ⟨unsigned_of_add ha.word hb.word fit,add_nonneg ha.nonneg hb.nonneg,?_⟩
  have step := (fp_add_rel (unsigned_fin ha.word) (unsigned_fin hb.word) fit).2.2
  rw [abs_le,Nat.cast_add,Nat.cast_one]
  obtain ⟨la,ua⟩ := abs_le.mp ha.err
  obtain ⟨lb,ub⟩ := abs_le.mp hb.err
  obtain ⟨ls,us⟩ := abs_le.mp step
  constructor <;> linarith only [la,ua,lb,ub,ls,us,ha.factor hd.le,hb.factor hd.le]

theorem Approx.local_error (ha : Approx a A d) (hb : Approx b B d)
    (hs : A+B ≤ 3/2) (hd : d ≤ 20) :
    |value (fp .add a b) - (value a + value b)| ≤ 1.000002/2^24*(A+B) := by
  have fit := ha.fits hb hs (by omega)
  refine (fp_add_rel (unsigned_fin ha.word) (unsigned_fin hb.word) fit).2.2.trans ?_
  have hd' : (d:ℝ) ≤ 20 := by exact_mod_cast hd
  linarith only [ha.nonneg,hb.nonneg,(abs_le.mp ha.err).2,(abs_le.mp hb.err).2,
    mul_le_mul_of_nonneg_right hd' ha.nonneg,mul_le_mul_of_nonneg_right hd' hb.nonneg]

end Lachesis.SpeculativeTree
