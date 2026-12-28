import Kernels.FA4SplitContext.Schedule

/-! # The integer divisor from the actual FP32 operations, P137–146

Check the whole possible input interval in the kernel. Two indices keep the
depth of the decision small. Check for unspecified float results too, so
the walk can use these exact operations. -/

namespace Lachesis.FA4SplitContext.Call
open Lachesis.Float (f32)

private theorem bounded {P : Nat → Prop}
    (ok : ∀ i < 64, ∀ j < 128, 127 ≤ 128*i+j+1 → P (128*i+j+1)) :
    ∀ w, 127 ≤ w → w ≤ 8192 → P w := by
  intro w lo hi
  specialize ok ((w-1)/128) (by omega) ((w-1)%128) (by omega)
  rw [show 128 * ((w-1)/128) + (w-1)%128 + 1 = w by omega] at ok
  exact ok lo

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
theorem quota_certificate (w : Nat) (lo : 127 ≤ w) (hi : w ≤ 8192) :
    (15 ≤ quota w ∧ quota w ≤ 1024) ∧
      let cv := AluOp.fcvt (.int 32 true) f32 1 1 .rn false false false
      let mul := AluOp.flt .mul f32 1 .rn false false
      let div := AluOp.flt .div f32 1 .rn false false
      let x := cv.apply [w]
      let y := mul.apply [0x3f9420c5, x]
      let z := mul.apply [y, 0x41800000]
      (cv.unspec [w]).isNone ∧
      (mul.unspec [0x3f9420c5, x]).isNone ∧
      (mul.unspec [y, 0x41800000]).isNone ∧
      (div.unspec [z, 0x43140000]).isNone := by
  revert w
  apply bounded
  decide +kernel

theorem quota_bounds {w : Nat} (lo : 127 ≤ w) (hi : w ≤ 8192) :
    15 ≤ quota w ∧ quota w ≤ 1024 := (quota_certificate w lo hi).1

end Lachesis.FA4SplitContext.Call
