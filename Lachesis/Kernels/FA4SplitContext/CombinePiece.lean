import Kernels.FA4SplitContext.Finish

/-! # A forward split, measured on the mass scale of the complete row

The log and output are the two actual published FP32 words. The two
estimates use the same denominator, even for a nearly empty piece. A
piece with small exact probability z therefore contributes its share
of the absolute floor. -/

namespace Lachesis.FA4SplitContext.Error
open FA4Causal (value)
open Lachesis.Float (f32)

structure Piece (B κ M Z z A O : ℝ) (L X : Nat) : Prop where
  log_fin : (f32.ex false L).fin
  out_fin : (f32.ex false X).fin
  log_bound : |value f32 L| ≤ κ + 13
  out_bound : |value f32 X| ≤ 2 * M
  mass : |Real.exp (value f32 L) / Z - z| ≤ (188 + 15*B + 102*κ) / 2^24 * z
  numerator : |value f32 X * (Real.exp (value f32 L) / Z) - O| ≤
    (65536 + 3600 + 46*B + 104*κ) / 2^24 * A + 2.6 * B / 2^24 * M * z

end Lachesis.FA4SplitContext.Error
