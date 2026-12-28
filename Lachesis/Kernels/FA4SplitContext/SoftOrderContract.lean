import Kernels.FA4SplitContext.MatrixGroups

/-! # Which values cross the score and probability rectangles
The scores are 64-wide rows, the probabilities four 8-word slices.
Each intermediate accumulator is read back in full. -/
namespace Lachesis.FA4SplitContext.Soft.Order
open Front Tile.Matrix
open Corr.Fix (Block)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}

structure Readback (H : History c S p f a) (B : Block c) (x u : Nat) (g : Groups H) : Prop where
  running : ∀ j < size B, ∀ d < 11,
    H.X.rv (g.qk j (d+1)).acc = .num (g.qk j d).packed
  score : ∀ t : S.Thread, Link.Lane x u t → ∀ j < size B, ∀ m < 64,
    (actual H t B).raw j m = bits (g.qk j 11).packed (32*(64*(t.2.2.val%128)+m)) 32
  probability : ∀ j < size B, ∀ d < 4, ∃ v,
    H.X.rv (g.pv j d).left = .num v ∧
    ∀ t : S.Thread, Link.Lane x u t → ∀ k < 8,
      bits v (32*(8*(t.2.2.val%128)+k)) 32 = (actual H t B).cell j (8*d+k)

end Lachesis.FA4SplitContext.Soft.Order
