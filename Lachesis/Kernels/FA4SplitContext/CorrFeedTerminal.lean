import Kernels.FA4SplitContext.SoftFeedPlan

/-! # The last matrix receipt needed by a correction lane
The load of the last accumulator waits on the half's final commit.
This is the one return that has no later score with which to prove
that the matrix warp consumed the previous probability packet. -/
namespace Lachesis.FA4SplitContext.Soft.Feed
open Front Flow Tile
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}

def Terminal (H : History c S p f a) (x u : Nat) :=
  ∀ ⦃B : Corr.Fix.Block c⦄ ⦃t : S.Thread⦄ ⦃i v e⦄,
    c.owner B.b (256*B.m) B.h B.s = x → Link.Lane x 2 t →
    Link.Stage H t i 1 (Tile.shared x (160+8*u) 8)
      (.read (.strong .acquire .cta) (.wait (.parity false)) v) e →
    ∃ q, Received H x u .lower (Corr.Fix.turns c B.b B.s) q ∧ H.X.Before q e

end Lachesis.FA4SplitContext.Soft.Feed
