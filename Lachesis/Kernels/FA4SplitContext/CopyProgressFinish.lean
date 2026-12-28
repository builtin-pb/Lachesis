import Kernels.FA4SplitContext.CopyProgressReady

/-! # Responses in the epilogue, after the last payment
The mailbox and the correction release precede the four ring drains.
The last two waits retire Q stage one before its final rearm. -/
namespace Lachesis.FA4SplitContext.Tile.Loader.Progress
open Front Flow Exec
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}

def Final (σ : Stall c S p f a) (x : Nat) :=
  ∀ ⦃v : S.Thread⦄, v.1.val=1 → v.2.1.val=x → v.2.2.val/32=14 →
    ∀ ⦃o i b⦄, (o=2368 ∨ o=256 ∨ o=24 ∨ o=8) → σ.Waiting v b →
      Soft.Testing σ v b i (shared v.2.1.val o 8) false → False

end Lachesis.FA4SplitContext.Tile.Loader.Progress
