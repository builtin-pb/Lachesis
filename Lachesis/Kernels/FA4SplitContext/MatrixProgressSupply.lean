import Kernels.FA4SplitContext.MatrixRingReader
import Kernels.FA4SplitContext.SoftHalt

/-! # Input progress used by the matrix warp -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Progress
open Front Flow
open Corr.Fix (Block)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}

structure Supply (σ : Stall c S p f a) : Prop where
  query : ∀ ⦃t l : S.Thread⦄ ⦃B : Block c⦄, Reader σ.H B l →
    t.1.val=1 → t.2.1.val=l.2.1.val → t.2.2.val/32=12 →
    ∀ ⦃u i b⦄, u<2 → σ.Waiting t b →
    Soft.Testing σ t b i (shared t.2.1.val (8*u) 8) false → False
  kv : ∀ ⦃t l : S.Thread⦄ ⦃B : Block c⦄ (R : Reader σ.H B l),
    t.1.val=1 → t.2.1.val=l.2.1.val → t.2.2.val/32=12 →
    ∀ ⦃k i b⦄, k<2*Soft.size B → (4≤k → ∃ e, R.Gave (k-4) e) → (¬∃ e, R.Gave k e) → σ.Waiting t b →
    Soft.Testing σ t b i (shared t.2.1.val (fullOff k) 8)
      (Phase.odd .parity (consumer k)) → False

end Lachesis.FA4SplitContext.Tile.Matrix.Progress
