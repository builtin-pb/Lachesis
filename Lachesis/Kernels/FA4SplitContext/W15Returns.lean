import Kernels.FA4SplitContext.W15Setup

/-! # Interface with the other forward warps

Only the scheduler warp publishes. All warps return the slot. The
per-thread fact to extract from each non-scheduling warp is whether
that thread has arrived at the empty barrier at most once, and after an active
exit, at least once. -/

namespace Lachesis.FA4SplitContext.W15
open Front Exec
variable {c : Call} {S : Launches} {p f a : Launched}

def Return (H : History c S p f a) (t : S.Thread) (w : H.E) : Prop :=
  ∃ i v, H.X.ev w = .own t (t,i) 0 (.acc ⟨Tile.shared t.2.1.val 2376 8,
    .rmw (.strong (.relaxed,.release) .cta) (.mb 1 0) (some .ret) v⟩)

structure Returns (H : History c S p f a) : Prop where
  single : ∀ t : S.Thread, t.1.val = 1 → t.2.2.val/32 ≠ 15 →
    ∀ e w, Return H t e → Return H t w → e = w
  issued : ∀ t : S.Thread, t.1.val = 1 → t.2.2.val/32 ≠ 15 →
    t.2.1.val < c.tickets c.batch → (∃ q k e, H.X.ev e = .own t q k .exit) →
    ∃ w, Return H t w

end Lachesis.FA4SplitContext.W15
