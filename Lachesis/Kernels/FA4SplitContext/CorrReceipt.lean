import Kernels.FA4SplitContext.TileRegion

/-! # Mailbox input to the correction warps, F6109–6115

The vector load has four reads in a single stage. A separate bound on
the second and fourth word suffices to confine writes. No property of
the new tile or request is needed. -/

namespace Lachesis.FA4SplitContext.Corr
open Front

variable {c : Call} {S : Launches} {p f a : Launched}

def Receipt (H : History c S p f a) (t : S.Thread) : Prop :=
  ∀ {i : Nat} {odd : Bool} {wait : Val} {e d w : H.E} {v b : Val} {k : Nat},
    H.X.ev e = .own t (t,i) 1 (.acc ⟨Tile.shared t.2.1.val 2368 8,
      .read (.strong .acquire .cta) (.wait (.parity odd)) wait⟩) →
    H.X.ev d = .own t (t,i+1) 0 (.acc ⟨Tile.shared t.2.1.val 2392 4,.read .weak .ret b⟩) →
    b ≠ .num c.batch →
    (k = 1 ∨ k = 3) →
    H.X.ev w = .own t (t,i+1) 0 (.acc ⟨Tile.shared t.2.1.val (2384+4*k) 4,
      .read .weak .ret v⟩) →
    ∃ n, v = .num n ∧ (if k = 1 then n < 16 else n % 65536 < c.splits)

end Lachesis.FA4SplitContext.Corr
