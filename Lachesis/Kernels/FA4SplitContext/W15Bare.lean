import Kernels.FA4SplitContext.W15Setup

/-! # Mailbox footprint before identifying the elected sender -/

namespace Lachesis.FA4SplitContext.W15
open Front Exec
variable {c : Call} {S : Launches} {p f a : Launched}

def Publication (H : History c S p f a) (x : Nat) (empty : Bool) (e : H.E) : Prop :=
  ∃ t : S.Thread, ∃ i v, t.1.val = 1 ∧ t.2.1.val = x ∧
    (empty = false → t.2.2.val/32 = 15) ∧
    H.X.ev e = .own t (t,i) 0 (.acc ⟨Tile.shared x (offset empty) 8,
      .rmw (.strong (.relaxed,.release) .cta) (.mb 1 0) (some .ret) v⟩)

structure BareSetup (H : History c S p f a) : Prop where
  traffic : ∀ x < c.grid, ∀ empty, ∀ l ∈ Tile.shared x (offset empty) 8,
    ∀ e, (H.X.Writes e ∨ ∀ b, H.X.In e b ↔ b ∈ Tile.shared x (offset empty) 8) →
      ¬H.X.IsInit e → H.X.In e l →
      Fresh H x empty e ∨ Publication H x empty e ∨ Sampled H x empty e
  unique : ∀ x < c.grid, ∀ empty, ∀ z z', Fresh H x empty z → Fresh H x empty z' → z = z'
  ready : ∀ x < c.grid, ∀ empty, ∀ e, Publication H x empty e ∨ Sampled H x empty e →
    ∃ z, Fresh H x empty z ∧ H.X.Cause z e

def BareMail (H : History c S p f a) : Prop :=
  ∀ x < c.grid, ∀ l ∈ Tile.shared x 2384 16,
    ∀ e, H.X.Writes e → ¬H.X.IsInit e → H.X.In e l →
      ∃ t : S.Thread, ∃ i k fp n, t.1.val = 1 ∧ t.2.1.val = x ∧ t.2.2.val/32 = 15 ∧
        H.X.ev e = .own t (t,i) k (.acc ⟨fp,.write .weak n⟩) ∧ H.X.address e = some 0

end Lachesis.FA4SplitContext.W15
