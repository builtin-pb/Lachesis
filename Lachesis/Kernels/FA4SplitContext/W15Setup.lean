import Kernels.FA4SplitContext.W15Domains
import Proofs.Kit.Phase

/-! # The two mailbox barriers, before interpreting their phases

The full word is initialized to one and the empty word to 512. The
second CTA barrier must carry each fresh value to every later use.
There is no bound here on the number of updates in a bad suffix. -/

namespace Lachesis.FA4SplitContext.W15
open Front Exec

variable {c : Call} {S : Launches} {p f a : Launched}

def offset (empty : Bool) := if empty then 2376 else 2368

def capacity (empty : Bool) : MbCount :=
  if empty then ⟨512,by decide⟩ else ⟨1,by decide⟩

def Fresh (H : History c S p f a) (x : Nat) (empty : Bool) (z : H.E) : Prop :=
  ∃ t : S.Thread, ∃ i, t.1.val = 1 ∧ t.2.1.val = x ∧
    H.X.ev z = .own t (t,i) 0 (.acc ⟨Tile.shared x (offset empty) 8,.fresh (capacity empty)⟩)

def Arrived (H : History c S p f a) (x : Nat) (empty : Bool) (e : H.E) : Prop :=
  ∃ t : S.Thread, ∃ i v, t.1.val = 1 ∧ t.2.1.val = x ∧
    (empty = false → t.2.2.val/32 = 15 ∧
        Fin.ofNat 32 (f.ℓ.leader x 15 full) = (S.prog.env t).lane) ∧
    H.X.ev e = .own t (t,i) 0 (.acc ⟨Tile.shared x (offset empty) 8,
      .rmw (.strong (.relaxed,.release) .cta) (.mb 1 0) (some .ret) v⟩)

def Sampled (H : History c S p f a) (x : Nat) (empty : Bool) (e : H.E) : Prop :=
  ∃ t : S.Thread, ∃ i k s u v, t.1.val = 1 ∧ t.2.1.val = x ∧
    H.X.ev e = .own t (t,i) k (.acc ⟨Tile.shared x (offset empty) 8,.read (.strong s .cta) u v⟩)

structure Setup (H : History c S p f a) : Prop where
  traffic : ∀ x < c.grid, ∀ empty, ∀ l ∈ Tile.shared x (offset empty) 8,
    ∀ e, (H.X.Writes e ∨ ∀ b, H.X.In e b ↔ b ∈ Tile.shared x (offset empty) 8) →
      ¬H.X.IsInit e → H.X.In e l →
      Fresh H x empty e ∨ Arrived H x empty e ∨ Sampled H x empty e
  unique : ∀ x < c.grid, ∀ empty, ∀ z z', Fresh H x empty z → Fresh H x empty z' → z = z'
  ready : ∀ x < c.grid, ∀ empty, ∀ e, Arrived H x empty e ∨ Sampled H x empty e →
    ∃ z, Fresh H x empty z ∧ H.X.Cause z e

end Lachesis.FA4SplitContext.W15
