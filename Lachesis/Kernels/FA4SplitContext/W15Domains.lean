import Kernels.FA4SplitContext.TileLaunch
import Kernels.FA4SplitContext.PrepareWord

/-! # Coarse isolation needed for the forward decision

These obligations only classify traffic in the issued graph, including
events beyond a first disagreement. Neither the number of atomic updates
nor the existence or value of a mailbox publication belongs here. -/

namespace Lachesis.FA4SplitContext.W15
open Front Exec

variable {c : Call} {S : Launches} {p f a : Launched}

def MailOnly (H : History c S p f a) : Prop :=
  ∀ x < c.grid, ∀ l ∈ Tile.shared x 2384 16,
    ∀ e, H.X.Writes e → ¬H.X.IsInit e → H.X.In e l →
      ∃ t : S.Thread, ∃ i k fp n, t.1.val = 1 ∧ t.2.1.val = x ∧ t.2.2.val/32 = 15 ∧
        Fin.ofNat 32 (f.ℓ.leader x 15 full) = (S.prog.env t).lane ∧
        H.X.ev e = .own t (t,i) k (.acc ⟨fp,.write .weak n⟩) ∧ H.X.address e = some 0

structure Domains (H : History c S p f a) : Prop where
  query : ∀ j ≤ c.batch, Prepare.Private H .cuQ j
  counts : ∀ j < c.batch, Prepare.Private H .counts j
  counter : ∀ e l, H.X.Writes e → ¬H.X.IsInit e → H.X.In e (none,l) →
    l ∈ arrayBytes c p.ℓ .counter 0 4 → (H.X.ctaOf e).1 ≠ 0 →
    ∃ t : S.Thread, ∃ i v, t.1.val = 1 ∧ t.2.2.val = 480 ∧
      H.X.ev e = .own t (t,i) 0 (.acc ⟨Tile.words c p.ℓ .counter 0,
        .rmw (.strong (.relaxed,.relaxed) .gpu) (.atom (.alu (.add 32)) [1] 4) (some .ret) v⟩)
  mail : MailOnly H

end Lachesis.FA4SplitContext.W15
