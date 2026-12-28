import Kernels.SpeculativeTree.FinePhaseFetch
import Kernels.SpeculativeTree.ChunkReached

/-! # Agreement through outputs, exits and synchronization

A partial vector load at a stall need only have the positions preceding
the stall represented. Every store used in the argument, on the other
hand, belongs to a record strictly before the cut. -/

namespace Lachesis.SpeculativeTree.Fine.Plans
open Front
variable {S : Launches} {n : Nat} {calls : Nat → Batch}
  {H : History S programs n calls}

def Aligned (P : Plans H) : Prop :=
  ∀ (t : S.Thread) (ht : t.1.val%3 = 2), ∀ ⦃e : H.E⦄ ⦃i k y⦄, H.X.ev e = .own t (t,i) k y →
    (H.barAt t i ∨ y = .exit ∨ ∃ a : Access Location Empty .thread,
      y = .acc a ∧ a.op.writes ∧ (Chunk.LocalByte a ∨ ∃ l ∈ a.fp, ¬Chunk.Raw.internal t l)) →
    i < (P.atThread t ht).lane.cut

end Lachesis.SpeculativeTree.Fine.Plans
