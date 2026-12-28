import Kernels.FA4SplitContext.Text
import Proofs.Kit.Flow.Rules

/-! # Register indices of the two copies of the softmax arithmetic -/

namespace Lachesis.FA4SplitContext.Partial.Read
open Front Flow

noncomputable def dst (p : Nat) : Nat :=
  ((forward.line p).2.dsts.head?).getD 0

end Lachesis.FA4SplitContext.Partial.Read
