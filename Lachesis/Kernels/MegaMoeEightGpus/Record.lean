import Kernels.MegaMoeEightGpus.Code
import Proofs.Kit.Flow.Silent

namespace Lachesis.MegaMoeEightGpus
open Flow

/-- What a line of a thread records. -/
abbrev Rec := StepOut Loc

/-- How often a thread has been at a line. -/
def cnt (st : Nat → State) (K : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => cnt st K i + if (st i).pc = K then 1 else 0

end Lachesis.MegaMoeEightGpus
