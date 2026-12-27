import Kernels.AllReduce.Push.Trace
import Kernels.AllReduce.Norm.Trace
import Kernels.AllReduce.Buffers

/-! # Instruction paths for every thread in a history -/

namespace Lachesis.AllReduce.History
open Front

variable {S : Launches} {C : Calls}

theorem paths (H : History S C) :
    ∃ P : ∀ t, H.Prefix t, Nonempty (PushPlans P) ∧ Nonempty (NormPlans P) := by
  let P := fun t => Classical.choice (H.of_issued t)
  exact ⟨P,⟨fun t hp => Classical.choice (Push.trace (P t) hp)⟩,
    ⟨fun t hn => Classical.choice (Norm.trace (P t) hn)⟩⟩

end Lachesis.AllReduce.History
