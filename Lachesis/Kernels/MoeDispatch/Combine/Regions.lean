import Kernels.MoeDispatch.Global

/-! # Global separation used by the combining thread

Only its own launch can access a rank's output tensor. A read of
returned data belongs to a combine launch. -/

namespace Lachesis.Dispatch.History
open Front Exec
variable {S : Launches} {C : Calls}

def OutputOnly (H : History S C) : Prop :=
  ∀ {j r b f}, j < C.count → r < 8 → ¬H.X.IsInit f → H.X.IsMemOp f →
    H.X.In f (byte (localMem j r 6) b) → ∃ t : S.Thread, ∃ i k,
      t.1.val = Dispatch.launch j 5 r ∧ H.Global t i k f

def PullOnly (H : History S C) : Prop :=
  ∀ {q z f}, q < 8 → At.contributions C.capacity ≤ z → z < At.size C.capacity →
    ¬H.X.IsInit f → H.X.Reads f → H.X.In f (byte q z) →
      ∃ t : S.Thread, ∃ i k, t.1.val/8%6 = 5 ∧ H.Global t i k f

end Lachesis.Dispatch.History
