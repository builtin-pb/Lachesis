import Kernels.AllReduce.Slot.Norm
import Kernels.AllReduce.Push.Plan

/-! # The parts of a thread path that matter for communication -/

namespace Lachesis.AllReduce.History
open Front
variable {S : Launches} {C : Calls} {H : History S C} (A : H.Control)

structure Buffers where
  plan : ∀ (t : S.Thread), t.1.val%16 < 8 →
    let n := C.rows.getD (t.1.val/16) 0
    Push.Plan (A.path t) (t.1.val/16) (t.1.val%8) n (t.2.1.val%n) (t.2.1.val/n) t.2.2.val
  turn : ∀ t hp, (plan t hp).w.first = A.first t
  lengths : ∀ t hp, (plan t hp).w.lengths = A.lengths t
  norm : ∀ (t : S.Thread), 8 ≤ t.1.val%16 → A.NormPoll t

end Lachesis.AllReduce.History
