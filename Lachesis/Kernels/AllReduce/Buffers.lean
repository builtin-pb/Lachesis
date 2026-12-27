import Kernels.AllReduce.Bar.Order
import Kernels.AllReduce.Slot.NormTrace
import Kernels.AllReduce.Slot.Trace

/-! # The same paths give both the control words and the slot accesses -/

namespace Lachesis.AllReduce.History
open Front

variable {S : Launches} {C : Calls} {H : History S C}
  (P : ∀ t, H.Prefix t) (aligned : ∀ t, (P t).Aligned) (K : PushPlans P) (N : NormPlans P)

def buffers : H.Buffers (Control.of_plans P aligned K N (bar_ordered P aligned K N)) where
  plan := K
  turn _t ht := (Control.of_plans_push_first P aligned K N _ ht).symm
  lengths _t ht := (Control.of_plans_lengths P aligned K N _ ht).symm
  norm t ht := (N t ht).slots (Control.of_plans_norm_first P aligned K N _ ht).symm

end Lachesis.AllReduce.History
