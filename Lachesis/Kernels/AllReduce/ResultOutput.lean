import Kernels.AllReduce.ResultRows
import Kernels.AllReduce.ResultAccess
import Kernels.AllReduce.CountEnds
import Kernels.AllReduce.Ring.Empty

/-! # Results for all calls in a complete execution -/

namespace Lachesis.AllReduce.History.Buffers
open Front
variable {S : Launches} {C : Calls} {H : History S C} {A : H.Control}

theorem output (B : Buffers A) (full : S.prog.Executes H.runs H.X)
    (complete : ∀ t : S.Thread, ∃ q k e, H.X.ev e = .own t q k .exit)
    (N : NormPlans A.path)
    (first : ∀ t hn, (N t hn).first = A.first t)
    (grid : ∀ t hn, A.grid t = Norm.gridAt t.2.2.val (N t hn).saveAt)
    (values : ∀ t hn, (B.norm t hn).V = (N t hn).V)
    (linked : N.Linked) : Output S C H.X where
  rows := B.row_result full complete N first grid values linked
  once := (B.transfers full N first grid).tensors.once_of_exits complete
  turns := fun r hr => (A.turns r hr).ends complete
  empty := B.slots.empty full complete
  only := (B.transfers full N first grid).only

end Lachesis.AllReduce.History.Buffers
#print axioms Lachesis.AllReduce.History.Buffers.output
