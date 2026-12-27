import Kernels.SparseAttention.HangPath
import Kernels.SparseAttention.Prefix

/-! # An mbarrier instruction identified by its position on a lane -/

namespace Lachesis.SparseAttention.History
open Front

variable {k : KLaunch} {d : KDecoded}

/-- Includes the node about to block. The prefix passed its checks,
the instruction itself has only produced its record. -/
def AtTick (H : History k d) (t : Thread k) (i : Nat) (op : MbOp) : Prop :=
  ∃ ts m a next, ∃ x : Tree.Item,
    (Tree.plan (env k d t)).Path 0 (Tree.program t (tasks k H.runs t.1))
      ((H.runs t).take i) ts m (.ask a next) ∧
    (H.runs t)[i]? = some x.recd ∧ x.AtNode m a x.recd ∧ a.tick = some op

theorem at_tick {H : History k d} {t : Thread k} {i m : Nat} {ts : List (Option Tree.Item)}
    {last : Tree} {x : Tree.Item} {op : MbOp}
    (path : (Tree.plan (env k d t)).Path 0 (Tree.program t (tasks k H.runs t.1))
      (H.runs t) ts m last)
    (at_ : ts[i]? = some (some x)) (tick : x.act.tick = some op) :
    H.AtTick t i op := by
  obtain ⟨hr,he,_,next,pre,_⟩ := Tree.position path at_
  exact ⟨_,_,_,_,_,pre,hr,⟨rfl,rfl,rfl,he⟩,tick⟩

end Lachesis.SparseAttention.History
