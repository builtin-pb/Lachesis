import Kernels.SparseAttention.Meet

/-! # The state shared by every role at PC 126 -/

namespace Lachesis.SparseAttention
open Front Flow

variable {k : KLaunch}

def common (t : Thread k) : Regs :=
  startRegs t ++ [(3,262144), (4,524288), (5,t.2.val), (6,wp t), (7,wp t), (9,ln t),
    (10,t.2.val/128), (11,t.2.val/128)]

def elected (t : Thread k) : Prop := k.leader t.1 (wp t) full % 32 = ln t

instance (t : Thread k) : Decidable (elected t) := by unfold elected; infer_instance

/-- Two shuffles and the CTA barrier, plus either one election or the
allocation, warp barrier and relinquish. -/
def initialMeetings (t : Thread k) : Nat :=
  if wp t = 2 then 6 else if wp t < 2 then 4 else 3

end Lachesis.SparseAttention
