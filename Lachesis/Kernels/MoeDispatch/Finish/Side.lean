import Kernels.MoeDispatch.Finish.Election
import Kernels.MoeDispatch.Exchange.Side
import Kernels.MoeDispatch.Exchange.Bank

/-! # The two events used to identify a dispatch exchange

The block index is chosen at runtime. The sender index in the flag
array and the lane polling it are both the rank s. -/

namespace Lachesis.Dispatch.History.Sends
open Front Exec Exchange Finish

variable {S : Launches} {C : Calls} {H : History S C} (D : H.Sends)

def Sent (j s r : Nat) (e : H.E) : Prop :=
  s < 8 ∧ r < 8 ∧ ∃ t : S.Thread, ∃ hk,
    t.1.val = Dispatch.launch j 1 s ∧ t.2.2.val = r ∧ (D.plan t hk).last.bid.chosen ∧
      AtStep H t (postAt (D.plan t hk).triggerAt (C.rows j s) r+13) 0 e

def Polled (j s r : Nat) (e : H.E) : Prop :=
  s < 8 ∧ r < 8 ∧ ∃ t : S.Thread, ∃ hk,
    t.1.val = Dispatch.launch j 1 r ∧ t.2.2.val = s ∧ (D.plan t hk).last.bid.chosen ∧
      AtStep H t (postAt (D.plan t hk).triggerAt (C.rows j r) s+23) 1 e

end Lachesis.Dispatch.History.Sends
