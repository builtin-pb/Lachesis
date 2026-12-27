import Kernels.MoeDispatch.Send.Plan
import Kernels.MoeDispatch.Finish.Positions
import Kernels.MoeDispatch.Exchange.Record

/-! # The facts needed of the last arrival counter

Only nonempty ranks use this counter. An arrival means that the
release increment actually occurred, even in a prefix with no exits.
The empty rank instead elects its single block by construction. -/

namespace Lachesis.Dispatch.History.Sends
open Front Exec Exchange

variable {S : Launches} {C : Calls} {H : History S C} (D : H.Sends)

def Arrived (t : S.Thread) (hk : t.1.val/8%6 = 1) : Prop :=
  ∃ e, AtStep H t ((D.plan t hk).triggerAt+9) 0 e

def Last (j r z : Nat) : Prop :=
  ∃ t : S.Thread, ∃ hk, t.1.val = Dispatch.launch j 1 r ∧ t.2.1.val = z ∧ t.2.2.val = 0 ∧
    D.Arrived t hk ∧ ((D.plan t hk).last.bid.done.get 0+1)%2^32 = C.rows j r

structure Election : Prop where
  once : ∀ {j r x y}, j < C.count → r < 8 → C.rows j r ≠ 0 →
    D.Last j r x → D.Last j r y → x = y
  select : ∀ {j r}, j < C.count → r < 8 → C.rows j r ≠ 0 →
    (∀ t hk, t.1.val = Dispatch.launch j 1 r → t.2.2.val = 0 → D.Arrived t hk) →
    ∃ x, D.Last j r x

def Winner (j r z : Nat) : Prop :=
  if C.rows j r = 0 then z = 0 else D.Last j r z

variable {D} {j r x y : Nat}

theorem Election.unique (E : D.Election) (hj : j < C.count) (hr : r < 8)
    (hx : D.Winner j r x) (hy : D.Winner j r y) : x = y := by
  unfold Winner at *
  split at hx <;> rename_i hn
  · rw [ite_eq_left hn] at hy; exact hx.trans hy.symm
  · rw [ite_eq_right hn] at hy; exact E.once hj hr hn hx hy

end Lachesis.Dispatch.History.Sends
