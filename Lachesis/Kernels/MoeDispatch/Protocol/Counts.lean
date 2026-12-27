import Kernels.MoeDispatch.Protocol.Base
import Kernels.MoeDispatch.Area.Input
import Kernels.MoeDispatch.Ticket.Sent
import Kernels.MoeDispatch.Ticket.Round
import Kernels.MoeDispatch.Reads.Control
import Kernels.MoeDispatch.Exchange.Again
import Kernels.MoeDispatch.Exchange.Traffic
import Kernels.MoeDispatch.Exchange.ReceiptRead
import Kernels.MoeDispatch.Exchange.ReceiptLeaves

/-! # The counters at the two consumers and at the end of a call

Only the end-of-call statements need all threads to have exited.
The ticket bound and the value tested by an actual count load are
already determined in any admitted prefix. -/

namespace Lachesis.Dispatch.History.Sends.Protocol
open Front Exec Exchange

variable {S : Launches} {C : Calls} {H : History S C} {D : H.Sends}
    {F : Flags H} (P : D.Protocol F) {j r : Nat}

include P in
private theorem traffic : Traffic D := by
  obtain ⟨_,⟨A⟩⟩ := P.replay
  exact D.traffic P.ready A

def receipts : Receipts D F :=
  P.traffic.receipts P.updates (D.ticks P.ready) P.prep (D.counters P.ready).election
    P.fences P.sent

include P in
theorem reads (hj : j < C.count) (hr : r < 8) :
    CountReads H j r (fun s => H.count j s r) := by
  have B := D.counters P.ready
  have ids := D.ids P.ready
  exact P.receipts.counts hr (fun s hs => (B.fits ids hs hr hj).1)
    (fun s hs => B.count_value ids hj hs hr)

variable (finished : ∀ t : S.Thread, ∃ q k e, H.X.ev e = .own t q k .exit)
    (hj : j < C.count) (hr : r < 8)
include P finished hj hr

theorem counts : leaves H.X j r At.done (C.rows j r) ∧ ∀ q < 8,
    leaves H.X j r (At.sent q) (H.count j r q) ∧
    word H.X (Dispatch.launch j 1 r) q (At.received (C.before+j) r) (H.count j r q) := by
  have B := D.counters P.ready
  have ids := D.ids P.ready
  refine ⟨B.done_leaves hr hj (fun t _ => finished t) ?_,?_⟩
  · intro t hk idx lane live
    obtain ⟨q,k,e,ev⟩ := finished t
    obtain ⟨i,rfl,_⟩ := H.exit_pos ev
    have call : t.1.val/48 = j := by unfold Dispatch.launch at idx; omega
    have rank : t.1.val%8 = r := by unfold Dispatch.launch at idx; omega
    exact D.arrived_on_exit lane (by rw [call,rank]; exact live) ev
  intro q hq
  exact ⟨B.sent_leaves ids hj hr hq (fun t _ => finished t),
    P.receipts.word finished hj hq hr (B.count_value ids hj hr hq)⟩

theorem again : ∀ w ∈ Dispatch.ready C.capacity (C.before+j+1), leaves H.X j r w.1 w.2 := by
  apply Exchange.again F P.clock finished hj hr
  exact fun _ hs => P.receipts.clear finished (P.ready.plans (by decide) (by decide)) hj hr hs

end Lachesis.Dispatch.History.Sends.Protocol
#print axioms Lachesis.Dispatch.History.Sends.Protocol.reads
#print axioms Lachesis.Dispatch.History.Sends.Protocol.counts
#print axioms Lachesis.Dispatch.History.Sends.Protocol.again
