import Kernels.MoeDispatch.Ticket.Order
import Kernels.MoeDispatch.Ticket.Unique
import Kernels.MoeDispatch.Done.Safe
import Kernels.MoeDispatch.Exchange.Receipt

/-! # Reading and forwarding the final local send count

The reset and all increments precede any forwarding load. This also
covers a winning empty rank. In that case the load reads the reset.
-/

namespace Lachesis.Dispatch.History.Sends.Counter
open Front Exec Finish
variable {S : Launches} {C : Calls} {H : History S C} {D : H.Sends}
    {j r q b : Nat} (B : D.Counter) (ids : H.IDReads) (hj : j < C.count)
    (hr : r < 8) (hq : q < 8)
include B hr hq

include ids hj in
theorem count_value : Exchange.CountValue D j r q (H.count j r q) := by
  intro t e hk idx lane won ev
  have whole := (B.sentWord hr hq).read idx ev (D.past hk (H.on_heap ev))
    (fun _ h => B.count_order hj hr hq idx lane won ev h)
  change (D.plan t hk).last.count.value.told.own 0 = .num (H.count j r q % 2^32) at whole
  rw [AllReduce.VectorRead.get,AllReduce.reply,whole,Val.loaded,
    Nat.mod_mod,Nat.mod_mod,Nat.mod_eq_of_lt (B.fits ids hr hq hj).2]

theorem sent_safe (hb : b < 4)
    (reads : ∀ ⦃e⦄, H.X.Reads e → ¬H.X.Writes e → H.X.In e (byte r (At.sent q+b)) →
      ∃ t : S.Thread, ∃ hk, t.1.val%8 = r ∧ t.2.2.val = q ∧
        (D.plan t hk).last.bid.chosen ∧
        H.X.ev e = .own t (t,countAt (D.plan t hk).triggerAt (C.rows (t.1.val/48) r) q+19) 0
          (.acc ⟨heapBytes t.1.val r (At.sent q) 4,
            .read .weak .ret ((D.plan t hk).last.count.value.told.own 0)⟩)) :
    ¬H.X.RaceAt (byte r (At.sent q+b)) := by
  apply (B.sentWord hr hq).safe hb
  intro e re nw hit
  obtain ⟨t,hk,rnk,lane,won,ev⟩ := reads re nw hit
  have idx : t.1.val = Dispatch.launch (t.1.val/48) 1 r := by unfold Dispatch.launch; omega
  refine ⟨_,LocalOp.read idx ev (D.past hk (H.on_heap ev)),?_⟩
  exact fun _ inc => B.count_order (H.contract.bound t.1) hr hq idx lane won ev inc

end Lachesis.Dispatch.History.Sends.Counter
#print axioms Lachesis.Dispatch.History.Sends.Counter.count_value
#print axioms Lachesis.Dispatch.History.Sends.Counter.sent_safe
