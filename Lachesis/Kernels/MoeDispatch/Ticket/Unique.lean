import Kernels.MoeDispatch.Ticket.Origin
import Kernels.MoeDispatch.Combine.Destinations

/-! # A row reserves at most one ticket per owner

Equal blocks give equal rows. The first ID of that row for this peer
fixes the lane. Its sole allocation instruction fixes the event.
This argument needs neither exits nor a final count load.
-/

namespace Lachesis.Dispatch.History.Sends
open Front Exec Finset
variable {S : Launches} {C : Calls} {H : History S C} {D : H.Sends}
    {j r q : Nat} {e f : H.E} (ids : H.IDReads) (hr : r < 8)

include ids hr in
theorem same_token (D : H.Sends)
    (a : Increment H j r (At.sent q) .relaxed e)
    (b : Increment H j r (At.sent q) .relaxed f)
    (same : (H.X.ctaOf e).2 = (H.X.ctaOf f).2) : e = f := by
  obtain ⟨t,hk,idx,live,lane,won,cta,lead,own,_,ev⟩ := D.selected ids hr a
  obtain ⟨u,hu,iu,_,lu,_,cu,first,peer,_,fv⟩ := D.selected ids hr b
  have block := cta.symm.trans (same.trans cu)
  rw [← block] at first peer
  have visit : visits C j r t.2.1.val q := ⟨_,lane,own⟩
  have pos := (first_of_visits visit).unique ⟨lane,lead,own⟩ ⟨lu,first,peer⟩
  obtain rfl : t = u := thread_ext (idx.trans iu.symm) block pos
  exact Prefix.same_event (D.aligned t hk) ev fv ((D.plan t hk).add_record live lane won)

namespace Counter
variable (B : D.Counter) (hq : q < 8)
include B ids hr hq

theorem bound (j : Nat) : H.count j r q ≤ C.rows j r := by
  have localRank := (B.sentWord hr hq).rank
  unfold count
  rw [← card_range (C.rows j r)]
  refine card_le_card_of_injOn (fun a => (H.X.ctaOf a).2) ?_ ?_
  · intro a ha
    exact mem_range.mpr (D.token ids localRank (mem_adds.mp ha)).1
  intro a ha b hb eq
  exact D.same_token ids localRank (mem_adds.mp ha) (mem_adds.mp hb) eq

theorem fits (hj : j < C.count) : H.count j r q ≤ C.slots j ∧ H.count j r q < 2^32 := by
  have cap := (H.contract.valid.step j hj).2
  have le := (B.bound ids hr hq j).trans (cap.2.1 r hr)
  exact ⟨le,le.trans_lt ((cap.1.trans H.contract.valid.room).trans_lt (by decide))⟩

end Counter

include ids hr in
theorem position (D : H.Sends) (h : Increment H j r (At.sent q) .relaxed e) :
    H.slot j r q (H.X.ctaOf e).2 = ticket H j r (At.sent q) .relaxed e := by
  have present : ∃ a, Increment H j r (At.sent q) .relaxed a ∧
      (H.X.ctaOf a).2 = (H.X.ctaOf e).2 := ⟨e,h,rfl⟩
  rw [slot,dite_eq_left present,D.same_token ids hr present.choose_spec.1 h present.choose_spec.2]

end Lachesis.Dispatch.History.Sends
#print axioms Lachesis.Dispatch.History.Sends.Counter.bound
