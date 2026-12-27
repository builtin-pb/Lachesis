import Kernels.MoeDispatch.Area.All
import Kernels.MoeDispatch.Expert.Private

/-! # Applying the writer partition

The counter history, the phase clock and the two flag protocols
each ask about one four-byte word at a time. No ordering assumption
is used to identify their writers. -/

namespace Lachesis.Dispatch.History.Sends
open Front Exec Exchange
variable {S : Launches} {C : Calls} {H : History S C} (D : H.Sends) (R : H.Ready)

include R in
theorem counters : D.Counter where
  plans := R.plans (by decide) (by decide)
  done hr hb := by
    intro e wr ni hit
    cases D.by_area R (Area.at_done hr hb) wr ni hit with
    | reset zero => exact .inl zero
    | done rank lane live step => exact .inr ⟨_,_,rank,lane,live,step⟩
  sent := by
    intro r q b hr hq hb e wr ni hit
    cases D.by_area R (Area.at_sent hr hq hb) wr ni hit with
    | @sent s y _ hy pos which =>
      have eq : q=s := by unfold At.sent at pos; omega
      rwa [eq]

include R D in
theorem ticks : TickCoverage H := by
  intro r e l hr mem wr ni hit
  obtain ⟨b,hb,rfl⟩ := AllReduce.globalBytes.mem.mp mem
  rw [Nat.zero_add] at hit
  cases D.by_area R (Area.at_clock hr hb) wr ni hit with
  | tick step => exact ⟨_,step⟩

include R in
theorem signals : Covered H 0 D.Sent := by
  intro s r e l hs hr mem wr ni hit
  obtain ⟨b,hb,rfl⟩ := AllReduce.globalBytes.mem.mp mem
  cases D.by_area R (Area.at_dispatch hr hs hb) wr ni hit with
  | @dispatch j q y hy pos step =>
    change At.dispatch s + b = _ at pos
    obtain rfl : s=q := by unfold At.dispatch at pos; omega
    exact ⟨_,step⟩

include R D in
theorem announcements : Covered H 1 (Announced H) := by
  intro s r e l hs hr mem wr ni hit
  obtain ⟨b,hb,rfl⟩ := AllReduce.globalBytes.mem.mp mem
  cases D.by_area R (Area.at_combine hr hs hb) wr ni hit with
  | @combine j q y hy pos step =>
    change At.combine C.capacity s + b = _ at pos
    obtain rfl : s=q := by unfold At.combine at pos; omega
    exact ⟨_,step⟩

include R D in
theorem exclusive : Expert.Private H where
  supplied := by
    intro j r _ _ w z wr hit
    by_contra ni
    cases D.by_area R (Area.private_at j r z (by decide : 4 < 7)) wr ni hit
  staging := by
    intro j r _ hr w z wr ni hit
    cases D.by_area R (Area.private_at j r z (by decide : 5 < 7)) wr ni hit with
    | @staging t i k code rank act =>
      have eq := Area.private_eq hr (by omega : t.1.val%8 < 8) (by decide : 5 < 7) (by decide : 5 < 7) rank
      exact ⟨t,i,k,by unfold Dispatch.launch; omega,act⟩

end Lachesis.Dispatch.History.Sends
#print axioms Lachesis.Dispatch.History.Sends.counters
#print axioms Lachesis.Dispatch.History.Sends.exclusive
