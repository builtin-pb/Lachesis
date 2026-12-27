import Kernels.MoeDispatch.Protocol.Footprint
import Kernels.MoeDispatch.Protocol.Counts
import Kernels.MoeDispatch.Exchange.ReceiptSafety

/-! # Conflict freedom on the protocol bytes

On the two flag arrays the accesses are system-scope. The other
words rely on the preceding phase, the ticket order, or the
cross-device order carried by those flags. -/

namespace Lachesis.Dispatch.History.Sends.Protocol
open Front Exec Exchange

variable {S : Launches} {C : Calls} {H : History S C} {D : H.Sends}
    {F : Flags H} (P : D.Protocol F) {m b : Nat}
include P

private theorem flag {i s y} (hr : m < 8) (hs : s < 8) (hy : y < 4) :
    ¬H.X.RaceAt (byte m (offset C.capacity i s+y)) := by
  obtain ⟨_,⟨A⟩⟩ := P.replay
  have hl : byte m (offset C.capacity i s+y) ∈ globalBytes m (offset C.capacity i s) 4 :=
    List.mem_of_getElem? (AllReduce.globalBytes.get hy)
  exact (F.safe hs hr hl (D.test_read P.ready A hs hr hl)).1

theorem safe
    (tag : Area.atByte C.capacity m b ∈ [.clock,.done,.sent,.count,.dispatch,.combine]) :
    ¬H.X.RaceAt (byte m b) := by
  have hm : m < 8 := by
    by_contra! ge
    simp [Area.atByte,ge] at tag
  obtain ⟨_,⟨A⟩⟩ := P.replay
  intro race
  have witness := race
  obtain ⟨w,_,wr,_,ni,_,hit,_⟩ := witness
  simp only [List.mem_cons,List.not_mem_nil,or_false] at tag
  rcases tag with tag|tag|tag|tag|tag|tag
  · have hb : b < 4 := by unfold Area.atByte at tag; split_ifs at tag; omega
    have hl : byte m b ∈ globalBytes m 0 4 :=
      AllReduce.globalBytes.mem.mpr ⟨b,hb,by simp [byte]⟩
    exact (P.clock.safe hm hl (D.phase_read P.ready A P.updates (D.ticks P.ready) hm hl)).1 race
  · have range : 4 ≤ b ∧ b < 8 := by
      unfold Area.atByte at tag; split_ifs at tag; omega
    have hb : b-4 < 4 := by omega
    rw [show b = At.done+(b-4) by unfold At.done; omega] at race
    exact ((D.counters P.ready).doneWord hm).safe hb
      (fun {_} rd nw hit => (D.done_read P.ready A hm hb rd nw hit).elim) race
  · cases D.by_area P.ready tag wr ni hit with
    | sent hs hy pos _ =>
      rw [pos] at race
      exact (D.counters P.ready).sent_safe hm hs hy (D.sent_read P.ready A hm hs hy) race
  · obtain ⟨x,s,y,hs,hy,rfl⟩ := P.count_byte tag wr ni hit
    exact (P.receipts.safe (x:=x) hm hs hy).1 race
  · cases D.by_area P.ready tag wr ni hit with
    | dispatch hy pos step =>
      rw [pos] at race
      exact P.flag (i:=0) hm step.1 hy race
  cases D.by_area P.ready tag wr ni hit with
  | combine hy pos step =>
    rw [pos] at race
    exact P.flag (i:=1) hm step.1 hy race

end Lachesis.Dispatch.History.Sends.Protocol
#print axioms Lachesis.Dispatch.History.Sends.Protocol.safe
