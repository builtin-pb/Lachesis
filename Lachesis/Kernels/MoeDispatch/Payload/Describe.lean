import Kernels.MoeDispatch.Payload.Slice
import Kernels.MoeDispatch.Payload.Choice
import Kernels.MoeDispatch.Payload.Handoff
import Kernels.MoeDispatch.Exchange.Forwarded
import Kernels.MoeDispatch.Area.Dispatch

/-! # Footprint of dispatch

The flag, count, resettable counters and two map arrays exhaust
the control writes. In the payload interval every store has a booked
slot and is gathered to the release for its actual destination. -/

namespace Lachesis.Dispatch
open Front Exec Exchange
variable {S : Launches} {C : Calls} {H : History S C}

def ControlWrite (C : Calls) (j r q b : Nat) :=
  (q=r ∧ ((4 ≤ b ∧ b < 40) ∨
    ∃ base ∈ [At.ranks,At.indices C.capacity], base ≤ b ∧ b < base + 32*C.rows j r)) ∨
  ∃ base ∈ [At.dispatch r,At.received (C.before+j) r], base ≤ b ∧ b < base+4

namespace History.Sends
open Send
variable {D : H.Sends} {F : Flags H} {t : S.Thread} {e : H.E} {i k q b : Nat}
    (B : D.Counter) (ids : H.IDReads) (K : Exchange.Clock H)
    (sent : ∀ j s r, F.sent (2*j) s r = D.Sent j s r)
    (hk : t.1.val/8%6=1) (wr : H.X.Writes e) (hit : H.X.In e (byte q b))

include K wr hit in
private theorem control (act : Finish.Access H t (D.plan t hk).triggerAt
    (C.rows (t.1.val/48) (t.1.val%8)) (D.plan t hk).last i k e) :
    q < 8 ∧ ControlWrite C (t.1.val/48) (t.1.val%8) q b ∧
    Area.atByte C.capacity q b ≠ .payload := by
  have hr : t.1.val%8 < 8 := by omega
  cases act with
  | done _ _ _ _ ev =>
    obtain ⟨rfl,s,hs,rfl⟩ := H.at_buffer ev hr hit
    refine ⟨hr,.inl ⟨rfl,.inl ?_⟩,by rw [Area.at_done hr hs]; decide⟩
    unfold At.done; omega
  | received lane yes pos stage ev =>
    subst i k
    have copy : Copy D (t.1.val/48) (t.1.val%8) t.2.2.val e :=
      ⟨t,hk,by unfold Dispatch.launch; omega,rfl,yes,_,ev⟩
    obtain ⟨_,_,_,_,hv,_⟩ := copy.store K hr lane
    obtain ⟨rfl,s,hs,rfl⟩ := H.at_buffer hv lane hit
    exact ⟨lane,.inr ⟨_,.tail _ (.head _),by omega⟩,by rw [Area.at_count lane hr hs]; decide⟩
  | signal lane _ _ _ ev =>
    obtain ⟨rfl,s,hs,rfl⟩ := H.at_buffer ev lane hit
    exact ⟨lane,.inr ⟨_,.head _,by omega⟩,by rw [Area.at_dispatch lane hr hs]; decide⟩
  | _ => rename_i ev; simp [Writes,acc?,ev,Op.writes] at wr

include B ids K sent wr hit
theorem Counter.describe (act : D.Access t hk i k e) :
    let j := t.1.val/48
    let r := t.1.val%8
    q < 8 ∧ ((ControlWrite C j r q b ∧ Area.atByte C.capacity q b ≠ .payload) ∨
      D.Packet j r q b e ∧ Exchange.Published F j r q e) := by
  have hr : t.1.val%8 < 8 := by omega
  have cap := H.contract.valid.step _ (H.contract.bound t.1)
  cases act with
  | id _ _ _ ev | source _ _ _ _ _ _ ev => simp [Writes,acc?,ev,Op.writes] at wr
  | add _ _ won _ _ ev =>
    obtain ⟨rfl,y,hy,rfl⟩ := H.at_buffer ev hr hit
    have hq := rank_lt won.1
    refine ⟨hr,.inl ⟨.inl ⟨rfl,.inl ?_⟩,by rw [Area.at_sent hr hq hy]; decide⟩⟩
    unfold At.sent; omega
  | @map o v live lane which stage ev =>
    obtain ⟨rfl,y,hy,rfl⟩ := H.at_buffer ev hr hit
    have base := which.imp And.left And.left
    have row := (H.kernel_dims t hk).1
    have bound := (cap.2.2.1 _ hr).trans cap.2.1
    have under : t.2.1.val < C.capacity := by omega
    refine ⟨hr,.inl ⟨.inl ⟨rfl,.inr ⟨o,?_,by omega⟩⟩,
      by rw [Area.at_map hr base under lane hy]; decide⟩⟩
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using base
  | finish last =>
    obtain ⟨small,h⟩ := control K hk wr hit last
    exact ⟨small,.inl h⟩
  | @send w hw d v s m y live same blk lane hd hv hs pos go peer hq ticket hy stage ev =>
    subst i k
    have target := (H.at_buffer ev hq hit).1
    subst q
    have lt := (D.plan t hk).after_gate (d:=d) (k:=v) (a:=w.2.2.val)
    have before := (D.plan t hk).before_sent hd hv lane go
    refine ⟨hq,.inr ⟨?_,B.published sent live (lt.trans (Nat.lt_add_of_pos_right (by decide))) before ev⟩⟩
    obtain ⟨f,read⟩ := D.loaded (ht:=hk) live hd hv lane ev (by omega)
    have target := B.destination ids live hd lane read same blk hw
    obtain ⟨own,book,small⟩ := target.2 go
    rw [← peer] at own book small
    have row := (H.kernel_dims t hk).1
    refine ⟨t,hk,d,v,w.2.2.val,by unfold Dispatch.launch; omega,by omega,hd,lane,hv,
      target.1.mp go,own,small,?_⟩
    have record := (D.plan t hk).store_record live hd hv lane go
    have here := (D.place live hd hv lane read same blk rfl hw go).2.2
    rw [← peer,← ticket] at here
    rw [← ticket.trans book]
    exact Writer.of_hit hq (D.aligned t hk) (record.trans here) hs ev hit

end History.Sends
end Lachesis.Dispatch
#print axioms Lachesis.Dispatch.History.Sends.Counter.describe
