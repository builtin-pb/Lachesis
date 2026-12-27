import Kernels.MoeDispatch.Payload.Describe
import Kernels.MoeDispatch.Protocol.Base
import Kernels.MoeDispatch.Area.Input
import Kernels.MoeDispatch.Send.Cover

/-! # All writers of the two reusable areas

A live dispatch byte has exactly one writer of that kind per call.
A different call may use a different stride for the very same byte. -/

namespace Lachesis.Dispatch.History.Sends.Protocol
open Front Exec Exchange
variable {S : Launches} {C : Calls} {H : History S C} {D : H.Sends}
    {F : Flags H} {q b j r : Nat} {e f : H.E} (P : D.Protocol F)
include P

theorem rows : RowWrites F where
  input := by
    intro m z hm lo hi w wr ni hit
    have tag := Area.at_payload hm lo hi
    cases D.by_area P.ready tag wr ni hit with
    | @payload t i k fp v _ _ ev act =>
      refine ⟨t,i,k,fp,v,ev,?_⟩
      rcases act with ⟨hk,access⟩|other
      · have d := (D.counters P.ready).describe (D.ids P.ready) P.clock P.sent hk wr hit access
        exact .inl ⟨hk,(d.2.resolve_left (fun h => h.2 tag)).2⟩
      exact .inr other
  output := by
    intro m z hm lo hi w wr ni hit
    cases D.by_area P.ready (Area.at_returns hm lo) wr ni hit with
    | returns ev rank act => exact ⟨_,_,_,_,_,ev,rank,act⟩

theorem packet (tag : Area.atByte C.capacity q b = .payload)
    (wr : H.X.Writes e) (ni : ¬H.X.IsInit e) (hit : H.X.In e (byte q b))
    (phase : H.X.launchAt e/8%6=1) :
    D.Packet (H.X.launchAt e/48) (H.X.launchAt e%8) q b e := by
  obtain ⟨t,i,k,g⟩ := H.byte_event ni hit
  obtain ⟨x,ev⟩ := g.1
  rw [H.own_launch ev] at phase ⊢
  have d := (D.counters P.ready).describe (D.ids P.ready) P.clock P.sent phase wr hit (D.access phase g)
  exact (d.2.resolve_left (fun h => h.2 tag)).1

theorem single (tag : Area.atByte C.capacity q b = .payload)
    (wr : H.X.Writes e) (ni : ¬H.X.IsInit e) (hit : H.X.In e (byte q b))
    (wf : H.X.Writes f) (nf : ¬H.X.IsInit f) (hf : H.X.In f (byte q b))
    (same : H.X.launchAt e/8 = H.X.launchAt f/8) (phase : H.X.launchAt e/8%6=1) :
    e=f := by
  have a := P.packet tag wr ni hit phase
  have d := P.packet tag wf nf hf (by omega)
  rw [show H.X.launchAt f/48=H.X.launchAt e/48 by omega] at d
  obtain ⟨_,_,_,_,_,s⟩ := a
  obtain ⟨_,_,_,_,_,u⟩ := d
  exact s.same u (D.counters P.ready) (D.ids P.ready) (by omega) (by omega)

theorem footprint (hr : r < 8) (ni : ¬H.X.IsInit e)
    (launch : H.X.launchAt e = Dispatch.launch j 1 r) (wr : H.X.Writes e)
    (hit : H.X.In e (byte q b)) :
    q < 8 ∧ ((q = r ∧ ((4 ≤ b ∧ b < 40) ∨
        ∃ base ∈ [At.ranks, At.indices C.capacity], base ≤ b ∧ b < base + 32 * C.rows j r)) ∨
       (∃ base ∈ [At.dispatch r, At.received (C.before+j) r], base ≤ b ∧ b < base + 4) ∨
       ∃ p < 4, let start := At.array C.capacity (C.slots j) p + r * C.slots j * width p
                start ≤ b ∧ b < start + H.count j r q * width p) := by
  obtain ⟨t,i,k,g⟩ := H.byte_event ni hit
  obtain ⟨_,ev⟩ := g.1
  rw [H.own_launch ev] at launch
  unfold Dispatch.launch at launch
  have hk : t.1.val/8%6=1 := by omega
  have d := (D.counters P.ready).describe (D.ids P.ready) P.clock P.sent hk wr hit (D.access hk g)
  dsimp only at d
  rw [show t.1.val/48=j by omega,show t.1.val%8=r by omega] at d
  refine ⟨d.1,?_⟩
  rcases d.2 with ⟨h,_⟩|⟨⟨_,_,p,_,_,s⟩,_⟩
  · exact h.elim Or.inl (fun f => .inr (.inl f))
  exact .inr (.inr ⟨p,s.small,s.range⟩)

end Lachesis.Dispatch.History.Sends.Protocol
#print axioms Lachesis.Dispatch.History.Sends.Protocol.single
#print axioms Lachesis.Dispatch.History.Sends.Protocol.footprint
