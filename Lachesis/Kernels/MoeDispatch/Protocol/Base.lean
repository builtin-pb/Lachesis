import Kernels.MoeDispatch.Area.Control
import Kernels.MoeDispatch.Combine.Aligned
import Kernels.MoeDispatch.Combine.Returns
import Kernels.MoeDispatch.Done.Election
import Kernels.MoeDispatch.Exchange.Traces
import Kernels.MoeDispatch.Finish.Delivery

/-! # The two flag handovers and the phase clock

The same two alternating exchanges govern both admitted prefixes
and complete histories. Extract them once from the local paths,
without assuming that any individual call has finished. -/

namespace Lachesis.Dispatch.History.Sends
open Front Exec Exchange

variable {S : Launches} {C : Calls} {H : History S C} {route : Combine.Router}

structure Protocol (D : H.Sends) (F : Flags H) : Prop where
  ready : H.Ready
  replay : ∃ route, Nonempty (Combine.Replay H route)
  fences : Fences F
  sent : ∀ j s r, F.sent (2*j) s r = D.Sent j s r
  combine : ∀ j s r, F.sent (2*j+1) s r = Announced H j s r
  poll : ∀ j s r, F.poll (2*j+1) s r = Awaited H j s r
  afterBar : Combine.AfterBar F

theorem protocol (D : H.Sends) (R : H.Ready) (A : Combine.Replay H route) :
    ∃ F : Flags H, D.Protocol F := by
  have p : Prepares H := prepares (H:=H) (R.plans (by decide) (by decide))
  let K := Updates.clock (updates_of_paths p (R.plans (by decide) (by decide))) (D.ticks R)
  let send := D.side (D.counters R).election K (D.signals R)
  have views : Combines H := Combine.Plans.exchange (A.plans R)
  let back := views.side K (D.announcements R)
  refine ⟨Side.both send back,R,⟨route,⟨A⟩⟩,?_,?_,?_,?_,?_⟩
  · exact Side.fences send back (fun h => released h) (fun h => views.aliased h)
  · intro j s r; rw [Side.d_sent]; rfl
  · intro j s r; rw [Side.c_sent]; rfl
  · intro j s r; rw [Side.c_poll]; rfl
  exact fun hs hr idx ev lt ordinary =>
    views.heard K (D.announcements R) send hs hr idx ev lt ordinary

namespace Protocol
variable {D : H.Sends} {F : Flags H} (P : D.Protocol F)

include P in
theorem prep : Prepares H := prepares (P.ready.plans (by decide) (by decide))

include P in
theorem updates : Updates H := updates_of_paths P.prep (P.ready.plans (by decide) (by decide))

def clock : Clock H := Updates.clock P.updates (D.ticks P.ready)

end Protocol
end Lachesis.Dispatch.History.Sends
#print axioms Lachesis.Dispatch.History.Sends.protocol
