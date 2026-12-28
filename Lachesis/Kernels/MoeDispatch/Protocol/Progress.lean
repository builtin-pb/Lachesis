import Kernels.MoeDispatch.Protocol.Base
import Kernels.MoeDispatch.Finish.Dispatch
import Kernels.MoeDispatch.Combine.Progress
import Kernels.MoeDispatch.Exchange.CombineRound

/-! # Neither exchange can account for a stall

After the polls, a nonempty combine block has only the ballot and
one CTA barrier left to justify. Empty ranks have neither. -/

namespace Lachesis.Dispatch.History.Sends.Protocol
open Front Exec Exchange

variable {S : Launches} {C : Calls} {σ : Stall S C}
    {D : σ.H.Sends} {F : Flags σ.H} (P : D.Protocol F)
    {n : Nat} (ρ : σ.Round n) {route : Combine.Router}
include P ρ

theorem dispatch_stop (phase : n%6 = 1) : False := by
  obtain ⟨_,⟨A⟩⟩ := P.replay
  have views : Combines σ.H := Combine.Plans.exchange (A.plans P.ready)
  exact ρ.dispatch D (D.counters P.ready).election P.clock (D.signals P.ready)
    (views.side P.clock (D.announcements P.ready)) phase

theorem combine_stop (ans : Combine.Answers σ.H route) (phase : n%6 = 5) : False := by
  let A := ans.replay
  have fronts : σ.Fronts := by
    intro t hk
    have pa := A.aligned P.ready hk
    exact ⟨_,A.view t,_,pa,⟨(A.path t hk).toPrelude⟩,
      fun wait ev => σ.wait_seen (A.view t) Combine.checks.guard pa wait ev⟩
  apply ρ.combine phase ans
  intro t b i k y here hk wait ev
  exact ρ.combine_front fronts (D.side (D.counters P.ready).election P.clock (D.signals P.ready))
    P.clock (Combine.Plans.exchange (A.plans P.ready)) (D.announcements P.ready) here hk wait ev

end Lachesis.Dispatch.History.Sends.Protocol
#print axioms Lachesis.Dispatch.History.Sends.Protocol.dispatch_stop
#print axioms Lachesis.Dispatch.History.Sends.Protocol.combine_stop
