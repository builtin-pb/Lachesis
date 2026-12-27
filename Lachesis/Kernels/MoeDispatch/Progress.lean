import Kernels.MoeDispatch.Completion
import Kernels.MoeDispatch.Prepare.Progress
import Kernels.MoeDispatch.Protocol.Progress
import Kernels.MoeDispatch.Launch.Progress

/-! # No first unfinished group of eight launches

Earlier groups are complete on all ranks. Resident, locally waiting
threads cannot account for the stall. In each of the two exchanges
the winning sender can reach its posts independently of its polls. -/

namespace Lachesis.Dispatch
open Front
variable {S : Launches} {C : Calls}

theorem progress (hc : Hosted C S) (ha : S.Admits programs) : ¬S.prog.Hangs := by
  intro hang
  obtain ⟨σ⟩ := Stall.of_hangs hc ha hang
  have ready : σ.H.Ready := .inr fun _ _ p => σ.accepts p
  obtain ⟨D⟩ := ready.sends
  have answers := D.answers ready
  obtain ⟨F,P⟩ := D.protocol ready answers.replay
  obtain ⟨n,_,ρ⟩ := σ.round (σ.terminal (ready.exits D))
  exact (σ.local_progress ρ).elim (P.dispatch_stop ρ) (P.combine_stop ρ answers)

end Lachesis.Dispatch
#print axioms Lachesis.Dispatch.progress
