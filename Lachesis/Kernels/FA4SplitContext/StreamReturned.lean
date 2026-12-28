import Kernels.FA4SplitContext.StreamInputs
import Kernels.FA4SplitContext.Application
import Kernels.FA4SplitContext.MapReady

/-! # The two handoffs and the numerical result in the same complete history -/
namespace Lachesis.FA4SplitContext
open Front
variable {S : Launches} {c : Call} {p f a : Launched} (H : History c S p f a)

theorem History.returned (full : S.prog.Executes H.runs H.X) (safe : S.prog.Safe)
    (access : Accesses c f.ℓ H.X c.count) (done : S.prog.Complete H.runs) :
    Output c f.ℓ H.X c.count := by
  have all : ∀ t, H.Present t := fun _ _ _ _ _ h => full.own_event h
  have F := Frame.whole all
  have U := H.units full
  obtain ⟨E,L⟩ := H.accepts_meetings full safe
  obtain ⟨G,D,R⟩ := W15.inputs F E
  obtain ⟨C,K⟩ := History.forward_traces F D G R U (.inl all) (.inl L)
  have supply := History.supplied F D R K
  have exits := History.forward_exits U all supply done
  have data : ForwardInputs H := History.forward_inputs F D G R U K all exits
  exact H.output full access supply done
    (History.partial_words F D G R U C K E all supply done data)

end Lachesis.FA4SplitContext
#print axioms Lachesis.FA4SplitContext.History.returned
