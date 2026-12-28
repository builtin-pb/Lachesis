import Kernels.FA4SplitContext.StreamStopRows
import Kernels.FA4SplitContext.StreamStopAux
import Kernels.FA4SplitContext.StreamAccess
import Kernels.FA4SplitContext.Resident
import Kernels.FA4SplitContext.PrepareHealth
import Kernels.FA4SplitContext.PrepareHalt
import Kernels.FA4SplitContext.MatrixProgressForward
import Kernels.FA4SplitContext.CombineCertificate
import Kernels.FA4SplitContext.CombineHalt

/-! # No stall in the three launches

A stopped thread whose issued records are all present has executed its
exit. Thus a stall would give a first launch with a pending wait. Its
earlier launches have finished and the progress argument for this launch
rules out that wait. -/

namespace Lachesis.FA4SplitContext.Stall
open Front Flow
variable {c : Call} {S : Launches} {p f a : Launched} (σ : Stall c S p f a)

private theorem terminal_supply : σ.Terminal ∧ Combine.Supply σ.H := by
  obtain ⟨G,D,R⟩ := W15.inputs σ.frame (W15.election_stall σ)
  have N := Tile.Matrix.Tensor.Seat.numeric σ.frame
  have K := Corr.Fix.verified σ.frame D G R N σ.units (.inr σ.clean)
  have supply := History.supplied σ.frame D R K
  refine ⟨?_,supply⟩
  intro t pres z run stuck
  rcases σ.H.three t with ht|ht|ht
  · exact Prepare.terminal σ ht pres run stuck
  · have bound := (Tile.limits σ.H ht).2
    rcases lt_or_ge t.2.2.val 256 with soft|high
    · have C := Soft.verified σ.frame D G R N σ.units (.inr σ.clean)
      exact stop_soft C ht soft pres run stuck
    by_cases fixup : t.2.2.val/128=2
    · exact stop_correction K ht fixup pres run stuck
    by_cases matrix : t.2.2.val/32=12
    · exact stop_matrix D G R ht matrix pres run stuck
    by_cases relay : t.2.2.val/32=13
    · exact stop_relay D G ht relay pres run stuck
    by_cases loader : t.2.2.val/32=14
    · exact stop_loader D G R ht loader pres run stuck
    exact W15.terminal ht (by omega) σ D G pres run stuck
  exact Combine.terminal σ supply σ.units ht pres run stuck

theorem terminal : σ.Terminal := σ.terminal_supply.1

include σ in
theorem impossible : False := by
  obtain ⟨term,supply⟩ := σ.terminal_supply
  obtain ⟨k,lt,rnd⟩ := σ.round term
  interval_cases k
  · exact Prepare.no_stall rnd
  · obtain ⟨t,ht,b,wait⟩ := rnd.pending
    exact σ.waiting wait (Tile.Matrix.Progress.forward rnd ht)
  exact Combine.no_stall supply σ.units rnd

end Lachesis.FA4SplitContext.Stall

#print axioms Lachesis.FA4SplitContext.Stall.terminal
#print axioms Lachesis.FA4SplitContext.Stall.impossible
