import Kernels.FA4SplitContext.MatrixProgressFinish
import Kernels.FA4SplitContext.MatrixProgressResting
import Kernels.FA4SplitContext.MatrixProgressReturns
import Kernels.FA4SplitContext.CopyProgressSupply
import Kernels.FA4SplitContext.CorrVerified
import Kernels.FA4SplitContext.StartAdjust
import Kernels.FA4SplitContext.W15Drain

/-! # No blocked lane in the forward launch

Close all non-scheduler lanes first. On inactive tickets the six loader
tests see their initial parity. With work, a returned KV slot lets the
loader supply its next generation. After the matrix warp has returned
every slot, the loader and the remaining consumers can exit, accounting
for all returns needed by the scheduler warp. -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Progress
open Front Flow
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {σ : Stall c S p f a} {t : S.Thread}

theorem other (C : Soft.Certified σ.H) (K : Corr.Fix.Certified σ.H)
    (W : W15.Returns σ.H) (supply : Supply σ)
    (rnd : σ.Round 1) (ht : t.1.val=1) (hw : t.2.2.val/32≠15) : σ.Finished t := by
  have bound := (limits σ.H ht).2
  by_cases relay_lane : t.2.2.val/32=13
  · exact relay C K rnd ht relay_lane W
  rcases lt_or_ge t.2.1.val (c.tickets c.batch) with live|high
  · obtain ⟨B,owner⟩ := Soft.live_block σ.H live
    obtain ⟨G,D,R⟩ := W15.inputs σ.frame (W15.election_stall σ)
    obtain ⟨l,_,⟨M⟩⟩ := reader σ.frame D G R ht owner
    have A : Bank σ t B := ⟨rnd,ht,owner,C,K,W⟩
    obtain ⟨returned,others⟩ := A.finish M supply
    rcases lt_or_ge t.2.2.val 416 with low|high
    · exact others t ht rfl low
    exact Loader.Progress.finish A σ.units M returned
      (fun u lane => others u lane.launch lane.cta (by have := lane.group;omega)) ht owner (by omega)
  rcases lt_or_ge t.2.2.val 416 with low|ge
  · exact unassigned C K rnd ht low high
  exact Rest.finish C K rnd ht (by omega) high

theorem forward (rnd : σ.Round 1) (ht : t.1.val=1) : σ.Finished t := by
  have E := W15.election_stall σ
  obtain ⟨G,D,R⟩ := W15.inputs σ.frame E
  have N := Tensor.Seat.numeric σ.frame
  have C := Soft.verified σ.frame D G R N σ.units (.inr σ.clean)
  have K := Corr.Fix.verified σ.frame D G R N σ.units (.inr σ.clean)
  have W := returns σ.frame D G R E C K
  have supply := Loader.Progress.supply rnd σ.units
  by_cases sched : t.2.2.val/32=15
  · exact W15.after_peers D G W rnd ht sched (adjusting rnd ht (by omega))
      (fun _ u hu _ hw => other C K W supply rnd hu hw)
  exact other C K W supply rnd ht sched

end Lachesis.FA4SplitContext.Tile.Matrix.Progress
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Progress.forward
