import Kernels.FA4Backward.Main.ComputeValueAcrossRead
import Kernels.FA4Backward.Main.ComputeValueCarries
import Kernels.FA4Backward.Main.ComputeValueFactorBorder
import Kernels.FA4Backward.Main.ComputeValueResultBorder
import Kernels.FA4Backward.Main.LoadReadCover
import Kernels.FA4Backward.Main.ReductionEdges
import Kernels.FA4Backward.Main.Once
import Kernels.FA4Backward.Integrate

/-! # Main arithmetic with shared witnesses for every rounded factor

The logged compute path supplies both the statistic operands and the
positions of the dS spills. Its two tensor handoffs use the same table
of rounded factors as the peer exchange. The witnesses for the bulk
readers can therefore be chosen after that table has been fixed. -/

namespace Lachesis.Backward.Main
open Front Setup

set_option maxHeartbeats 1600000
set_option maxRecDepth 18000

variable {S : Launches} {D : Setup S} {H : History S} {pos : S.Thread → Nat → Nat}

theorem computed (path : Load.Evidence D H pos) (hc : S.prog.Complete H.runs)
    (traffic : Load.Traffic D H pos) (clock : Exchange.Timeline D H pos)
    (moves : Exchange.Transfers D H pos) (cf : Confined D.c D.A.ℓ H.X)
    (origin : Compute.StatOrigin D H) : Computation D H := by
  obtain ⟨C,positions,ready⟩ := Load.prepared traffic path hc cf origin
  have placed : ∀ p, C.Placed p := fun p => (ready p).1
  obtain ⟨score,grad⟩ := Compute.Logged.edges path path.runs hc (traffic.writers path.runs)
    placed (Tensor.carries path hc) (Compute.Logged.scoreBorder path hc placed)
    (Compute.Logged.packedBorder path hc placed)
    (Compute.Logged.across path hc clock moves positions)
  have strips := Reduction.strip_edges path traffic hc (Reduction.unique D (.inl path.runs))
    (Reduction.resultBorder path hc)
  exact ⟨C.R,fun p => score.sources hc cf p (ready p).2,
    fun T stored => strips.delivered hc cf grad (T:=T) stored⟩

end Lachesis.Backward.Main
#print axioms Lachesis.Backward.Main.computed
