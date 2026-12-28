import Kernels.FA4Backward.Main.ReductionRF
import Kernels.FA4Backward.Main.ComputeValueReceived
import Kernels.FA4Backward.Main.ComputeValueDelivered

/-! # The three gradients' read-from edges, from the terminal tensor read
through the four-byte spill to the elected bulk read -/

namespace Lachesis.Backward.Main.Reduction
open Front Setup Exec
open Compute.Logged (slot)

set_option maxRecDepth 12000
set_option maxHeartbeats 720000

variable {S : Launches} {D : Setup S} {H : History S} {pos : S.Thread → Nat → Nat}

theorem strip_edges (path : Load.Evidence D H pos) (traffic : Load.Traffic D H pos)
    (hc : S.prog.Complete H.runs) (once : Once D H)
    (other : ∀ {u : S.Thread} {y : Cell} {l i n : Nat}, Active D u → y.Valid D.c → Backward.writer D.c y l = block u →
      Times D H u y l i n → ResultBorder D H u y l i) :
    StripEdges D H path.runs := by
  intro t y l p a k n u o r strip run issue read j hj hy _ owner addr
    s i b e f g v z hs cta times own load store
  constructor
  · by_cases hx : y.x = .q
    · exact Reduce.Shared.query_rf path hc once hx strip run issue read hj hy addr cta times store
    exact Load.key_rf path traffic hc once hx strip run issue read hj hy addr times store
  intro valid
  have home := owner.trans cta.symm
  rw [← owner] at load
  exact terminal path.pulse path.runs hc hs valid home times own load (other hs valid home times)

end Lachesis.Backward.Main.Reduction
#print axioms Lachesis.Backward.Main.Reduction.strip_edges
