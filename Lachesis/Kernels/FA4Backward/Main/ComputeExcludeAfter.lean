import Kernels.FA4Backward.Main.ComputeExclude
import Kernels.FA4Backward.Main.ComputeExcludePeer
import Kernels.FA4Backward.Main.ComputeAfter

/-! # Last transfer of each compute iteration -/

namespace Lachesis.Backward.Main.Compute
open Front Setup Script Handle

variable {S : Launches} {D : Setup S} {t : S.Thread}

theorem a2697_basic : ∀ a ∈ a2697 t, Basic D t a :=
  cons_basic Basic.tcWait (cons_basic Basic.fence (cons_basic Basic.warpBarrier
    (cons_basic Basic.fence (one_basic Basic.fence))))

theorem a2735_basic : ∀ a ∈ a2735 t, Basic D t a := by
  unfold a2735
  exact append_basic (one_basic joined_basic)
    (releaseRow_basic (by decide))

end Lachesis.Backward.Main.Compute
#print axioms Lachesis.Backward.Main.Compute.a2735_basic
