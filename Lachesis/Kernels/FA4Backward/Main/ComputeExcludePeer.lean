import Kernels.FA4Backward.Main.Basic
import Kernels.FA4Backward.Main.MoreAvoid
import Kernels.FA4Backward.Main.ComputePeer

/-! # The dS transfer across the CTA pair

All three footprints of this transaction are in shared memory. The
source uses the issuer's CTA. Both destination and completion select
the opposite CTA. -/

namespace Lachesis.Backward.Main.Compute
open Front Setup Script Handle

variable {S : Launches} {D : Setup S} {t : S.Thread}

theorem copy_outside : Outside t (copy t) := by
  rintro m r ⟨⟨u,rfl⟩,_⟩
  unfold copyRecord
  have low : 292 ≤ landing t := by unfold landing; omega
  exact tile_avoid (shared_outside (by decide)) (shared_outside (.inr low))
    (shared_outside (by decide)) (by simp)

theorem a2743_basic : ∀ a ∈ a2743 t, Basic D t a := by
  unfold a2743
  exact cons_basic Basic.fence (cons_basic (Basic.signal (by decide))
    (cons_basic (Basic.signal (by decide)) (one_basic Basic.peer)))

theorem a2740_basic : ∀ a ∈ a2740 t, Basic D t a :=
  gate_basic a2743_basic

end Lachesis.Backward.Main.Compute
#print axioms Lachesis.Backward.Main.Compute.copy_outside
