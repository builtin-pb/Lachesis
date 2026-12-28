import Kernels.FA4Backward.Main.Basic
import Kernels.FA4Backward.Main.MoreAvoid
import Kernels.FA4Backward.Main.ComputeStats

/-! # Shared statistics reads after the handle -/

namespace Lachesis.Backward.Main.Compute.Stats
open Front Setup Handle

variable {S : Launches} {D : Setup S} {t : S.Thread} {dot : Bool} {g j : Nat}

theorem action_outside : Outside t (action t dot g j) := by
  refine readVec_outside ?_
  intro fp hfp
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hfp
  have low : 292 ≤ start dot := by cases dot <;> decide
  exact shared_outside (.inr (by unfold loc; omega))

theorem actions_basic : ∀ a ∈ actions t dot g, Basic D t a := by
  intro a ha
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
  exact Basic.stats

end Lachesis.Backward.Main.Compute.Stats
#print axioms Lachesis.Backward.Main.Compute.Stats.actions_basic
