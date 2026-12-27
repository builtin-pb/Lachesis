import Kernels.DeepSeekRouter.Claim
import Kernels.DeepSeekRouter.Consequences

namespace Lachesis.Router
open Front

/-- All issued executions stay inside the output buffers. At completion the
maps, weights, padding, counts and both cuts agree on the very same routes.
The kernel rounds each FP32 bias to BF16 before adding it. With spacing
1/32 in [4,8), the 23 distinct corrections in layer 3 collapse to two.
Margin charges the actual rounding loss to D. See Spec.lean for the rule. -/
theorem results (g : Gate) : ∀ ds,
    (texts g).mapM (decodeKernelText · (dependent := true)) = .ok ds →
    ∀ S : Launches, Contract g S ds → S.Admits ds →
    ∀ runs, S.prog.Issued runs → ∀ (E : Type) (X : Exec _ E), S.prog.Executes runs X → X.Admitted →
    ∀ a b, S.launches = [a, b] →
      Confined a.ℓ X g (capacity a.ℓ) ∧
      (S.prog.Complete runs → ∃ ids weight place back, Routing a.ℓ ids X g weight place back) := by
  intro ds dec S call admits runs issued E X full ok a b grids
  rw [decoded g] at dec
  cases dec
  obtain ⟨a',b',grids',programs',args⟩ := call
  obtain ⟨rfl,rfl⟩ : a' = a ∧ b' = b := by simpa using grids'.symm.trans grids
  exact (History.of args grids programs' admits issued full ok).consequences full

end Lachesis.Router

#print axioms Lachesis.Router.results
