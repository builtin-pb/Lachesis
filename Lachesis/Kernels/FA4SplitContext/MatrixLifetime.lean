import Kernels.FA4SplitContext.MatrixWalk
import Proofs.Kit.Matrix.Handoff

/-! # The two synchronous cell accesses bound all unit accesses in a CTA -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Tensor
open Front Flow Exec
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}

def Lifetime (H : History c S p f a) : Prop :=
  ∀ {x row col : Nat} {w : H.E} {t : S.Thread} {q k y},
    H.X.ev w = .own t q k y → H.X.In w (some 1,.cell x row col) →
    ((∃ b v, y = .acc ⟨cells x 0 512,.rmw .weak (.alloc b 16) none v⟩) ∧
      ∀ {e d : H.E} {op}, H.X.ev e = .unit d op →
        H.X.In e (some 1,.cell x row col) → H.X.BaseCause w e) ∨
    ((∃ v, y = .acc ⟨cells x 0 512,.rmw .weak (.dealloc 0 0 16) none v⟩) ∧
      ∀ {e d : H.E} {op}, H.X.ev e = .unit d op →
        H.X.In e (some 1,.cell x row col) → H.X.BaseCause e w)

end Lachesis.FA4SplitContext.Tile.Matrix.Tensor
