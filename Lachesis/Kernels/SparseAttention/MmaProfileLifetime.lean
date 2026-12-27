import Kernels.SparseAttention.Execution

/-! # The two outer operations on a Tensor Memory cell

The grant precedes every other use of a cell, the return follows
every other use. Neither is required to exist in a partial execution. -/

namespace Lachesis.SparseAttention.Memory
open Front

variable {k : KLaunch} {d : KDecoded} {E : Type}

def Outer (X : Exec (ids (Thread k) Nat Nat Loc) E) (l : Loc) (x : E) : Prop :=
  (∀ y, X.IsMemOp y → X.In y l → ¬X.IsInit y → y ≠ x → X.Cause x y) ∨
  (∀ y, X.IsMemOp y → X.In y l → ¬X.IsInit y → y ≠ x → X.Cause y x)

def Lifetime (H : History k d) : Prop :=
  ∀ {c r z : Nat} {x : H.E}, H.X.IsMemOp x → H.X.In x (.cell c r z) →
    ¬H.X.IsInit x → H.X.issueOf x = none → Outer H.X (.cell c r z) x

end Lachesis.SparseAttention.Memory
