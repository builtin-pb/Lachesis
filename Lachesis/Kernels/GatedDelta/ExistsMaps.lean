import Kernels.GatedDelta.Setup
import Proofs.Kit.Value.Final

/-!
# The maps needed by a serial execution

A tensor copy in this kernel first reads a descriptor from the workspace.
For replay, the only condition on that read is the element width of the
map it would see now. A failed decode needs no condition.
-/

namespace Lachesis.GatedDelta
open Front

def MapWidths (k : KLaunch) (d : KDecoded) : Prop :=
  ∀ runs, (k.prog d).Runs runs → ∀ {E : Type} {X : Exec (ids (Thread k) Nat Nat Loc) E},
    (k.prog d).Executes runs X → X.Admitted →
    ∀ t s, Run (env k d t) (env k d t).start (runs t) s →
    ∀ g dw sw dst src sz mb cm group,
      (env k d t).code[s.pc]? = some (g, .cpBulk dw sw dst src sz mb cm group) →
      g.eval (env k d t) s = some true → (∀ x, sz ≠ .bytes x) →
    ∀ a, s.val (env k d t) (if sw = .sp .global then src else dst) = some a →
      (env k d t).tmap a = none →
    ∀ ls, (env k d t).bytes (.sp .global) 128 128 a = some ls →
    ∀ bits, Ends X ls bits →
    ∀ m, k.mapOf bits = some m →
    ∀ ax, m.axes.head? = some ax → ax.stride ≤ 16

end Lachesis.GatedDelta
