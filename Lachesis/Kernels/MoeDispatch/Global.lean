import Kernels.MoeDispatch.Boundary
import Kernels.MoeDispatch.Launch.Address

/-! # Projecting a thread path onto global memory

Classify an event by the line in its thread that issued it. Retain the
allocation index until applying the launch memory map. -/

namespace Lachesis.Dispatch.History
open Front Exec

variable {S : Launches} {C : Calls} (H : History S C)

def Global (t : S.Thread) (i k : Nat) (e : H.E) : Prop :=
  (∃ x, H.X.ev e = .own t (t,i) k x) ∧
    ∃ l, H.X.In e l ∧ H.X.space l = .global

def Covers (stage : Nat) (kind : S.Thread → Nat → Nat → H.E → Prop) : Prop :=
  ∀ {t : S.Thread} {i k e}, t.1.val/8%6 = stage → H.Global t i k e → kind t i k e

end Lachesis.Dispatch.History
