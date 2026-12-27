import Kernels.MoeDispatch.Launch.Access
import Kernels.MoeDispatch.Exchange.Handoff

/-! # Two global write classifications for reusing the row arrays

The payload interval is fixed by capacity, though its partition changes
with each call's stride. Only dispatch and sanitize store here. A write
in the return area can only be the local expert or its staging copy.
-/

namespace Lachesis.Dispatch
open Front Exec Exchange

variable {S : Launches} {C : Calls} {H : History S C}

structure RowWrites (F : Exchange.Flags H) : Prop where
  input : ∀ {q z}, q < 8 → At.payload C.capacity ≤ z → z < At.array C.capacity C.capacity 4 →
    ∀ ⦃w⦄, H.X.Writes w → ¬H.X.IsInit w → H.X.In w (byte q z) →
    ∃ t : S.Thread, ∃ i k fp v, H.X.ev w = .own t (t,i) k (.acc ⟨fp,.write .weak v⟩) ∧
      ((t.1.val/8%6 = 1 ∧ Published F (t.1.val/48) (t.1.val%8) q w) ∨
       (t.1.val/8%6 = 2 ∧ t.1.val%8 = q ∧ Sanitize.Access H t i k w))
  output : ∀ {q z}, q < 8 → At.contributions C.capacity ≤ z → z < At.size C.capacity →
    ∀ ⦃w⦄, H.X.Writes w → ¬H.X.IsInit w → H.X.In w (byte q z) →
    ∃ t : S.Thread, ∃ i k fp v, H.X.ev w = .own t (t,i) k (.acc ⟨fp,.write .weak v⟩) ∧ t.1.val%8 = q ∧
      ((t.1.val/8%6 = 3 ∧ Expert.Access H t i k w) ∨
       (t.1.val/8%6 = 4 ∧ Stage.Access H t i k w))

end Lachesis.Dispatch
