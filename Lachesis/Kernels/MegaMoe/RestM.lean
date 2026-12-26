import Kernels.MegaMoe.RestS
import Kernels.MegaMoe.RestF
import Kernels.MegaMoe.RestT
import Kernels.MegaMoe.RestN

/-! # What a run leaves behind it -/

namespace Lachesis.MegaMoe
open Front Exec World

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

/-- **What a run that ends leaves behind it**, but for the layer's own numbers: every row is in the pool, the output is full, and the buffer's words are as the next launch needs them. That what is written is numbers rests on the parts of memory being safe. -/
theorem World.remains (hx : (k.prog d).Executes W.runs W.H) (hc : (k.prog d).Complete W.runs) (R : Rooms W) : Remains W := by
  have E := W.ended hx hc
  refine ⟨fun x h1 h2 => E.taken hx hc h1 h2, fun j hj => E.full hj, fun {w l} hw hl ⟨j, h⟩ hi => ?_, E.words, fun o h1 h2 => ?_, fun w l hw hi hl hs => W.only_two hx hw hi hl hs⟩
  · obtain ⟨⟨-, hF, -⟩, -⟩ := MegaMoe.whole (told_all_right W) hx R
    rcases h with rfl | rfl <;> exact written_num hF hw hl hi
  · by_cases h : 128 ≤ o ∧ o < 136
    · exact E.last_word h.1 h.2
    · exact E.zeros h1 (by omega) h2
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.remains
