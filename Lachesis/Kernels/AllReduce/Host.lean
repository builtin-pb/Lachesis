import Kernels.AllReduce.Exist.Host
import Kernels.AllReduce.History
import Proofs.Kit.Launches

/-! # Reading a launch by its index

The rank and call are fixed even when a rank takes the early start. These facts hold of the whole list of launches, whether a given thread has started yet or not. -/

namespace Lachesis.AllReduce
open Front

namespace History
variable {S : Launches} {C : Calls} (H : History S C) (κ : Fin S.launches.length)
include H

theorem admits : S.launches[κ].ℓ.Admits S.launches[κ].d :=
  (H.accepts.2.1 _ (List.getElem_mem κ.isLt)).2.1

theorem immediate : (S.launches[κ].prereqs.isEmpty && S.launches[κ].inFlight.isEmpty) = true ↔ κ.val < 8 := by
  rw [Bool.and_eq_true, List.isEmpty_iff, List.isEmpty_iff]
  have o := (H.contract.call κ).order
  constructor
  · rintro ⟨h, g⟩
    by_contra! hn
    have := (o (κ.val - 8)).mpr (by omega)
    rw [h, g] at this
    simp at this
  · intro h
    constructor
    · apply List.eq_nil_iff_forall_not_mem.mpr
      intro p hp
      have := (o p).mp (.inl hp)
      omega
    · apply List.eq_nil_iff_forall_not_mem.mpr
      intro p hp
      have := (o p).mp (.inr hp)
      omega

end History
end Lachesis.AllReduce
