import Kernels.MoeDispatch.Maps.Store

/-! # The final pair for each lane of each live token -/

namespace Lachesis.Dispatch.History.Sends
open Front Exec Combine
variable {S : Launches} {C : Calls} {H : History S C} {j r z u : Nat}
    (D : H.Sends) (R : H.Ready)
include D R

theorem maps (hj : j < C.count) (hr : r < 8) (hz : z < C.rows j r) (hu : u < 8)
    (exits : ∀ t : S.Thread, t.1.val = Dispatch.launch j 1 r → ∃ q k e, H.X.ev e = .own t q k .exit) :
    let off := 32*z+4*u
    let pair := fun q s => word H.X (Dispatch.launch j 1 r) r (At.ranks+off) q ∧
      word H.X (Dispatch.launch j 1 r) r (At.indices C.capacity+off) s
    (Dispatch.first C j r z u → ∃ q, owner C j r z u = some q ∧ pair q (H.slot j r q z)) ∧
      (¬Dispatch.first C j r z u → pair (2^32-1) (2^32-1)) := by
  have a := D.map_word R hj hr hz hu (o:=At.ranks) (.inl rfl) exits
  have b := D.map_word R hj hr hz hu (o:=At.indices C.capacity) (.inr rfl) exits
  have eq := (D.counters R).matches_route (D.ids R) hj hr exits hz u hu
  simp only [field,H.contract.valid.different,↓reduceIte,Routes.rank,Routes.ticket,hu,eq] at a b
  constructor
  · intro yes
    obtain ⟨q,own⟩ := Option.isSome_iff_exists.mp yes.1
    refine ⟨q,own,?_⟩
    simpa [yes,own] using And.intro a b
  intro no
  simpa [no,invalid] using And.intro a b

end Lachesis.Dispatch.History.Sends
#print axioms Lachesis.Dispatch.History.Sends.maps
