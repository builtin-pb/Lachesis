import Kernels.MoeDispatch.Area.Words
import Kernels.MoeDispatch.Done.Word
import Kernels.MoeDispatch.Choice.Elected
import Kernels.MoeDispatch.Choice.Records
import Kernels.MoeDispatch.Send.Cover

/-! # The partial permutation allocated by a sequence of atomic increments

Even in a prefix, the counter value counts exactly the reservations so
far. Use the out-of-range value for an as yet unrepresented row. This
lets an in-range slot identify an actual increment without completeness.
-/

namespace Lachesis.Dispatch
open Front Exec Classical
variable {S : Launches} {C : Calls} {t : S.Thread} {H : History S C}
    {j r q z i k o : Nat} {e : H.E}

namespace History

noncomputable def count (H : History S C) (j r q : Nat) :=
  (adds H j r (At.sent q) .relaxed).card

noncomputable def slot (H : History S C) (j r q z : Nat) :=
  if h : ∃ e, Increment H j r (At.sent q) .relaxed e ∧ (H.X.ctaOf e).2 = z then
    ticket H j r (At.sent q) .relaxed h.choose
  else H.count j r q

theorem booked (lt : H.slot j r q z < H.count j r q) :
    ∃ e, Increment H j r (At.sent q) .relaxed e ∧ (H.X.ctaOf e).2 = z ∧
      ticket H j r (At.sent q) .relaxed e = H.slot j r q z := by
  rw [slot] at lt ⊢
  split
  next h => exact ⟨_,h.choose_spec.1,h.choose_spec.2,rfl⟩
  next h => rw [dite_eq_right h] at lt; exact (lt_irrefl _ lt).elim

end History

theorem History.own_block (H : History S C) {e : H.E} {x : Ev Location}
    (ev : H.X.ev e = .own t (t,i) k x) : (H.X.ctaOf e).2 = t.2.1.val := by
  rw [ctaOf_own ev,H.cta_location]

end Lachesis.Dispatch
