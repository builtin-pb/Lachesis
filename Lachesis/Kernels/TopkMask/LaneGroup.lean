import Kernels.TopkMask.RadixSchedule
import Kernels.TopkMask.RangePrior

/-! # The global counter for one group of three blocks

The protocol identifies the increments, the previous poll of each
increment after the first round, and the ticket tested before a reset.
The ticket test is stated for an arbitrary coherent prefix of marks.
This avoids assuming an ordering between the reset and other blocks.
-/

namespace Lachesis.TopkMask.History
open Front Exec
variable {S : Launches}

structure Group (H : History S) (κ : Fin S.launches.length)
    (raw word : List (Option Nat × Loc)) (A : Finset H.E) (phase cta : H.E → Nat)
    (N : Nat) : Prop where
  ready : ∀ j < κ.val, Ready H.X j
  length : word.length = 4
  loc : ∀ l ∈ word, ∃ b < 2^20, l = (none,.heap 0 b)
  small : 3 * N ≤ 318
  mark : ∀ a ∈ A, H.X.fp a = word ∧ ∃ t : S.Thread, t.1 = κ ∧ ∃ ret, H.Mark raw a t ret
  tag : ∀ a ∈ A, phase a < N ∧ cta a < 3
  once : ∀ a ∈ A, ∀ b ∈ A, phase a = phase b → cta a = cta b → a = b
  reset : ∀ w l, Store H.X κ.val w l → l ∈ word → w ∉ A →
    (∃ t : S.Thread, t.1 = κ ∧ ∃ q i, H.X.ev w =
      .own t q i (.acc ⟨raw,.write (.strong .release .gpu) 0⟩)) ∧
    ∃ a ∈ A, H.X.Cause a w ∧
      ∀ B ⊆ A, Counter H.X word B → a ∈ B → H.X.rv a = .num (3*N-1)
  prev : ∀ a ∈ A, phase a ≠ 0 →
    ∃ r, H.Polls κ raw word (phase a - 1) r ∧ H.X.po r a

end Lachesis.TopkMask.History
