import Kernels.MegaMoeEightGpus.DataBetween
import Kernels.MegaMoeEightGpus.DataSown
import Kernels.MegaMoeEightGpus.ProdI

/-! # The steps from a row to its results, and how they join -/

namespace Lachesis.MegaMoeEightGpus
open Front Exec World

variable {k : Job} {C : Calls} {W : World k C} {own : Bool} {p q x c : Nat}

/-- What the row's work takes as its numbers and scales lies where its field has them. -/
theorem row_lies (F : Finished W) (A : Sits W own p q x c) :
    (∀ i < 7168, W.Lies (buf k ((fieldOf own).row + 7168 * p + i)) ((workOf k C q x c).row i)) ∧ ∀ i < 224, W.Lies (buf k ((fieldOf own).scaleAt (fieldOf own).scale p i)) ((workOf k C q x c).rowScale i) := by
  cases own with
  | true =>
    obtain ⟨rfl, rfl, rfl, hx⟩ : q = k.r ∧ p = x ∧ c = 6 ∧ x < k.rows := A
    have hr : k.rows ≤ 2048 := by have := W.set.host.rows; omega
    refine ⟨fun i hi => .inr ⟨7168 * p + i, by unfold At.sharedInner At.token; omega, ?_, rfl⟩, fun i hi => .inr ⟨At.sharedScale - At.token + 4 * (138240 * (i / 4) + 256 * (p / 192) + turn (p % 192)) + i % 4, ?_, ?_, rfl⟩⟩
    · congr 1; change At.token + 7168 * p + i = _; omega
    · have := turn_low' (Nat.mod_lt p (by decide : 0 < 192)); unfold At.sharedScale At.sharedInner At.token; omega
    · congr 1; change At.sharedScale + (4 * (138240 * (i / 4) + (256 * (p / 192) + turn (p % 192))) + i % 4) = _; unfold At.sharedScale At.token; omega
  | false =>
    obtain ⟨h1, h2⟩ := seeded_there F A
    obtain ⟨_, _, -, -, -, -, -, -, hc⟩ : ∃ (u : Thread k) (i : Nat), _ := A
    have hw : workOf k C q x c = routed k.S k.j q x c (C.expert k.j q x c) := by unfold workOf; rw [ite_eq_right (by omega)]
    rw [hw]
    exact ⟨fun i hi => .inl (h1 i hi), fun i hi => .inl (h2 i hi)⟩

/-- **Among the results stands what a row's work gives**, wherever the row stood. -/
theorem seat_numbers (F : Finished W) (A : Sits W own p q x c) :
    ∃ out, (workOf k C q x c).Gives out ∧ ∀ h < 7168, ∀ v, out h = some v → ∃ a < 2 ^ 16, Narrow v a ∧ ∀ b < 2, W.Wrote (bufOf q (resultAt c x (2 * h + b))) (a / 256 ^ b % 256) := by
  classical
  obtain ⟨h1, h2⟩ := row_lies F A
  obtain ⟨mid, M, ok⟩ := Num.mid_numbers F A (first_shown F A h1 h2)
  refine ⟨fun h => if ∀ h' < 6144, ((workOf k C q x c).firstSum h').isSome then (workOf k C q x c).secondSum mid h else none, ⟨mid, ok, fun h => ?_⟩, fun h hh v hv => ?_⟩
  · congr
  · dsimp only at hv
    split at hv
    · exact Num.sum_numbers F A (second_shown F A M) h hh v hv
    · cases hv
end Lachesis.MegaMoeEightGpus
