import Kernels.MegaMoeEightGpus.DataSay

/-! # What a rank stores among the results of the rows that its experts worked on -/

namespace Lachesis.MegaMoeEightGpus
open Front Exec World

variable {k : Job} {C : Calls} {W : World k C}

/-- **Among the results of row `x` of rank `q` stands what the row's work gives**, number by number and rounded to bf16, for each copy `c` that this rank owes: of an expert that is its own, and of the shared one for its own rows. -/
theorem given_numbers (F : Finished W) {q x c : Nat} (hq : q < 8) (hx : x < k.rows) (hc : c < 6 ∧ C.expert k.j q x c < 384 ∧ C.expert k.j q x c / 48 = k.r ∨ c = 6 ∧ q = k.r) :
    ∃ out, (workOf k C q x c).Gives out ∧ ∀ h < 7168, ∀ v, out h = some v → ∃ a < 2 ^ 16, Narrow v a ∧ ∀ b < 2, W.Wrote (bufOf q (resultAt c x (2 * h + b))) (a / 256 ^ b % 256) := by
  rcases hc with ⟨h1, h2, h3⟩ | ⟨rfl, rfl⟩
  · obtain ⟨p, A⟩ := seat_there F hq hx h1 h2 h3
    exact seat_numbers F A
  · exact seat_numbers F (own := true) (p := x) ⟨rfl, rfl, rfl, hx⟩
end Lachesis.MegaMoeEightGpus
