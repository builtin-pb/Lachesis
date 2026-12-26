import Kernels.FA4Causal.Keep

/-! # The table checked: the later lines -/

namespace Lachesis.FA4Causal
open Front Flow

theorem ok3 : thousand 3000 = true := by decide +kernel
theorem ok4 : thousand 4000 = true := by decide +kernel
theorem ok5 : thousand 5000 = true := by decide +kernel
theorem lines_ok {p : Nat} (hp : p < 5840) : lineOk_ p (line p) = true := by
  have key : ∀ a, thousand a = true → a ≤ p → p < a + 1000 → lineOk_ p (line p) = true := fun a h h1 h2 => by
    have := List.all_eq_true.1 h (p - a) (List.mem_range.2 (by omega))
    rw [show a + (p - a) = p by omega] at this
    have h3 : Nat.blt p 5840 = true := Nat.ble_eq_true_of_le hp
    simpa only [h3, Bool.not_true, Bool.false_or] using this
  rcases show p < 1000 ∨ (1000 ≤ p ∧ p < 2000) ∨ (2000 ≤ p ∧ p < 3000) ∨ (3000 ≤ p ∧ p < 4000) ∨ (4000 ≤ p ∧ p < 5000) ∨ 5000 ≤ p by omega with h | h | h | h | h | h
  exacts [key 0 ok0 (by omega) (by omega), key _ ok1 h.1 (by omega), key _ ok2 h.1 (by omega), key _ ok3 h.1 (by omega), key _ ok4 h.1 (by omega), key _ ok5 h (by omega)]

end Lachesis.FA4Causal
