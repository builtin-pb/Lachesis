import Kernels.MegaMoe.EpiG

/-! # Every byte of the second matrix's rows has its store -/

namespace Lachesis.MegaMoe.Epi
open Lachesis.MegaMoe Front Flow Warp Exec World

set_option maxRecDepth 100000

theorem filled2a : ((List.range 5120).all fun j => filled true (17408 + j)) = true := by decide +kernel
theorem filled2b : ((List.range 5120).all fun j => filled true (22528 + j)) = true := by decide +kernel
theorem filled2c : ((List.range 5120).all fun j => filled true (27648 + j)) = true := by decide +kernel
theorem filled2d : ((List.range 5120).all fun j => filled true (32768 + j)) = true := by decide +kernel
theorem stores6 : storeOk 6 = true := by decide +kernel
theorem loads4 : loadOk 4 1 = true := by decide +kernel
/-- **Every byte of the regions has its store.** -/
theorem filled_all {b : Bool} {o : Nat} (h : (b = true ∧ 17408 ≤ o ∧ o < 37888) ∨ (b = false ∧ ((17408 ≤ o ∧ o < 27808) ∨ (204288 ≤ o ∧ o < 205568)))) : filled b o = true := by
  have at_ : ∀ {n a : Nat}, ((List.range n).all fun j => filled b (a + j)) = true → a ≤ o → o < a + n → filled b o = true := fun {n a} h h1 h2 => by
    have := List.all_eq_true.1 h (o - a) (List.mem_range.2 (by omega))
    rwa [show a + (o - a) = o by omega] at this
  rcases h with ⟨rfl, h1, h2⟩ | ⟨rfl, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · by_cases h3 : o < 22528
    · exact at_ filled2a h1 h3
    · by_cases h4 : o < 27648
      · exact at_ filled2b (by omega) h4
      · by_cases h5 : o < 32768
        · exact at_ filled2c (by omega) h5
        · exact at_ filled2d (by omega) h2
  · by_cases h3 : o < 27648
    · exact at_ filled1 h1 h3
    · exact at_ filled3.1 (by omega) h2
  · exact at_ filled3.2 h1 h2
end Lachesis.MegaMoe.Epi
