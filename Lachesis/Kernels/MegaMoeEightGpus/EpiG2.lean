import Kernels.MegaMoeEightGpus.EpiG

/-! # Every byte of the second matrix's rows has its store -/

namespace Lachesis.MegaMoeEightGpus.Epi
open Lachesis.MegaMoeEightGpus Front Flow Warp Exec World

set_option maxRecDepth 100000

theorem filled2a : ((List.range 4096).all fun j => filled true (30720 + j)) = true := by decide +kernel
theorem filled2b : ((List.range 4096).all fun j => filled true (34816 + j)) = true := by decide +kernel
theorem filled2c : ((List.range 4096).all fun j => filled true (38912 + j)) = true := by decide +kernel
theorem filled2d : ((List.range 4096).all fun j => filled true (43008 + j)) = true := by decide +kernel
theorem stores6 : storeOk 6 = true := by decide +kernel
theorem loads4 : loadOk 4 = true := by decide +kernel
/-- **Every byte of the regions has its store.** -/
theorem filled_all {b : Bool} {o : Nat} (h : (b = true ∧ 30720 ≤ o ∧ o < 47104) ∨ (b = false ∧ ((30720 ≤ o ∧ o < 39040) ∨ (228352 ≤ o ∧ o < 229376)))) : filled b o = true := by
  have at_ : ∀ {n a : Nat}, ((List.range n).all fun j => filled b (a + j)) = true → a ≤ o → o < a + n → filled b o = true := fun {n a} h h1 h2 => by
    have := List.all_eq_true.1 h (o - a) (List.mem_range.2 (by omega))
    rwa [show a + (o - a) = o by omega] at this
  rcases h with ⟨rfl, h1, h2⟩ | ⟨rfl, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · by_cases h3 : o < 34816
    · exact at_ filled2a h1 h3
    · by_cases h4 : o < 38912
      · exact at_ filled2b (by omega) h4
      · by_cases h5 : o < 43008
        · exact at_ filled2c (by omega) h5
        · exact at_ filled2d (by omega) h2
  · by_cases h3 : o < 38912
    · exact at_ filled1 h1 h3
    · exact at_ filled3.1 (by omega) h2
  · exact at_ filled3.2 h1 h2
end Lachesis.MegaMoeEightGpus.Epi
