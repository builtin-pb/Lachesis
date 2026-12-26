import Kernels.MegaMoeEightGpus.CellsT1
import Kernels.MegaMoeEightGpus.CellsT2
import Kernels.MegaMoeEightGpus.CellsT3
import Kernels.MegaMoeEightGpus.CellsT4

/-! # The word that says where the column is: which lines use it -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

theorem col_lines {p : Nat} (hp : p < tlen) : shutL (clearB 229760 229764) [146, 3253] p = true := by
  have hp : p < 6503 := hp
  by_cases h0 : p < 1000
  · exact shutFrom_at col0 (by omega) (by omega)
  by_cases h1 : p < 1400
  · exact shutFrom_at col1 (by omega) (by omega)
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 50 ∧ p = 1400 + 50 * q + r := ⟨(p - 1400) / 50, (p - 1400) % 50, Nat.mod_lt _ (by decide), by omega⟩
  rcases Nat.lt_or_ge q 26 with h | h
  · exact colF1 hr ⟨by omega, h⟩ hp
  rcases Nat.lt_or_ge q 52 with h2 | h2
  · exact colF2 hr ⟨h, h2⟩ hp
  rcases Nat.lt_or_ge q 78 with h3 | h3
  · exact colF3 hr ⟨h2, h3⟩ hp
  · exact colF4 hr ⟨h3, by omega⟩ hp
end Lachesis.MegaMoeEightGpus
