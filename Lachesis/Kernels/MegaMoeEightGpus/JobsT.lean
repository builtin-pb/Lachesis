import Kernels.MegaMoeEightGpus.JobsT1
import Kernels.MegaMoeEightGpus.JobsT2

/-! # Which lines use the tasks' words and their barriers, all together -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

theorem taskUse_ok : ∀ p < tlen, p ∈ taskUse ∨ shutL clearN [] p = true := by
  intro p hp
  have hp : p < 6503 := hp
  rw [← shutL_iff]
  rcases (by omega : 0 ≤ p ∧ p < 0 + 1192 ∨ 1192 ≤ p ∧ p < 1192 + 91 ∨ 1283 ≤ p ∧ p < 1283 + 203 ∨ 1486 ≤ p ∧ p < 1486 + 117 ∨ 1603 ≤ p ∧ p < 1603 + 43 ∨ 1646 ≤ p ∧ p < 1646 + 150 ∨ 1796 ≤ p ∧ p < 1796 + 63 ∨ 1859 ≤ p ∧ p < 1859 + 240 ∨ 2099 ≤ p ∧ p < 2099 + 375 ∨ 2474 ≤ p ∧ p < 2474 + 192 ∨ 2666 ≤ p ∧ p < 2666 + 441 ∨ 3107 ≤ p ∧ p < 3107 + 100 ∨ 3207 ≤ p ∧ p < 3207 + 240 ∨ 3447 ≤ p ∧ p < 3447 + 482 ∨ 3929 ≤ p ∧ p < 3929 + 94 ∨ 4023 ≤ p ∧ p < 4023 + 332 ∨ 4355 ≤ p ∧ p < 4355 + 126 ∨ 4481 ≤ p ∧ p < 4481 + 59 ∨ 4540 ≤ p ∧ p < 4540 + 42 ∨ 4582 ≤ p ∧ p < 4582 + 321 ∨ 4903 ≤ p ∧ p < 4903 + 130 ∨ 5033 ≤ p ∧ p < 5033 + 57 ∨ 5090 ≤ p ∧ p < 5090 + 32 ∨ 5122 ≤ p ∧ p < 5122 + 163 ∨ 5285 ≤ p ∧ p < 5285 + 101 ∨ 5386 ≤ p ∧ p < 5386 + 146 ∨ 5532 ≤ p ∧ p < 5532 + 168 ∨ 5700 ≤ p ∧ p < 5700 + 803) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact shutFrom_at clrN0 h1 h2
  · exact shutFrom_at clrN1 h1 h2
  · exact shutFrom_at clrN2 h1 h2
  · exact shutFrom_at clrN3 h1 h2
  · exact shutFrom_at clrN4 h1 h2
  · exact shutFrom_at clrN5 h1 h2
  · exact shutFrom_at clrN6 h1 h2
  · exact shutFrom_at clrN7 h1 h2
  · exact shutFrom_at clrN8 h1 h2
  · exact shutFrom_at clrN9 h1 h2
  · exact shutFrom_at clrN10 h1 h2
  · exact shutFrom_at clrN11 h1 h2
  · exact shutFrom_at clrN12 h1 h2
  · exact shutFrom_at clrN13 h1 h2
  · exact shutFrom_at clrN14 h1 h2
  · exact shutFrom_at clrN15 h1 h2
  · exact shutFrom_at clrN16 h1 h2
  · exact shutFrom_at clrN17 h1 h2
  · exact shutFrom_at clrN18 h1 h2
  · exact shutFrom_at clrN19 h1 h2
  · exact shutFrom_at clrN20 h1 h2
  · exact shutFrom_at clrN21 h1 h2
  · exact shutFrom_at clrN22 h1 h2
  · exact shutFrom_at clrN23 h1 h2
  · exact shutFrom_at clrN24 h1 h2
  · exact shutFrom_at clrN25 h1 h2
  · exact shutFrom_at clrN26 h1 h2
  · exact shutFrom_at clrN27 h1 h2
end Lachesis.MegaMoeEightGpus
