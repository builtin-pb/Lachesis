import Kernels.MegaMoeEightGpus.OwnShutDefs

/-! # The word that says where the column is: no line of a range but the two uses it -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

theorem colP52 : shutFrom (clearB 229760 229764) [146, 3253] 4000 50 = true := by decide +kernel
theorem colP53 : shutFrom (clearB 229760 229764) [146, 3253] 4050 50 = true := by decide +kernel
theorem colP54 : shutFrom (clearB 229760 229764) [146, 3253] 4100 50 = true := by decide +kernel
theorem colP55 : shutFrom (clearB 229760 229764) [146, 3253] 4150 50 = true := by decide +kernel
theorem colP56 : shutFrom (clearB 229760 229764) [146, 3253] 4200 50 = true := by decide +kernel
theorem colP57 : shutFrom (clearB 229760 229764) [146, 3253] 4250 50 = true := by decide +kernel
theorem colP58 : shutFrom (clearB 229760 229764) [146, 3253] 4300 50 = true := by decide +kernel
theorem colP59 : shutFrom (clearB 229760 229764) [146, 3253] 4350 50 = true := by decide +kernel
theorem colP60 : shutFrom (clearB 229760 229764) [146, 3253] 4400 50 = true := by decide +kernel
theorem colP61 : shutFrom (clearB 229760 229764) [146, 3253] 4450 50 = true := by decide +kernel
theorem colP62 : shutFrom (clearB 229760 229764) [146, 3253] 4500 50 = true := by decide +kernel
theorem colP63 : shutFrom (clearB 229760 229764) [146, 3253] 4550 50 = true := by decide +kernel
theorem colP64 : shutFrom (clearB 229760 229764) [146, 3253] 4600 50 = true := by decide +kernel
theorem colP65 : shutFrom (clearB 229760 229764) [146, 3253] 4650 50 = true := by decide +kernel
theorem colP66 : shutFrom (clearB 229760 229764) [146, 3253] 4700 50 = true := by decide +kernel
theorem colP67 : shutFrom (clearB 229760 229764) [146, 3253] 4750 50 = true := by decide +kernel
theorem colP68 : shutFrom (clearB 229760 229764) [146, 3253] 4800 50 = true := by decide +kernel
theorem colP69 : shutFrom (clearB 229760 229764) [146, 3253] 4850 50 = true := by decide +kernel
theorem colP70 : shutFrom (clearB 229760 229764) [146, 3253] 4900 50 = true := by decide +kernel
theorem colP71 : shutFrom (clearB 229760 229764) [146, 3253] 4950 50 = true := by decide +kernel
theorem colP72 : shutFrom (clearB 229760 229764) [146, 3253] 5000 50 = true := by decide +kernel
theorem colP73 : shutFrom (clearB 229760 229764) [146, 3253] 5050 50 = true := by decide +kernel
theorem colP74 : shutFrom (clearB 229760 229764) [146, 3253] 5100 50 = true := by decide +kernel
theorem colP75 : shutFrom (clearB 229760 229764) [146, 3253] 5150 50 = true := by decide +kernel
theorem colP76 : shutFrom (clearB 229760 229764) [146, 3253] 5200 50 = true := by decide +kernel
theorem colP77 : shutFrom (clearB 229760 229764) [146, 3253] 5250 50 = true := by decide +kernel
theorem colF3 {q r : Nat} (hr : r < 50) (h : 52 ≤ q ∧ q < 78) (hp : 1400 + 50 * q + r < 6503) : shutL (clearB 229760 229764) [146, 3253] (1400 + 50 * q + r) = true := by
  obtain ⟨h1, h2⟩ := h
  interval_cases q
  · exact shutFrom_at colP52 (by omega) (by omega)
  · exact shutFrom_at colP53 (by omega) (by omega)
  · exact shutFrom_at colP54 (by omega) (by omega)
  · exact shutFrom_at colP55 (by omega) (by omega)
  · exact shutFrom_at colP56 (by omega) (by omega)
  · exact shutFrom_at colP57 (by omega) (by omega)
  · exact shutFrom_at colP58 (by omega) (by omega)
  · exact shutFrom_at colP59 (by omega) (by omega)
  · exact shutFrom_at colP60 (by omega) (by omega)
  · exact shutFrom_at colP61 (by omega) (by omega)
  · exact shutFrom_at colP62 (by omega) (by omega)
  · exact shutFrom_at colP63 (by omega) (by omega)
  · exact shutFrom_at colP64 (by omega) (by omega)
  · exact shutFrom_at colP65 (by omega) (by omega)
  · exact shutFrom_at colP66 (by omega) (by omega)
  · exact shutFrom_at colP67 (by omega) (by omega)
  · exact shutFrom_at colP68 (by omega) (by omega)
  · exact shutFrom_at colP69 (by omega) (by omega)
  · exact shutFrom_at colP70 (by omega) (by omega)
  · exact shutFrom_at colP71 (by omega) (by omega)
  · exact shutFrom_at colP72 (by omega) (by omega)
  · exact shutFrom_at colP73 (by omega) (by omega)
  · exact shutFrom_at colP74 (by omega) (by omega)
  · exact shutFrom_at colP75 (by omega) (by omega)
  · exact shutFrom_at colP76 (by omega) (by omega)
  · exact shutFrom_at colP77 (by omega) (by omega)
end Lachesis.MegaMoeEightGpus
