import Kernels.MegaMoeEightGpus.OwnShutDefs

/-! # The word that says where the column is: no line of a range but the two uses it -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

theorem col0 : shutFrom (clearB 229760 229764) [146, 3253] 0 1000 = true := by decide +kernel
theorem col1 : shutFrom (clearB 229760 229764) [146, 3253] 1000 400 = true := by decide +kernel
theorem colP0 : shutFrom (clearB 229760 229764) [146, 3253] 1400 50 = true := by decide +kernel
theorem colP1 : shutFrom (clearB 229760 229764) [146, 3253] 1450 50 = true := by decide +kernel
theorem colP2 : shutFrom (clearB 229760 229764) [146, 3253] 1500 50 = true := by decide +kernel
theorem colP3 : shutFrom (clearB 229760 229764) [146, 3253] 1550 50 = true := by decide +kernel
theorem colP4 : shutFrom (clearB 229760 229764) [146, 3253] 1600 50 = true := by decide +kernel
theorem colP5 : shutFrom (clearB 229760 229764) [146, 3253] 1650 50 = true := by decide +kernel
theorem colP6 : shutFrom (clearB 229760 229764) [146, 3253] 1700 50 = true := by decide +kernel
theorem colP7 : shutFrom (clearB 229760 229764) [146, 3253] 1750 50 = true := by decide +kernel
theorem colP8 : shutFrom (clearB 229760 229764) [146, 3253] 1800 50 = true := by decide +kernel
theorem colP9 : shutFrom (clearB 229760 229764) [146, 3253] 1850 50 = true := by decide +kernel
theorem colP10 : shutFrom (clearB 229760 229764) [146, 3253] 1900 50 = true := by decide +kernel
theorem colP11 : shutFrom (clearB 229760 229764) [146, 3253] 1950 50 = true := by decide +kernel
theorem colP12 : shutFrom (clearB 229760 229764) [146, 3253] 2000 50 = true := by decide +kernel
theorem colP13 : shutFrom (clearB 229760 229764) [146, 3253] 2050 50 = true := by decide +kernel
theorem colP14 : shutFrom (clearB 229760 229764) [146, 3253] 2100 50 = true := by decide +kernel
theorem colP15 : shutFrom (clearB 229760 229764) [146, 3253] 2150 50 = true := by decide +kernel
theorem colP16 : shutFrom (clearB 229760 229764) [146, 3253] 2200 50 = true := by decide +kernel
theorem colP17 : shutFrom (clearB 229760 229764) [146, 3253] 2250 50 = true := by decide +kernel
theorem colP18 : shutFrom (clearB 229760 229764) [146, 3253] 2300 50 = true := by decide +kernel
theorem colP19 : shutFrom (clearB 229760 229764) [146, 3253] 2350 50 = true := by decide +kernel
theorem colP20 : shutFrom (clearB 229760 229764) [146, 3253] 2400 50 = true := by decide +kernel
theorem colP21 : shutFrom (clearB 229760 229764) [146, 3253] 2450 50 = true := by decide +kernel
theorem colP22 : shutFrom (clearB 229760 229764) [146, 3253] 2500 50 = true := by decide +kernel
theorem colP23 : shutFrom (clearB 229760 229764) [146, 3253] 2550 50 = true := by decide +kernel
theorem colP24 : shutFrom (clearB 229760 229764) [146, 3253] 2600 50 = true := by decide +kernel
theorem colP25 : shutFrom (clearB 229760 229764) [146, 3253] 2650 50 = true := by decide +kernel
theorem colF1 {q r : Nat} (hr : r < 50) (h : 0 ≤ q ∧ q < 26) (hp : 1400 + 50 * q + r < 6503) : shutL (clearB 229760 229764) [146, 3253] (1400 + 50 * q + r) = true := by
  obtain ⟨h1, h2⟩ := h
  interval_cases q
  · exact shutFrom_at colP0 (by omega) (by omega)
  · exact shutFrom_at colP1 (by omega) (by omega)
  · exact shutFrom_at colP2 (by omega) (by omega)
  · exact shutFrom_at colP3 (by omega) (by omega)
  · exact shutFrom_at colP4 (by omega) (by omega)
  · exact shutFrom_at colP5 (by omega) (by omega)
  · exact shutFrom_at colP6 (by omega) (by omega)
  · exact shutFrom_at colP7 (by omega) (by omega)
  · exact shutFrom_at colP8 (by omega) (by omega)
  · exact shutFrom_at colP9 (by omega) (by omega)
  · exact shutFrom_at colP10 (by omega) (by omega)
  · exact shutFrom_at colP11 (by omega) (by omega)
  · exact shutFrom_at colP12 (by omega) (by omega)
  · exact shutFrom_at colP13 (by omega) (by omega)
  · exact shutFrom_at colP14 (by omega) (by omega)
  · exact shutFrom_at colP15 (by omega) (by omega)
  · exact shutFrom_at colP16 (by omega) (by omega)
  · exact shutFrom_at colP17 (by omega) (by omega)
  · exact shutFrom_at colP18 (by omega) (by omega)
  · exact shutFrom_at colP19 (by omega) (by omega)
  · exact shutFrom_at colP20 (by omega) (by omega)
  · exact shutFrom_at colP21 (by omega) (by omega)
  · exact shutFrom_at colP22 (by omega) (by omega)
  · exact shutFrom_at colP23 (by omega) (by omega)
  · exact shutFrom_at colP24 (by omega) (by omega)
  · exact shutFrom_at colP25 (by omega) (by omega)
end Lachesis.MegaMoeEightGpus
